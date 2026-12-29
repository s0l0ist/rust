use std::collections::VecDeque;

use rustc_middle::middle::preempt::is_preempt_runtime_attr;
use rustc_middle::mir::*;
use rustc_middle::ty::{self, TyCtxt};
use rustc_span::sym;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DepthState {
    Known(u32),
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct BalanceState {
    depth: DepthState,
    poisoned: bool,
}

impl BalanceState {
    const ZERO: Self = Self { depth: DepthState::Known(0), poisoned: false };

    fn enter(self) -> Self {
        Self {
            depth: match self.depth {
                DepthState::Known(d) => DepthState::Known(d.saturating_add(1)),
                DepthState::Unknown => DepthState::Unknown,
            },
            poisoned: self.poisoned,
        }
    }

    fn exit(self) -> Result<Self, ()> {
        let depth = match self.depth {
            DepthState::Known(0) => return Err(()),
            DepthState::Known(d) => DepthState::Known(d - 1),
            DepthState::Unknown => DepthState::Unknown,
        };
        Ok(Self { depth, poisoned: self.poisoned })
    }

    fn poison(self) -> Self {
        Self { poisoned: true, ..self }
    }

    fn can_poll(self) -> bool {
        self.depth == DepthState::Known(0)
    }

    fn protects_uninterruptible_operation(self) -> bool {
        matches!(self.depth, DepthState::Known(depth) if depth > 0) || self.poisoned
    }

    fn has_unbalanced_exit(self) -> bool {
        self.depth != DepthState::Known(0) && !self.poisoned
    }

    fn merge(self, other: Self) -> Self {
        Self {
            depth: if self.depth == other.depth { self.depth } else { DepthState::Unknown },
            poisoned: self.poisoned || other.poisoned,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TerminalExit {
    Return,
    UnwindResume,
    TailCall,
    CoroutineDrop,
}

fn terminal_exit(kind: &TerminatorKind<'_>) -> Option<TerminalExit> {
    match kind {
        TerminatorKind::Return => Some(TerminalExit::Return),
        TerminatorKind::UnwindResume => Some(TerminalExit::UnwindResume),
        TerminatorKind::TailCall { .. } => Some(TerminalExit::TailCall),
        TerminatorKind::CoroutineDrop => Some(TerminalExit::CoroutineDrop),
        TerminatorKind::Goto { .. }
        | TerminatorKind::SwitchInt { .. }
        | TerminatorKind::UnwindTerminate(_)
        | TerminatorKind::Unreachable
        | TerminatorKind::Drop { .. }
        | TerminatorKind::Call { .. }
        | TerminatorKind::Assert { .. }
        | TerminatorKind::Yield { .. }
        | TerminatorKind::FalseEdge { .. }
        | TerminatorKind::FalseUnwind { .. }
        | TerminatorKind::InlineAsm { .. } => None,
    }
}

fn terminal_exit_has_unbalanced_deferral(exit: TerminalExit, state: BalanceState) -> bool {
    match exit {
        TerminalExit::Return
        | TerminalExit::UnwindResume
        | TerminalExit::TailCall
        | TerminalExit::CoroutineDrop => state.has_unbalanced_exit(),
    }
}

fn cleanup_unwind_successor(
    action: &UnwindAction,
    state: BalanceState,
) -> Option<(BasicBlock, BalanceState)> {
    match action {
        UnwindAction::Cleanup(target) => Some((*target, state)),
        UnwindAction::Continue
        | UnwindAction::Unreachable
        | UnwindAction::Terminate(_) => None,
    }
}

#[derive(Clone, Copy)]
struct RuntimeItems {
    enters: [Option<rustc_hir::def_id::DefId>; 3],
    exits: [Option<rustc_hir::def_id::DefId>; 3],
    poisons: [Option<rustc_hir::def_id::DefId>; 2],
    polls: [Option<rustc_hir::def_id::DefId>; 2],
}

impl RuntimeItems {
    fn new(tcx: TyCtxt<'_>) -> Self {
        Self {
            enters: [
                tcx.get_diagnostic_item(sym::preempt_defer_enter),
                tcx.get_diagnostic_item(sym::preempt_compiler_enter),
                tcx.get_diagnostic_item(sym::preempt_compiler_enter_fast),
            ],
            exits: [
                tcx.get_diagnostic_item(sym::preempt_defer_exit),
                tcx.get_diagnostic_item(sym::preempt_compiler_exit),
                tcx.get_diagnostic_item(sym::preempt_compiler_exit_with),
            ],
            poisons: [
                tcx.get_diagnostic_item(sym::preempt_defer_poison),
                tcx.get_diagnostic_item(sym::preempt_compiler_poison),
            ],
            polls: [
                tcx.get_diagnostic_item(sym::preempt_safepoint_poll),
                tcx.get_diagnostic_item(sym::preempt_compiler_poll_point),
            ],
        }
    }

    fn matches(
        items: &[Option<rustc_hir::def_id::DefId>],
        def_id: rustc_hir::def_id::DefId,
    ) -> bool {
        items.iter().flatten().any(|candidate| *candidate == def_id)
    }
}

pub(crate) fn verify_post_opt<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) {
    let items = RuntimeItems::new(tcx);
    for (_, block) in body.basic_blocks.iter_enumerated() {
        let term = &block.terminator;
        let called = direct_callee(tcx, body, term);
        if block.is_cleanup && called.is_some_and(|id| RuntimeItems::matches(&items.polls, id))
        {
            tcx.dcx().span_delayed_bug(term.source_info.span, "preemption poll appears in a cleanup block");
        }
    }

    let mut incoming = vec![None; body.basic_blocks.len()];
    let mut queue = VecDeque::new();
    incoming[START_BLOCK.index()] = Some(BalanceState::ZERO);
    queue.push_back(START_BLOCK);

    while let Some(bb) = queue.pop_front() {
        let Some(mut state) = incoming[bb.index()] else { continue };
        let block = &body.basic_blocks[bb];
        let term = &block.terminator;
        let called = direct_callee(tcx, body, term);

        if let Some(def_id) = called {
            if RuntimeItems::matches(&items.enters, def_id) {
                state = state.enter();
            } else if RuntimeItems::matches(&items.exits, def_id) {
                state = match state.exit() {
                    Ok(state) => state,
                    Err(()) => {
                        tcx.dcx().span_delayed_bug(
                            term.source_info.span,
                            "preemption deferral exit has no matching enter",
                        );
                        state
                    }
                };
            } else if RuntimeItems::matches(&items.poisons, def_id) {
                state = state.poison();
            }
        }

        if called.is_some_and(|id| RuntimeItems::matches(&items.polls, id))
            && (block.is_cleanup || !state.can_poll())
        {
            tcx.dcx().span_delayed_bug(
                term.source_info.span,
                "preemption poll appears while deferral is active",
            );
        }
        let is_inline_asm = matches!(term.kind, TerminatorKind::InlineAsm { .. });
        let is_unprotected_foreign_call = is_foreign_call(tcx, body, term)
            && !is_exempt_foreign_call(tcx, body, term);
        if ((is_inline_asm && !block.is_cleanup) || is_unprotected_foreign_call)
            && !state.protects_uninterruptible_operation()
        {
            tcx.dcx().span_delayed_bug(term.source_info.span, "unsafe call is outside a preemption deferral region");
        }

        if let TerminatorKind::SwitchInt { discr, targets } = &term.kind
            && discr.ty(&body.local_decls, tcx) == tcx.types.bool
        {
            let exit_target = targets.all_targets().iter().copied().find(|&target| {
                direct_callee(tcx, body, &body.basic_blocks[target].terminator)
                    .is_some_and(|id| RuntimeItems::matches(&items.exits, id))
            });
            let enter_target = targets.all_targets().iter().copied().find(|&target| {
                direct_callee(tcx, body, &body.basic_blocks[target].terminator)
                    .is_some_and(|id| RuntimeItems::matches(&items.enters, id))
            });
            if let Some(exit_target) = exit_target {
                for target in targets.all_targets().iter().copied() {
                    if target == exit_target {
                        if state.depth != DepthState::Known(0) {
                            let active_depth = match state.depth {
                                DepthState::Known(d) => DepthState::Known(d),
                                DepthState::Unknown => DepthState::Known(1),
                            };
                            propagate(
                                target,
                                BalanceState { depth: active_depth, poisoned: state.poisoned },
                                &mut incoming,
                                &mut queue,
                            );
                        }
                    } else if !matches!(state.depth, DepthState::Known(d) if d > 0) {
                        propagate(
                            target,
                            BalanceState { depth: DepthState::Known(0), poisoned: state.poisoned },
                            &mut incoming,
                            &mut queue,
                        );
                    }
                }
                continue;
            }
            if let Some(enter_target) = enter_target {
                for target in targets.all_targets().iter().copied() {
                    if target == enter_target {
                        if !matches!(state.depth, DepthState::Known(d) if d > 0) {
                            propagate(
                                target,
                                BalanceState {
                                    depth: DepthState::Known(0),
                                    poisoned: state.poisoned,
                                },
                                &mut incoming,
                                &mut queue,
                            );
                        }
                    } else if state.depth != DepthState::Known(0) {
                        let active_depth = match state.depth {
                            DepthState::Known(d) => DepthState::Known(d),
                            DepthState::Unknown => DepthState::Known(1),
                        };
                        propagate(
                            target,
                            BalanceState { depth: active_depth, poisoned: state.poisoned },
                            &mut incoming,
                            &mut queue,
                        );
                    }
                }
                continue;
            }
        }

        if let Some(exit) = terminal_exit(&term.kind)
            && terminal_exit_has_unbalanced_deferral(exit, state)
        {
            tcx.dcx().span_delayed_bug(
                term.source_info.span,
                "preemption deferral remains active at function exit",
            );
        }

        let unwind_cleanup = match term.unwind() {
            Some(UnwindAction::Continue) => {
                if state.has_unbalanced_exit() {
                    tcx.dcx().span_delayed_bug(
                        term.source_info.span,
                        "preemption deferral remains active across unwind continue edge",
                    );
                }
                None
            }
            Some(action @ UnwindAction::Cleanup(_)) => {
                cleanup_unwind_successor(action, state)
            }
            Some(UnwindAction::Unreachable | UnwindAction::Terminate(_)) | None => None,
        };

        if let Some((cleanup, cleanup_state)) = unwind_cleanup {
            propagate(cleanup, cleanup_state, &mut incoming, &mut queue);
        }

        for successor in term.successors() {
            if unwind_cleanup.is_some_and(|(cleanup, _)| cleanup == successor) {
                continue;
            }
            propagate(successor, state, &mut incoming, &mut queue);
        }
    }
}

fn propagate(
    target: BasicBlock,
    next: BalanceState,
    incoming: &mut [Option<BalanceState>],
    queue: &mut VecDeque<BasicBlock>,
) {
    let merged = incoming[target.index()].map_or(next, |previous| previous.merge(next));
    if incoming[target.index()] != Some(merged) {
        incoming[target.index()] = Some(merged);
        queue.push_back(target);
    }
}

fn direct_callee<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    terminator: &Terminator<'tcx>,
) -> Option<rustc_hir::def_id::DefId> {
    let TerminatorKind::Call { func, .. } = &terminator.kind else { return None };
    match func.ty(&body.local_decls, tcx).kind() {
        ty::FnDef(def_id, _) => Some(def_id),
        _ => None,
    }
}

fn is_foreign_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    terminator: &Terminator<'tcx>,
) -> bool {
    let TerminatorKind::Call { func, .. } = &terminator.kind else { return false };
    let callee_ty = func.ty(&body.local_decls, tcx);
    if callee_ty.fn_sig_abi(tcx).is_rustic_abi() {
        return false;
    }
    match callee_ty.kind() {
        ty::FnDef(def_id, _) => tcx.is_foreign_item(def_id),
        ty::FnPtr(..) => true,
        _ => true,
    }
}

fn is_exempt_foreign_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    terminator: &Terminator<'tcx>,
) -> bool {
    let Some(def_id) = direct_callee(tcx, body, terminator) else { return false };
    tcx.is_compiler_builtins(def_id.krate) || is_preempt_runtime_attr(tcx, def_id)
}

#[cfg(test)]
mod tests {
    use super::{
        BalanceState, DepthState, TerminalExit, cleanup_unwind_successor,
        terminal_exit_has_unbalanced_deferral,
    };
    use rustc_middle::mir::{BasicBlock, UnwindAction};

    #[test]
    fn merge_combines_depth_and_poison() {
        let active = BalanceState::ZERO.enter();
        let merged = active.merge(BalanceState::ZERO);
        assert_eq!(merged.depth, DepthState::Unknown);
        assert!(!merged.poisoned);

        let poisoned = BalanceState { depth: DepthState::Known(2), poisoned: true };
        let merged = active.merge(poisoned);
        assert_eq!(merged.depth, DepthState::Unknown);
        assert!(merged.poisoned);
    }

    #[test]
    fn depth_transitions_balance_enters_and_exits() {
        let nested = BalanceState::ZERO.enter().enter();
        assert_eq!(nested.depth, DepthState::Known(2));
        assert_eq!(nested.exit().unwrap().depth, DepthState::Known(1));
        assert_eq!(nested.exit().unwrap().exit().unwrap(), BalanceState::ZERO);

        let unknown = BalanceState { depth: DepthState::Unknown, poisoned: false };
        assert_eq!(unknown.enter().exit().unwrap().depth, DepthState::Unknown);
    }

    #[test]
    fn poison_dominates_merged_paths_and_protects_ops() {
        let poisoned = BalanceState::ZERO.poison();
        let merged = BalanceState::ZERO.merge(poisoned);
        assert!(merged.poisoned);
        assert!(merged.can_poll());
        assert!(!merged.enter().can_poll());
        assert!(merged.protects_uninterruptible_operation());
        assert!(merged.enter().exit().unwrap().poisoned);
    }

    #[test]
    fn enter_exit_mismatches_are_detected() {
        assert!(BalanceState::ZERO.exit().is_err());
        assert!(BalanceState::ZERO.enter().has_unbalanced_exit());
        assert!(!BalanceState::ZERO.enter().poison().has_unbalanced_exit());
    }

    #[test]
    fn tail_call_rejects_unbalanced_deferral() {
        assert!(terminal_exit_has_unbalanced_deferral(
            TerminalExit::TailCall,
            BalanceState::ZERO.enter(),
        ));
        assert!(!terminal_exit_has_unbalanced_deferral(
            TerminalExit::TailCall,
            BalanceState::ZERO.enter().poison(),
        ));
        assert!(terminal_exit_has_unbalanced_deferral(
            TerminalExit::TailCall,
            BalanceState { depth: DepthState::Unknown, poisoned: false },
        ));
    }

    #[test]
    fn coroutine_drop_and_cleanup_unwind_preserve_deferral_state() {
        let active = BalanceState::ZERO.enter();
        assert!(terminal_exit_has_unbalanced_deferral(TerminalExit::CoroutineDrop, active));

        let cleanup = BasicBlock::from_usize(1);
        assert_eq!(
            cleanup_unwind_successor(&UnwindAction::Cleanup(cleanup), active),
            Some((cleanup, active)),
        );
    }
}
