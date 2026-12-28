use std::collections::VecDeque;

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

    fn merge(self, other: Self) -> Self {
        Self {
            depth: if self.depth == other.depth { self.depth } else { DepthState::Unknown },
            poisoned: self.poisoned || other.poisoned,
        }
    }
}

#[derive(Clone, Copy)]
struct RuntimeItems {
    enters: [Option<rustc_hir::def_id::DefId>; 3],
    exits: [Option<rustc_hir::def_id::DefId>; 2],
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
        if block.is_cleanup
            && called.is_some_and(|id| RuntimeItems::matches(&items.polls, id))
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
                state.depth = match state.depth {
                    DepthState::Known(d) => DepthState::Known(d.saturating_add(1)),
                    DepthState::Unknown => DepthState::Unknown,
                };
            } else if RuntimeItems::matches(&items.exits, def_id) {
                state.depth = match state.depth {
                    DepthState::Known(0) => {
                        tcx.dcx().span_delayed_bug(
                            term.source_info.span,
                            "preemption deferral exit has no matching enter",
                        );
                        DepthState::Known(0)
                    }
                    DepthState::Known(d) => DepthState::Known(d - 1),
                    DepthState::Unknown => DepthState::Unknown,
                };
            } else if RuntimeItems::matches(&items.poisons, def_id) {
                state.poisoned = true;
            }
        }

        if called.is_some_and(|id| RuntimeItems::matches(&items.polls, id))
            && (block.is_cleanup || state.depth != DepthState::Known(0))
        {
            tcx.dcx().span_delayed_bug(term.source_info.span, "preemption poll appears while deferral is active");
        }
        if (matches!(term.kind, TerminatorKind::InlineAsm { .. })
            || is_foreign_call(tcx, body, term))
            && !matches!(state.depth, DepthState::Known(depth) if depth > 0)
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

        match &term.kind {
            TerminatorKind::Return
            | TerminatorKind::UnwindResume
            | TerminatorKind::TailCall { .. }
            | TerminatorKind::CoroutineDrop
                if matches!(state.depth, DepthState::Known(d) if d > 0) && !state.poisoned =>
            {
                tcx.dcx().span_delayed_bug(
                    term.source_info.span,
                    "preemption deferral remains active at function exit",
                );
            }
            _ => {}
        }
        if matches!(state.depth, DepthState::Known(d) if d > 0)
            && !state.poisoned
            && term.unwind() == Some(&UnwindAction::Continue)
        {
            tcx.dcx().span_delayed_bug(
                term.source_info.span,
                "preemption deferral remains active across unwind continue edge",
            );
        }

        for successor in term.successors() {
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
