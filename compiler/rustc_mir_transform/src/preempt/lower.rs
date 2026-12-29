use rustc_abi::Size;
use rustc_index::IndexVec;
use rustc_index::bit_set::DenseBitSet;
use rustc_middle::middle::preempt::{BodyEffect, DeferralCauseKind, DiagnosticCause, SummaryFlags};
use rustc_middle::mir::interpret::Scalar;
use rustc_middle::mir::{ConstValue, *};
use rustc_middle::ty::{Instance, Ty, TyCtxt};
use rustc_span::{Span, Spanned, sym};

use super::analysis::{
    PreemptHazardAnalysisResult, analyze_for_lowering, cfg_has_backedge,
    fully_monomorphized_body,
};

#[derive(Clone, Copy)]
struct RuntimeItems {
    enter: Option<rustc_hir::def_id::DefId>,
    exit: Option<rustc_hir::def_id::DefId>,
    poison: Option<rustc_hir::def_id::DefId>,
    poll: Option<rustc_hir::def_id::DefId>,
    region_safe: Option<rustc_hir::def_id::DefId>,
}

impl RuntimeItems {
    fn new(tcx: TyCtxt<'_>) -> Self {
        Self {
            enter: tcx.get_diagnostic_item(sym::preempt_defer_enter),
            exit: tcx.get_diagnostic_item(sym::preempt_defer_exit),
            poison: tcx.get_diagnostic_item(sym::preempt_defer_poison),
            poll: tcx.get_diagnostic_item(sym::preempt_safepoint_poll),
            region_safe: tcx.get_diagnostic_item(sym::preempt_region_safe),
        }
    }
}

pub(crate) fn preempt_instrumented_mir<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
) -> Option<Body<'tcx>> {
    if !tcx.sess.opts.unstable_opts.preempt_mode.is_enabled()
        || tcx.is_compiler_builtins(rustc_hir::def_id::LOCAL_CRATE)
    {
        return None;
    }
    let summary = rustc_middle::middle::preempt::lookup_codegen_summary(tcx, instance);
    let def_id = instance.def_id();
    if tcx.is_compiler_builtins(def_id.krate) {
        return None;
    }
    let wants_observe = super::diagnostics::wants_preempt_observation(tcx, instance);
    if summary.is_runtime_internal()
        || summary.is_boundary()
        || super::analysis::is_naked_fn(tcx, def_id)
        || rustc_middle::middle::preempt::has_preempt_uninstrumented_attr(tcx, def_id)
    {
        if wants_observe {
            super::diagnostics::observe_skipped_instance(tcx, instance, summary);
        }
        return None;
    }
    if summary.is_section_protected_leaf() {
        if wants_observe {
            super::diagnostics::observe_skipped_instance(tcx, instance, summary);
        }
        return None;
    }
    let mode = tcx.sess.opts.unstable_opts.preempt_mode;
    if summary.body_effect == BodyEffect::Preemptible && !summary.has_any_return_obligation() {
        if !mode.emits_sync_polls()
            || !summary.flags.contains(SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL)
        {
            if wants_observe {
                super::diagnostics::observe_skipped_instance(tcx, instance, summary);
            }
            return None;
        }
        let raw_body = tcx.instance_mir(instance.def);
        if !cfg_has_backedge(raw_body)
            || (mode == rustc_session::config::PreemptMode::Hybrid
                && !has_direct_non_async_safe_op(tcx, raw_body))
        {
            if wants_observe {
                super::diagnostics::observe_skipped_instance(tcx, instance, summary);
            }
            return None;
        }
    }
    let mut body = fully_monomorphized_body(tcx, instance);
    let mut analysis = analyze_for_lowering(tcx, instance, &body);
    if !analysis.split_before_safe_call.is_empty() {
        let old_safe_blocks = analysis.safe_blocks.clone();
        let mut call_blocks = Vec::new();
        for bb in analysis.split_before_safe_call.iter() {
            let term = body.basic_blocks[bb].terminator.clone();
            let call_bb = add_block(&mut body, Vec::new(), term.kind, false, term.source_info);
            call_blocks.push(call_bb);
            analysis.block_deferred_on_entry.push(false);
            analysis.block_deferred_on_exit.push(false);
            analysis.block_primary_cause.push(None);
            analysis.block_primary_span.push(None);
            body.basic_blocks.as_mut()[bb].terminator =
                Terminator { source_info: term.source_info, kind: TerminatorKind::goto(call_bb) };
        }
        let mut safe_blocks = DenseBitSet::new_empty(body.basic_blocks.len());
        for bb in old_safe_blocks.iter() {
            safe_blocks.insert(bb);
        }
        for bb in call_blocks {
            safe_blocks.insert(bb);
        }
        analysis.safe_blocks = safe_blocks;
        body.basic_blocks.invalidate_cfg_cache();
    }
    if wants_observe {
        super::diagnostics::observe_analyzed_instance(tcx, instance, &body, &analysis);
    }
    let has_safe_loop = has_safe_loop(&body, &analysis);
    let needs_hybrid_sync_fallback = mode == rustc_session::config::PreemptMode::Hybrid
        && (analysis.summary.body_effect != BodyEffect::Preemptible
            || has_direct_non_async_safe_op(tcx, &body));
    let needs_sync_poll = has_safe_loop
        && (mode == rustc_session::config::PreemptMode::Sync || needs_hybrid_sync_fallback);
    if analysis.summary.body_effect == BodyEffect::Preemptible
        && !analysis.summary.has_any_return_obligation()
        && analysis.poison_blocks.is_empty()
        && !needs_sync_poll
    {
        return None;
    }
    instrument_body(tcx, &mut body, &analysis);
    super::verify::verify_post_opt(tcx, &body);
    crate::MirPass::run_pass(&crate::add_call_guards::CriticalCallEdges, tcx, &mut body);
    Some(body)
}

fn has_safe_loop(body: &Body<'_>, result: &PreemptHazardAnalysisResult) -> bool {
    let dominators = body.basic_blocks.dominators();
    body.basic_blocks.iter_enumerated().any(|(source, block)| {
        !block.is_cleanup
            && result.is_block_safe(source)
            && block.terminator.successors().any(|target| {
                !body.basic_blocks[target].is_cleanup
                    && result.is_block_safe(target)
                    && dominators.dominates(target, source)
            })
    })
}

fn has_direct_non_async_safe_op<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> bool {
    body.basic_blocks.iter().any(|block| {
        let TerminatorKind::Call { func, .. } = &block.terminator.kind else {
            return false;
        };
        let rustc_middle::ty::FnDef(def_id, _) = func.ty(&body.local_decls, tcx).kind() else {
            return false;
        };
        let Some(intrinsic) = tcx.intrinsic(def_id) else {
            return false;
        };
        let rustc_middle::ty::Intrinsic::Rustc(name) = intrinsic.name else {
            return true;
        };
        super::intrinsics::is_non_async_safe_rustc_intrinsic(name.as_str())
    })
}

pub(crate) fn instrument_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut Body<'tcx>,
    result: &PreemptHazardAnalysisResult,
) {
    if result.summary.is_section_protected_leaf()
        && result.poison_blocks.is_empty()
        && !result.needs_indefinite_poison
    {
        return;
    }
    if body.tainted_by_errors.is_some()
        || result.summary.is_runtime_internal()
        || body.source.promoted.is_some()
    {
        return;
    }
    let def_id = body.source.def_id();
    if super::analysis::is_naked_fn(tcx, def_id) {
        return;
    }
    let mode = tcx.sess.opts.unstable_opts.preempt_mode;
    if !mode.is_enabled() {
        return;
    }
    let items = RuntimeItems::new(tcx);
    if items.enter.is_none() || items.exit.is_none() {
        return;
    }

    let span = body.span;
    let source_info = SourceInfo::outermost(span);
    let original_block_count = body.basic_blocks.len();
    let (deferred_blocks, deferred_causes, deferred_spans) =
        coalesce_deferred_blocks(body, result, original_block_count);
    let has_any_deferred = (0..original_block_count)
        .map(BasicBlock::from_usize)
        .any(|bb| !body.basic_blocks[bb].is_cleanup && deferred_blocks.contains(bb));
    let all_non_cleanup_deferred = (0..original_block_count)
        .map(BasicBlock::from_usize)
        .all(|bb| body.basic_blocks[bb].is_cleanup || deferred_blocks.contains(bb));
    let mut cleanup_roots = Vec::new();
    if has_any_deferred {
        for bb in (0..original_block_count).map(BasicBlock::from_usize) {
            if body.basic_blocks[bb].is_cleanup {
                continue;
            }
            if let Some(UnwindAction::Cleanup(pad)) = body.basic_blocks[bb].terminator.unwind()
                && pad.index() < original_block_count
                && body.basic_blocks[*pad].is_cleanup
                && !cleanup_roots.contains(pad)
            {
                cleanup_roots.push(*pad);
            }
        }
    }
    let cleanup_root_states = cleanup_roots
        .iter()
        .map(|&pad| {
            let sources = (0..original_block_count)
                .map(BasicBlock::from_usize)
                .filter(|&bb| {
                    !body.basic_blocks[bb].is_cleanup
                        && body.basic_blocks[bb].terminator.unwind()
                            == Some(&UnwindAction::Cleanup(pad))
                })
                .map(|bb| deferred_blocks.contains(bb));
            let mut states = sources.collect::<Vec<_>>();
            let cleanup_predecessor =
                (0..original_block_count).map(BasicBlock::from_usize).any(|bb| {
                    body.basic_blocks[bb].is_cleanup
                        && body.basic_blocks[bb].terminator.successors().any(|succ| succ == pad)
                });
            if cleanup_predecessor {
                states.push(true);
            }
            let state = states
                .first()
                .copied()
                .filter(|first| states.iter().all(|source_state| source_state == first));
            (pad, state)
        })
        .collect::<Vec<_>>();
    let original_edges = body
        .basic_blocks
        .iter_enumerated()
        .flat_map(|(src, data)| data.terminator.successors().map(move |dst| (src, dst)))
        .collect::<Vec<_>>();
    let mut loop_edges = Vec::new();
    let mut async_loop_edges = Vec::new();
    let needs_hybrid_sync_fallback = mode == rustc_session::config::PreemptMode::Hybrid
        && (result.summary.body_effect != BodyEffect::Preemptible
            || has_direct_non_async_safe_op(tcx, body));
    if mode.emits_sync_polls()
        && items.poll.is_some()
        && !result.safe_blocks.is_empty()
        && (mode == rustc_session::config::PreemptMode::Sync || needs_hybrid_sync_fallback)
    {
        let dominators = body.basic_blocks.dominators().clone();
        for &(src, dst) in &original_edges {
            if src.index() >= original_block_count
                || dst.index() >= original_block_count
                || body.basic_blocks[src].is_cleanup
                || body.basic_blocks[dst].is_cleanup
                || deferred_blocks.contains(src)
                || deferred_blocks.contains(dst)
                || !result.is_block_safe(src)
                || !result.is_block_safe(dst)
                || !dominators.dominates(dst, src)
                || loop_edges.iter().any(|(old_src, old_dst)| *old_src == src && *old_dst == dst)
            {
                continue;
            }
            loop_edges.push((src, dst));
        }
    }
    if mode == rustc_session::config::PreemptMode::Async
        && tcx.sess.opts.optimize != rustc_session::config::OptLevel::No
        && items.region_safe.is_some()
        && !result.safe_blocks.is_empty()
        && result.summary.body_effect != BodyEffect::Preemptible
    {
        let dominators = body.basic_blocks.dominators().clone();
        for &(src, dst) in &original_edges {
            if src.index() >= original_block_count
                || dst.index() >= original_block_count
                || body.basic_blocks[src].is_cleanup
                || body.basic_blocks[dst].is_cleanup
                || deferred_blocks.contains(src)
                || deferred_blocks.contains(dst)
                || !result.is_block_safe(src)
                || !result.is_block_safe(dst)
                || !dominators.dominates(dst, src)
                || async_loop_edges.iter().any(|(old_src, old_dst)| {
                    *old_src == src && *old_dst == dst
                })
            {
                continue;
            }
            async_loop_edges.push((src, dst));
        }
    }
    let needs_indefinite_poison = result.needs_indefinite_poison;
    let mut poison_blocks = result
        .poison_blocks
        .iter()
        .filter(|bb| bb.index() < original_block_count)
        .collect::<Vec<_>>();
    if needs_indefinite_poison && poison_blocks.is_empty() {
        let fallback = result
            .block_deferred_on_entry
            .iter_enumerated()
            .find_map(|(bb, deferred)| {
                ((*deferred || result.block_deferred_on_exit[bb])
                    && bb.index() < original_block_count
                    && !body.basic_blocks[bb].is_cleanup)
                    .then_some(bb)
            })
            .unwrap_or(START_BLOCK);
        poison_blocks.push(fallback);
    }
    let has_poison = items.poison.is_some() && !poison_blocks.is_empty();
    let needs_active_guard =
        !all_non_cleanup_deferred && cleanup_root_states.iter().any(|(_, state)| state.is_none());
    if !has_any_deferred && loop_edges.is_empty() && async_loop_edges.is_empty() && !has_poison {
        return;
    }

    let active =
        needs_active_guard.then(|| body.local_decls.push(LocalDecl::new(tcx.types.bool, span)));
    let state_ptr = has_any_deferred.then(|| {
        body.local_decls.push(LocalDecl::new(Ty::new_imm_ptr(tcx, tcx.types.unit), span))
    });
    let unit = body.local_decls.push(LocalDecl::new(tcx.types.unit, span));
    let mut start_stmts = Vec::new();
    if let Some(active) = active {
        start_stmts.push(Statement::new(source_info, StatementKind::StorageLive(active)));
        start_stmts.push(bool_assign(tcx, active, false, source_info));
    }
    if let Some(state_ptr) = state_ptr {
        let ptr_ty = Ty::new_imm_ptr(tcx, tcx.types.unit);
        start_stmts.push(Statement::new(source_info, StatementKind::StorageLive(state_ptr)));
        start_stmts.push(Statement::new(
            source_info,
            StatementKind::Assign(Box::new((
                Place::from(state_ptr),
                Rvalue::Use(
                    Operand::Constant(Box::new(ConstOperand {
                        span,
                        user_ty: None,
                        const_: Const::Val(
                            ConstValue::Scalar(Scalar::from_target_usize(0, &tcx)),
                            ptr_ty,
                        ),
                    })),
                    WithRetag::No,
                ),
            ))),
        ));
    }
    start_stmts.push(Statement::new(source_info, StatementKind::StorageLive(unit)));

    let mut counter = None;
    let poll_budget = tcx.sess.opts.unstable_opts.preempt_poll_budget;
    if !loop_edges.is_empty() && poll_budget > 0 {
        let local = body.local_decls.push(LocalDecl::new(tcx.types.usize, span));
        counter = Some(local);
        start_stmts.push(Statement::new(source_info, StatementKind::StorageLive(local)));
        start_stmts.push(assign_usize(tcx, local, poll_budget, source_info));
    }

    let mut edge_blocks = Vec::new();
    for &(src, dst) in &original_edges {
        if src.index() >= original_block_count || dst.index() >= original_block_count {
            continue;
        }
        if body.basic_blocks[src].is_cleanup || body.basic_blocks[dst].is_cleanup {
            continue;
        }
        let source_deferred = deferred_blocks.contains(src);
        let target_deferred = deferred_blocks.contains(dst);
        let entering = !source_deferred && target_deferred;
        let leaving = source_deferred && !target_deferred;
        if !entering && !leaving {
            continue;
        }
        if edge_blocks.iter().any(|(old_src, old_dst, _)| *old_src == src && *old_dst == dst) {
            continue;
        }
        let active_block = if let Some(active) = active {
            add_block(
                body,
                vec![bool_assign(tcx, active, entering, source_info)],
                TerminatorKind::goto(dst),
                false,
                source_info,
            )
        } else {
            dst
        };
        let term = if entering {
            let cause = deferred_causes[dst]
                .map_or(result.summary.diagnostic_cause.as_u32(), DiagnosticCause::as_u32);
            let enter_span = deferred_spans[dst]
                .unwrap_or_else(|| body.basic_blocks[dst].terminator.source_info.span);
            let enter_source_info = SourceInfo::outermost(enter_span);
            add_call_block(
                tcx,
                body,
                items.enter.unwrap(),
                vec![u32_argument(tcx, cause, enter_span)],
                Place::from(state_ptr.unwrap()),
                active_block,
                UnwindAction::Unreachable,
                enter_source_info,
                Vec::new(),
                false,
            )
        } else {
            add_call_block(
                tcx,
                body,
                items.exit.unwrap(),
                vec![Spanned {
                    node: Operand::Copy(Place::from(state_ptr.unwrap())),
                    span: source_info.span,
                }],
                Place::from(unit),
                active_block,
                UnwindAction::Unreachable,
                source_info,
                Vec::new(),
                false,
            )
        };
        edge_blocks.push((src, dst, term));
    }
    for &(src, dst, trampoline) in &edge_blocks {
        redirect_edge(body, src, dst, trampoline);
    }
    for (src, header) in loop_edges {
        if poll_budget == 0 {
            let poll_block = add_call_block(
                tcx,
                body,
                items.poll.unwrap(),
                Vec::new(),
                Place::from(unit),
                header,
                UnwindAction::Unreachable,
                source_info,
                Vec::new(),
                false,
            );
            redirect_edge(body, src, header, poll_block);
        } else if let Some(counter) = counter {
            let continue_block =
                add_block(body, Vec::new(), TerminatorKind::goto(header), false, source_info);
            let reset_block = add_block(
                body,
                vec![assign_usize(tcx, counter, poll_budget, source_info)],
                TerminatorKind::goto(header),
                false,
                source_info,
            );
            let poll_block = add_call_block(
                tcx,
                body,
                items.poll.unwrap(),
                Vec::new(),
                Place::from(unit),
                reset_block,
                UnwindAction::Unreachable,
                source_info,
                Vec::new(),
                false,
            );
            let one = usize_constant(tcx, 1, span);
            let decrement = Statement::new(
                source_info,
                StatementKind::Assign(Box::new((
                    Place::from(counter),
                    Rvalue::BinaryOp(
                        BinOp::Sub,
                        Box::new((Operand::Copy(Place::from(counter)), one)),
                    ),
                ))),
            );
            let decrement_block = add_block(
                body,
                vec![decrement],
                TerminatorKind::goto(continue_block),
                false,
                source_info,
            );
            let switch = add_block(
                body,
                Vec::new(),
                TerminatorKind::SwitchInt {
                    discr: Operand::Copy(Place::from(counter)),
                    targets: SwitchTargets::static_if(1, poll_block, decrement_block),
                },
                false,
                source_info,
            );
            redirect_edge(body, src, header, switch);
        }
    }
    for (src, header) in async_loop_edges {
        let safe_block = add_call_block(
            tcx,
            body,
            items.region_safe.unwrap(),
            Vec::new(),
            Place::from(unit),
            header,
            UnwindAction::Unreachable,
            source_info,
            Vec::new(),
            false,
        );
        redirect_edge(body, src, header, safe_block);
    }

    let poison_on_start = items.poison.is_some() && poison_blocks.contains(&START_BLOCK);

    if let Some(poison_fn) = items.poison {
        for &poison_block in &poison_blocks {
            if poison_block == START_BLOCK {
                continue;
            }
            if body.basic_blocks[poison_block].is_cleanup {
                let bb_data = body.basic_blocks[poison_block].clone();
                let bb_info = bb_data.terminator.source_info;
                let bb_body = add_block(
                    body,
                    bb_data.statements.to_vec(),
                    bb_data.terminator.kind,
                    true,
                    bb_info,
                );
                let block = &mut body.basic_blocks.as_mut()[poison_block];
                block.statements.clear();
                block.terminator = Terminator {
                    source_info: bb_info,
                    kind: TerminatorKind::Call {
                        func: Operand::function_handle(tcx, poison_fn, &[], bb_info.span),
                        args: Box::new([]),
                        destination: Place::from(unit),
                        target: Some(bb_body),
                        unwind: UnwindAction::Terminate(UnwindTerminateReason::InCleanup),
                        call_source: CallSource::Misc,
                        fn_span: bb_info.span,
                    },
                };
            } else {
                let prior_count = body.basic_blocks.len();
                let poison = add_call_block(
                    tcx,
                    body,
                    poison_fn,
                    Vec::new(),
                    Place::from(unit),
                    poison_block,
                    UnwindAction::Unreachable,
                    source_info,
                    Vec::new(),
                    false,
                );
                redirect_all_to_before(body, poison_block, poison, prior_count);
            }
        }
    }

    // Ensure unwind cleanup roots acquire deferral while unwinding out of safe normal blocks.
    for &(pad, state) in &cleanup_root_states {
        let pad_data = body.basic_blocks[pad].clone();
        let pad_span = pad_data.terminator.source_info;
        let pad_body =
            add_block(body, pad_data.statements.to_vec(), pad_data.terminator.kind, true, pad_span);
        let enter_cleanup = (state != Some(true)).then(|| {
            let enter_target = if let Some(active) = active {
                add_block(
                    body,
                    vec![bool_assign(tcx, active, true, pad_span)],
                    TerminatorKind::goto(pad_body),
                    true,
                    pad_span,
                )
            } else {
                pad_body
            };
            add_call_block(
                tcx,
                body,
                items.enter.unwrap(),
                vec![u32_argument(tcx, DeferralCauseKind::UnwindCleanup.as_u32(), pad_span.span)],
                Place::from(state_ptr.unwrap()),
                enter_target,
                UnwindAction::Terminate(UnwindTerminateReason::InCleanup),
                pad_span,
                Vec::new(),
                true,
            )
        });
        let terminator = match state {
            Some(true) => TerminatorKind::goto(pad_body),
            Some(false) => TerminatorKind::goto(enter_cleanup.unwrap()),
            None => {
                if let Some(active) = active {
                    TerminatorKind::SwitchInt {
                        discr: Operand::Copy(Place::from(active)),
                        targets: SwitchTargets::static_if(1, pad_body, enter_cleanup.unwrap()),
                    }
                } else {
                    TerminatorKind::goto(enter_cleanup.unwrap())
                }
            }
        };
        let pad_block = &mut body.basic_blocks.as_mut()[pad];
        pad_block.statements.clear();
        pad_block.terminator = Terminator { source_info: pad_span, kind: terminator };
    }

    // Route deferred unwinds without a landing pad through a synthetic cleanup block.
    let mut synthetic_unwind_pad = None;
    for bb in (0..original_block_count).map(BasicBlock::from_usize) {
        if body.basic_blocks[bb].is_cleanup || !deferred_blocks.contains(bb) {
            continue;
        }
        if body.basic_blocks[bb].terminator.unwind() == Some(&UnwindAction::Continue) {
            let pad = *synthetic_unwind_pad.get_or_insert_with(|| {
                add_block(body, Vec::new(), TerminatorKind::UnwindResume, true, source_info)
            });
            if let Some(unwind) = body.basic_blocks.as_mut()[bb].terminator.unwind_mut() {
                *unwind = UnwindAction::Cleanup(pad);
            }
        }
    }

    let start_data = body.basic_blocks[START_BLOCK].clone();
    let start_enter_span = result.block_primary_span[START_BLOCK]
        .unwrap_or_else(|| start_data.terminator.source_info.span);
    let start_body = add_block(
        body,
        start_data.statements.to_vec(),
        start_data.terminator.kind,
        start_data.is_cleanup,
        start_data.terminator.source_info,
    );
    redirect_all_to(body, START_BLOCK, start_body);

    let mut entry_target = start_body;
    if poison_on_start {
        entry_target = add_call_block(
            tcx,
            body,
            items.poison.unwrap(),
            Vec::new(),
            Place::from(unit),
            entry_target,
            UnwindAction::Unreachable,
            source_info,
            Vec::new(),
            false,
        );
    }
    if deferred_blocks.contains(START_BLOCK) {
        let cause = deferred_causes[START_BLOCK]
            .map_or(result.summary.diagnostic_cause.as_u32(), DiagnosticCause::as_u32);
        let enter_source_info = SourceInfo::outermost(start_enter_span);
        if let Some(active) = active {
            entry_target = add_block(
                body,
                vec![bool_assign(tcx, active, true, source_info)],
                TerminatorKind::goto(entry_target),
                false,
                source_info,
            );
        }
        entry_target = add_call_block(
            tcx,
            body,
            items.enter.unwrap(),
            vec![u32_argument(tcx, cause, start_enter_span)],
            Place::from(state_ptr.unwrap()),
            entry_target,
            UnwindAction::Unreachable,
            enter_source_info,
            Vec::new(),
            false,
        );
    }
    let start_term = TerminatorKind::goto(entry_target);
    let start = &mut body.basic_blocks.as_mut()[START_BLOCK];
    start.statements.clear();
    start.statements.extend(start_stmts);
    start.terminator = Terminator { source_info, kind: start_term };

    let terminal_blocks = (0..body.basic_blocks.len())
        .map(BasicBlock::from_usize)
        .filter(|&bb| {
            matches!(
                body.basic_blocks[bb].terminator.kind,
                TerminatorKind::Return
                    | TerminatorKind::UnwindResume
                    | TerminatorKind::TailCall { .. }
                    | TerminatorKind::CoroutineDrop
            )
        })
        .collect::<Vec<_>>();
    for bb in terminal_blocks {
        let cleanup = body.basic_blocks[bb].is_cleanup;
        let should_exit = (cleanup && has_any_deferred)
            || (bb.index() < original_block_count && deferred_blocks.contains(bb))
            || (bb == start_body && deferred_blocks.contains(START_BLOCK));
        if should_exit {
            direct_terminal_exit(
                tcx,
                body,
                bb,
                active,
                unit,
                state_ptr.unwrap(),
                items.exit.unwrap(),
                cleanup,
                counter,
            );
        } else {
            let term_info = body.basic_blocks[bb].terminator.source_info;
            let stmts = &mut body.basic_blocks.as_mut()[bb].statements;
            if let Some(active) = active {
                stmts.push(Statement::new(term_info, StatementKind::StorageDead(active)));
            }
            if let Some(state_ptr) = state_ptr {
                stmts.push(Statement::new(term_info, StatementKind::StorageDead(state_ptr)));
            }
            stmts.push(Statement::new(term_info, StatementKind::StorageDead(unit)));
            if let Some(counter) = counter {
                stmts.push(Statement::new(term_info, StatementKind::StorageDead(counter)));
            }
        }
    }
    body.basic_blocks.invalidate_cfg_cache();
}

fn coalesce_deferred_blocks(
    body: &Body<'_>,
    result: &PreemptHazardAnalysisResult,
    block_count: usize,
) -> (
    DenseBitSet<BasicBlock>,
    IndexVec<BasicBlock, Option<DiagnosticCause>>,
    IndexVec<BasicBlock, Option<Span>>,
) {
    let mut deferred = DenseBitSet::new_empty(block_count);
    let mut causes = result.block_primary_cause.clone();
    let mut spans = result.block_primary_span.clone();
    let mut predecessors = vec![Vec::new(); block_count];
    for source in (0..block_count).map(BasicBlock::from_usize) {
        if body.basic_blocks[source].is_cleanup {
            continue;
        }
        if is_deferred_block(result, source) {
            deferred.insert(source);
        }
        for target in body.basic_blocks[source].terminator.successors() {
            if target.index() < block_count && !body.basic_blocks[target].is_cleanup {
                predecessors[target.index()].push(source);
            }
        }
    }
    let safe_cycles = safe_cycle_blocks(body, result, block_count);
    loop {
        let mut changed = false;
        for bb in (0..block_count).map(BasicBlock::from_usize) {
            if body.basic_blocks[bb].is_cleanup
                || deferred.contains(bb)
                || bb == START_BLOCK
                || safe_cycles.contains(bb)
                || is_user_code_block(&body.basic_blocks[bb].terminator.kind)
                || !result.is_block_safe(bb)
            {
                continue;
            }
            let preds = &predecessors[bb.index()];
            if !preds.iter().any(|&pred| deferred.contains(pred)) {
                continue;
            }
            let mut has_normal_successor = false;
            let mut all_successors_deferred = true;
            for successor in body.basic_blocks[bb].terminator.successors() {
                if successor.index() < block_count && !body.basic_blocks[successor].is_cleanup {
                    has_normal_successor = true;
                    if !deferred.contains(successor) {
                        all_successors_deferred = false;
                        break;
                    }
                }
            }
            if !has_normal_successor && !preds.iter().all(|&pred| deferred.contains(pred)) {
                continue;
            }
            if !all_successors_deferred {
                continue;
            }
            let inherited = body.basic_blocks[bb]
                .terminator
                .successors()
                .find(|&successor| successor.index() < block_count && deferred.contains(successor))
                .or_else(|| preds.iter().copied().find(|&pred| deferred.contains(pred)));
            if let Some(inherited) = inherited {
                causes[bb] = causes[inherited];
                spans[bb] =
                    spans[inherited].or(Some(body.basic_blocks[bb].terminator.source_info.span));
            }
            deferred.insert(bb);
            changed = true;
        }
        if !changed {
            break;
        }
    }
    (deferred, causes, spans)
}

fn is_user_code_block(kind: &TerminatorKind<'_>) -> bool {
    match kind {
        TerminatorKind::Call { target: Some(_), .. }
        | TerminatorKind::Drop { .. }
        | TerminatorKind::TailCall { .. } => true,
        TerminatorKind::Goto { .. }
        | TerminatorKind::SwitchInt { .. }
        | TerminatorKind::UnwindResume
        | TerminatorKind::UnwindTerminate(_)
        | TerminatorKind::Return
        | TerminatorKind::Unreachable
        | TerminatorKind::Call { target: None, .. }
        | TerminatorKind::Assert { .. }
        | TerminatorKind::Yield { .. }
        | TerminatorKind::CoroutineDrop
        | TerminatorKind::FalseEdge { .. }
        | TerminatorKind::FalseUnwind { .. }
        | TerminatorKind::InlineAsm { .. } => false,
    }
}

fn safe_cycle_blocks(
    body: &Body<'_>,
    result: &PreemptHazardAnalysisResult,
    block_count: usize,
) -> DenseBitSet<BasicBlock> {
    let is_safe = |index: usize| {
        let bb = BasicBlock::from_usize(index);
        !body.basic_blocks[bb].is_cleanup && result.is_block_safe(bb)
    };
    let mut successors = vec![Vec::new(); block_count];
    let mut predecessors = vec![Vec::new(); block_count];
    for source in 0..block_count {
        if !is_safe(source) {
            continue;
        }
        for target in body.basic_blocks[BasicBlock::from_usize(source)].terminator.successors() {
            if target.index() < block_count && is_safe(target.index()) {
                successors[source].push(target.index());
                predecessors[target.index()].push(source);
            }
        }
    }
    let mut visited = vec![false; block_count];
    let mut order = Vec::new();
    for start in 0..block_count {
        if !is_safe(start) || visited[start] {
            continue;
        }
        visited[start] = true;
        let mut stack = vec![(start, 0)];
        while let Some(&(node, next_index)) = stack.last() {
            if next_index < successors[node].len() {
                let next = successors[node][next_index];
                stack.last_mut().unwrap().1 += 1;
                if !visited[next] {
                    visited[next] = true;
                    stack.push((next, 0));
                }
            } else {
                stack.pop();
                order.push(node);
            }
        }
    }
    let mut component = vec![usize::MAX; block_count];
    let mut components = Vec::new();
    for &start in order.iter().rev() {
        if component[start] != usize::MAX {
            continue;
        }
        let id = components.len();
        let mut members = Vec::new();
        let mut stack = vec![start];
        component[start] = id;
        while let Some(node) = stack.pop() {
            members.push(node);
            for &next in &predecessors[node] {
                if component[next] == usize::MAX {
                    component[next] = id;
                    stack.push(next);
                }
            }
        }
        components.push(members);
    }
    let mut cycle_blocks = DenseBitSet::new_empty(block_count);
    for members in components {
        if members.len() > 1 {
            for member in members {
                cycle_blocks.insert(BasicBlock::from_usize(member));
            }
        } else if let Some(&member) = members.first()
            && successors[member].contains(&member)
        {
            cycle_blocks.insert(BasicBlock::from_usize(member));
        }
    }
    cycle_blocks
}

fn is_deferred_block(result: &PreemptHazardAnalysisResult, bb: BasicBlock) -> bool {
    result.block_deferred_on_entry[bb] || result.block_deferred_on_exit[bb]
}

fn direct_terminal_exit<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut Body<'tcx>,
    bb: BasicBlock,
    active: Option<Local>,
    unit: Local,
    state_ptr: Local,
    exit: rustc_hir::def_id::DefId,
    cleanup: bool,
    counter: Option<Local>,
) {
    let old = body.basic_blocks[bb].terminator.clone();
    let locals = [active, Some(state_ptr), Some(unit), counter]
        .into_iter()
        .flatten()
        .collect::<Vec<_>>();
    let terminal = add_block(
        body,
        locals
            .iter()
            .copied()
            .map(|local| Statement::new(old.source_info, StatementKind::StorageDead(local)))
            .collect(),
        old.kind,
        cleanup,
        old.source_info,
    );
    let exit_block = add_call_block(
        tcx,
        body,
        exit,
        vec![Spanned {
            node: Operand::Copy(Place::from(state_ptr)),
            span: old.source_info.span,
        }],
        Place::from(unit),
        terminal,
        if cleanup {
            UnwindAction::Terminate(UnwindTerminateReason::InCleanup)
        } else {
            UnwindAction::Unreachable
        },
        old.source_info,
        Vec::new(),
        cleanup,
    );
    body.basic_blocks.as_mut()[bb].terminator.kind = TerminatorKind::goto(exit_block);
}

fn add_call_block<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut Body<'tcx>,
    callee: rustc_hir::def_id::DefId,
    args: Vec<Spanned<Operand<'tcx>>>,
    destination: Place<'tcx>,
    target: BasicBlock,
    unwind: UnwindAction,
    source_info: SourceInfo,
    statements: Vec<Statement<'tcx>>,
    cleanup: bool,
) -> BasicBlock {
    let term = TerminatorKind::Call {
        func: Operand::function_handle(tcx, callee, &[], source_info.span),
        args: args.into_boxed_slice(),
        destination,
        target: Some(target),
        unwind,
        call_source: CallSource::Misc,
        fn_span: source_info.span,
    };
    add_block(body, statements, term, cleanup, source_info)
}

fn add_block<'tcx>(
    body: &mut Body<'tcx>,
    statements: Vec<Statement<'tcx>>,
    kind: TerminatorKind<'tcx>,
    cleanup: bool,
    source_info: SourceInfo,
) -> BasicBlock {
    let mut data = BasicBlockData::new(Terminator { source_info, kind }, cleanup);
    data.statements.extend(statements);
    body.basic_blocks.as_mut().push(data)
}

fn redirect_edge(body: &mut Body<'_>, src: BasicBlock, dst: BasicBlock, replacement: BasicBlock) {
    body.basic_blocks.as_mut()[src].terminator.successors_mut(|target| {
        if *target == dst {
            *target = replacement
        }
    });
}

fn redirect_all_to(body: &mut Body<'_>, dst: BasicBlock, replacement: BasicBlock) {
    let count = body.basic_blocks.len();
    redirect_all_to_before(body, dst, replacement, count);
}

fn redirect_all_to_before(
    body: &mut Body<'_>,
    dst: BasicBlock,
    replacement: BasicBlock,
    count: usize,
) {
    let blocks = body.basic_blocks.as_mut();
    for src in (0..count).map(BasicBlock::from_usize) {
        blocks[src].terminator.successors_mut(|target| {
            if *target == dst {
                *target = replacement;
            }
        });
    }
}

fn bool_assign<'tcx>(
    tcx: TyCtxt<'tcx>,
    local: Local,
    value: bool,
    source_info: SourceInfo,
) -> Statement<'tcx> {
    Statement::new(
        source_info,
        StatementKind::Assign(Box::new((
            Place::from(local),
            Rvalue::Use(
                Operand::Constant(Box::new(ConstOperand {
                    span: source_info.span,
                    user_ty: None,
                    const_: Const::from_bool(tcx, value),
                })),
                WithRetag::No,
            ),
        ))),
    )
}

fn assign_usize<'tcx>(
    tcx: TyCtxt<'tcx>,
    local: Local,
    value: usize,
    source_info: SourceInfo,
) -> Statement<'tcx> {
    Statement::new(
        source_info,
        StatementKind::Assign(Box::new((
            Place::from(local),
            Rvalue::Use(usize_constant(tcx, value, source_info.span), WithRetag::No),
        ))),
    )
}

fn usize_constant<'tcx>(tcx: TyCtxt<'tcx>, value: usize, span: Span) -> Operand<'tcx> {
    Operand::Constant(Box::new(ConstOperand {
        span,
        user_ty: None,
        const_: Const::Val(ConstValue::from_target_usize(value as u64, &tcx), tcx.types.usize),
    }))
}

fn u32_argument<'tcx>(tcx: TyCtxt<'tcx>, value: u32, span: Span) -> Spanned<Operand<'tcx>> {
    let size = Size::from_bytes(4);
    let constant = Const::from_scalar(tcx, Scalar::from_uint(value, size), tcx.types.u32);
    Spanned {
        node: Operand::Constant(Box::new(ConstOperand { span, user_ty: None, const_: constant })),
        span,
    }
}
