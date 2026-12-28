use rustc_attr_ir::InlineAttr;
use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_index::IndexVec;
use rustc_index::bit_set::DenseBitSet;
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::middle::preempt::{
    BodyEffect, DeferralCauseKind, PreemptSummary, ReturnObligation, is_preempt_boundary_attr,
    has_preempt_uninstrumented_attr, is_preempt_runtime_attr, preempt_root_kind,
};
use rustc_middle::mir::*;
use rustc_middle::ty::{self, Instance, Ty, TyCtxt, TypingEnv};
use rustc_span::{Span, Spanned, sym};

use super::compose::compose_direct_call;
use super::domains::{
    AbstractState, PointerOrigin, def_id_is_ptr_addr, is_non_escaping_null_or_align_check,
    SyncTargetSet, operand_is_global_static, operand_sync_targets, place_sync_targets,
    ptr_like_pointee, rvalue_arg_dep_mask, rvalue_is_global_static,
    rvalue_is_mutable_global_static, rvalue_uses_any, transfer_block_liveness_backward,
    ty_can_carry_unknown_raw, ty_contains_fn_ptr, ty_contains_non_send_shared_ref, ty_owns_dyn,
};
pub(crate) use super::solver::{fully_monomorphized_body, is_naked_fn};
use super::sync_locks::{
    SyncTarget, SyncTargetBase, acquire_reaches_without_release, call_atomic_ordering_flags,
    compute_sync_critical_section, has_unreleased_acquire_reaching_return,
    output_ty_looks_like_sync_guard, ty_is_excluded_refcount_wrapper,
    ty_looks_like_sync_guard_with_extra_roots,
};

macro_rules! mark_local {
    ($analysis:ident, $bb:expr, $cause:expr, $span:expr $(,)?) => {
        mark_deferred(
            $bb,
            $cause,
            $span,
            &mut $analysis.deferred,
            &mut $analysis.causes,
            &mut $analysis.spans,
        )
    };
}

#[derive(Clone, Debug)]
pub(crate) struct PreemptHazardAnalysisResult {
    pub summary: PreemptSummary,
    pub block_deferred_on_entry: IndexVec<BasicBlock, bool>,
    pub block_deferred_on_exit: IndexVec<BasicBlock, bool>,
    pub split_before_safe_call: DenseBitSet<BasicBlock>,
    pub block_primary_cause: IndexVec<BasicBlock, Option<DeferralCauseKind>>,
    pub block_primary_span: IndexVec<BasicBlock, Option<Span>>,
    pub safe_blocks: DenseBitSet<BasicBlock>,
    pub poison_blocks: DenseBitSet<BasicBlock>,
    pub needs_indefinite_poison: bool,
}

impl PreemptHazardAnalysisResult {
    pub(crate) fn is_block_safe(&self, bb: BasicBlock) -> bool {
        self.safe_blocks.contains(bb)
    }
}

pub(crate) fn analyze_for_lowering<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
) -> PreemptHazardAnalysisResult {
    let summary = rustc_middle::middle::preempt::lookup_codegen_summary(tcx, instance);
    let mut summaries = FxHashMap::default();
    summaries.insert(instance, summary);
    for &callee in tcx.preempt_direct_callees(instance) {
        summaries
            .entry(callee)
            .or_insert_with(|| rustc_middle::middle::preempt::lookup_codegen_summary(tcx, callee));
    }
    let mut result = analyze_body_with_summaries(tcx, instance, body, &summaries);
    result.summary = summary;
    result
}

pub(crate) fn analyze_summary<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
) -> PreemptSummary {
    analyze_body_with_summaries(tcx, instance, body, summaries).summary
}

struct AnalysisState {
    domains: AbstractState,
    call_metadata: IndexVec<BasicBlock, CallMetadata>,
    deferred: IndexVec<BasicBlock, bool>,
    term_deferred: IndexVec<BasicBlock, bool>,
    causes: IndexVec<BasicBlock, Option<DeferralCauseKind>>,
    spans: IndexVec<BasicBlock, Option<Span>>,
    poison: DenseBitSet<BasicBlock>,
    callee_poison: DenseBitSet<BasicBlock>,
    sync_acquire_blocks: DenseBitSet<BasicBlock>,
    sync_release_blocks: DenseBitSet<BasicBlock>,
    call_sync_release_blocks: DenseBitSet<BasicBlock>,
    drop_sync_release_blocks: DenseBitSet<BasicBlock>,
    unsafe_deref_blocks: DenseBitSet<BasicBlock>,
    has_sync_acquire: bool,
    has_sync_release: bool,
    has_thread_id: bool,
    has_thread_local_ref: bool,
    has_tls_value_read: bool,
    tied_args_mask: u64,
    stores_arg_to_upvar: bool,
    unknown_raw_args_mask: u64,
    body_cause: DeferralCauseKind,
    escapes_arg_to_global: bool,
}

#[derive(Clone, Copy, Default)]
struct CallMetadata {
    is_mem_forget: bool,
    is_ptr_addr: bool,
}

impl AnalysisState {
    fn new<'tcx>(
        tcx: TyCtxt<'tcx>,
        env: TypingEnv<'tcx>,
        instance: Instance<'tcx>,
        body: &Body<'tcx>,
        summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    ) -> Self {
        let blocks = body.basic_blocks.len();
        let mut call_metadata = IndexVec::from_elem_n(CallMetadata::default(), blocks);
        for (bb, block) in body.basic_blocks.iter_enumerated() {
            let TerminatorKind::Call { func, .. } = &block.terminator.kind else {
                continue;
            };
            let ty::FnDef(def_id, _) = func.ty(&body.local_decls, tcx).kind() else {
                continue;
            };
            let crate_name = tcx.crate_name(def_id.krate);
            if crate_name == sym::core || crate_name == sym::std {
                call_metadata[bb] = CallMetadata {
                    is_mem_forget: tcx.is_diagnostic_item(sym::mem_forget, def_id),
                    is_ptr_addr: def_id_is_ptr_addr(tcx, def_id),
                };
            }
        }
        Self {
            domains: AbstractState::new(tcx, env, instance, body),
            call_metadata,
            deferred: IndexVec::from_elem_n(false, blocks),
            term_deferred: IndexVec::from_elem_n(false, blocks),
            causes: IndexVec::from_elem_n(None, blocks),
            spans: IndexVec::from_elem_n(None, blocks),
            poison: DenseBitSet::new_empty(blocks),
            callee_poison: DenseBitSet::new_empty(blocks),
            sync_acquire_blocks: DenseBitSet::new_empty(blocks),
            sync_release_blocks: DenseBitSet::new_empty(blocks),
            call_sync_release_blocks: DenseBitSet::new_empty(blocks),
            drop_sync_release_blocks: DenseBitSet::new_empty(blocks),
            unsafe_deref_blocks: DenseBitSet::new_empty(blocks),
            has_sync_acquire: summaries
                .get(&instance)
                .is_some_and(|summary| summary.has_sync_acquire),
            has_sync_release: summaries
                .get(&instance)
                .is_some_and(|summary| summary.has_sync_release),
            has_thread_id: preempt_root_kind(tcx, instance.def_id())
                == Some(rustc_middle::middle::preempt::PreemptRootKind::ThreadId),
            has_thread_local_ref: false,
            has_tls_value_read: false,
            tied_args_mask: 0,
            stores_arg_to_upvar: false,
            unknown_raw_args_mask: 0,
            body_cause: DeferralCauseKind::Unknown,
            escapes_arg_to_global: false,
        }
    }
}

fn place_is_preempt_guard_free<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    place: Place<'tcx>,
    state: &AbstractState,
) -> bool {
    if place.projection.is_empty() {
        state.local_is_guard_free(tcx, env, body, place.local)
    } else {
        place.ty(body, tcx).ty.is_preempt_guard_free(tcx, env)
    }
}

fn place_is_preempt_value<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    place: Place<'tcx>,
    state: &AbstractState,
) -> bool {
    if place.projection.is_empty() {
        state.local_is_preempt_value(tcx, env, body, place.local)
    } else {
        place.ty(body, tcx).ty.is_preempt_value(tcx, env)
    }
}

fn operand_is_preempt_guard_free<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    operand: &Operand<'tcx>,
    state: &AbstractState,
) -> bool {
    if let Some(place) = operand.place()
        && place.projection.is_empty()
    {
        state.local_is_guard_free(tcx, env, body, place.local)
    } else {
        operand.ty(&body.local_decls, tcx).is_preempt_guard_free(tcx, env)
    }
}

fn operand_is_preempt_value<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    operand: &Operand<'tcx>,
    state: &AbstractState,
) -> bool {
    if let Some(place) = operand.place()
        && place.projection.is_empty()
    {
        state.local_is_preempt_value(tcx, env, body, place.local)
    } else {
        operand.ty(&body.local_decls, tcx).is_preempt_value(tcx, env)
    }
}

fn operand_needs_drop<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    operand: &Operand<'tcx>,
    state: &AbstractState,
) -> bool {
    if let Some(place) = operand.place()
        && place.projection.is_empty()
    {
        state.local_needs_drop(tcx, env, body, place.local)
    } else {
        operand.ty(&body.local_decls, tcx).needs_drop(tcx, env)
    }
}

pub(crate) fn analyze_body_with_summaries<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
) -> PreemptHazardAnalysisResult {
    let env = TypingEnv::fully_monomorphized();
    let block_count = body.basic_blocks.len();
    let mut analysis = AnalysisState::new(tcx, env, instance, body, summaries);
    if let ty::InstanceKind::Shim(ty::ShimKind::Reify(
        _,
        Some(ty::ReifyReason::PreemptIndirect { poison: shim_poison, .. }),
    )) = instance.def
    {
        let target_requires_caller = body.basic_blocks.iter().any(|block| {
            let TerminatorKind::Call { func, .. } = &block.terminator.kind else {
                return false;
            };
            let Some(callee) = args_instance(tcx, body, func) else {
                return true;
            };
            summaries
                .get(&callee)
                .is_none_or(|summary| summary.body_effect == BodyEffect::RequiresCallerDeferral)
        });
        let has_return = body
            .basic_blocks
            .iter()
            .any(|block| matches!(block.terminator.kind, TerminatorKind::Return));
        if target_requires_caller || !shim_poison || !has_return {
            for (bb, block) in body.basic_blocks.iter_enumerated() {
                mark_local!(analysis, bb, DeferralCauseKind::OpaqueIndirectCall, body.span);
                analysis.term_deferred[bb] = true;
                if shim_poison
                    && (target_requires_caller
                        || !has_return
                        || matches!(block.terminator.kind, TerminatorKind::Return))
                {
                    analysis.poison.insert(bb);
                }
            }
        } else {
            for (bb, block) in body.basic_blocks.iter_enumerated() {
                if matches!(block.terminator.kind, TerminatorKind::Return) {
                    analysis.poison.insert(bb);
                    mark_local!(analysis, bb, DeferralCauseKind::OpaqueIndirectCall, body.span);
                }
            }
        }
    }

    propagate_body_fixed_point(tcx, env, body, summaries, &mut analysis);

    let paired_releases = if analysis.sync_acquire_blocks.is_empty() {
        Vec::new()
    } else {
        analyze_sync_targets_and_guards(tcx, env, body, summaries, &mut analysis)
    };

    mark_live_obligations(body, &mut analysis);
    mark_thread_id_branches(body, &mut analysis);
    let output_ty = body.return_ty();
    let has_unreleased_sync_acquire = analysis.has_sync_acquire
        && has_unreleased_acquire_reaching_return(
            body,
            &analysis.sync_acquire_blocks,
            &analysis.sync_release_blocks,
            &paired_releases,
        );
    let sync_returns_guard = has_unreleased_sync_acquire
        && (!analysis.domains.local_is_guard_free(tcx, env, body, RETURN_PLACE)
            || (analysis.domains.local_needs_drop(tcx, env, body, RETURN_PLACE)
                && output_ty_looks_like_sync_guard(
                    tcx,
                    env,
                    body,
                    &analysis.domains.global_static_locals,
                    output_ty,
                )));
    let thread_id_returns_guard = analysis.has_thread_id
        && (!analysis.domains.local_is_guard_free(tcx, env, body, RETURN_PLACE)
            || (!analysis.domains.local_is_preempt_value(tcx, env, body, RETURN_PLACE)
                && analysis.domains.local_needs_drop(tcx, env, body, RETURN_PLACE)));
    let tls_returns_non_sync_ref = (analysis.has_tls_value_read
        || analysis.has_thread_id
        || analysis.has_thread_local_ref)
        && ty_contains_non_send_shared_ref(tcx, env, output_ty)
        && !body.args_iter().any(|local| {
            ty_contains_non_send_shared_ref(tcx, env, body.local_decls[local].ty)
        });
    let returns_poison = poison_reaches_return(body, &poison_union(&analysis));
    let local_returns_poison = poison_reaches_return(body, &analysis.poison);
    let return_obligation = if returns_poison {
        ReturnObligation::Poison
    } else if analysis.domains.ptr_origin[RETURN_PLACE] == PointerOrigin::Tls
        || analysis.domains.local_holds_obligation(RETURN_PLACE)
        || !analysis.domains.local_is_guard_free(tcx, env, body, RETURN_PLACE)
        || sync_returns_guard
        || thread_id_returns_guard
        || tls_returns_non_sync_ref
    {
        ReturnObligation::TiedToReturn
    } else if analysis.tied_args_mask != 0 {
        ReturnObligation::TiedToArgs(analysis.tied_args_mask)
    } else {
        ReturnObligation::None
    };
    if sync_returns_guard {
        analysis.body_cause = DeferralCauseKind::SpinOrBlockingSync;
    } else if tls_returns_non_sync_ref {
        analysis.body_cause = DeferralCauseKind::TlsRoot;
    }

    let sync_region = compute_sync_critical_section(
        body,
        &analysis.sync_acquire_blocks,
        &analysis.sync_release_blocks,
        &analysis.unsafe_deref_blocks,
        &paired_releases,
        output_ty.is_unit() || matches!(output_ty.kind(), ty::Bool),
    );
    let mut self_contained_sync_section = false;
    if sync_returns_guard || thread_id_returns_guard || tls_returns_non_sync_ref {
        let cause = if tls_returns_non_sync_ref && !sync_returns_guard {
            DeferralCauseKind::TlsRoot
        } else {
            DeferralCauseKind::SpinOrBlockingSync
        };
        for bb in body.basic_blocks.indices() {
            analysis.term_deferred[bb] = true;
            mark_local!(analysis, bb, cause, body.span);
        }
    } else {
        self_contained_sync_section = sync_region.self_contained_sync_section;
        for bb in sync_region.deferred_blocks.iter() {
            analysis.term_deferred[bb] = true;
            mark_local!(analysis, bb, DeferralCauseKind::SpinOrBlockingSync, body.span);
        }
    }
    if let Some(root) = preempt_root_kind(tcx, instance.def_id()) {
        let cause = match root {
            rustc_middle::middle::preempt::PreemptRootKind::Tls => DeferralCauseKind::TlsRoot,
            rustc_middle::middle::preempt::PreemptRootKind::ThreadId => {
                DeferralCauseKind::ThreadIdentity
            }
            rustc_middle::middle::preempt::PreemptRootKind::SyncWait => {
                DeferralCauseKind::SpinOrBlockingSync
            }
        };
        for bb in body.basic_blocks.indices() {
            analysis.term_deferred[bb] = true;
            mark_local!(analysis, bb, cause, body.span);
        }
    }

    let mut split_before_safe_call = DenseBitSet::new_empty(block_count);
    let mut safe_blocks = DenseBitSet::new_empty(block_count);
    for (bb, block) in body.basic_blocks.iter_enumerated() {
        if !block.is_cleanup && !analysis.deferred[bb] {
            safe_blocks.insert(bb);
        }
        if !block.is_cleanup
            && analysis.deferred[bb]
            && !analysis.term_deferred[bb]
            && !block.statements.is_empty()
            && matches!(
                block.terminator.kind,
                TerminatorKind::Call { .. } | TerminatorKind::Drop { .. }
            )
        {
            split_before_safe_call.insert(bb);
        }
    }

    let mut summary = PreemptSummary {
        body_effect: if analysis.deferred.iter().any(|deferred| *deferred) {
            BodyEffect::SelfContainedDeferred
        } else {
            BodyEffect::Preemptible
        },
        return_obligation,
        primary_cause: if return_obligation == ReturnObligation::Poison {
            DeferralCauseKind::IndefiniteEscalation
        } else if (analysis.domains.thread_id.contains(RETURN_PLACE) || thread_id_returns_guard)
            && return_obligation == ReturnObligation::TiedToReturn
        {
            DeferralCauseKind::ThreadIdentity
        } else if tls_returns_non_sync_ref && return_obligation == ReturnObligation::TiedToReturn {
            DeferralCauseKind::TlsRoot
        } else {
            analysis.causes.iter().flatten().next().copied().unwrap_or(analysis.body_cause)
        },
        is_runtime_internal: is_preempt_runtime_attr(tcx, body.source.def_id()),
        is_boundary: is_preempt_boundary_attr(tcx, body.source.def_id()),
        has_sync_acquire: has_unreleased_sync_acquire
            && !sync_returns_guard
            && !self_contained_sync_section
            && !analysis.domains.local_needs_drop(tcx, env, body, RETURN_PLACE)
            && body.args_iter().any(|local| {
                matches!(body.local_decls[local].ty.kind(), ty::Ref(..) | ty::RawPtr(..))
            }),
        has_sync_release: analysis.has_sync_release,
        arg_to_ret_mask: analysis.domains.arg_dep_masks[RETURN_PLACE],
        exposes_arg_addr: analysis.domains.exposed_arg_addr.contains(RETURN_PLACE),
        returns_arg_addr: analysis.domains.arg_raw_ptr.contains(RETURN_PLACE),
        escapes_arg_to_global: analysis.escapes_arg_to_global,
        returns_unknown_raw: analysis.domains.ptr_origin[RETURN_PLACE]
            == PointerOrigin::UnknownRaw
            && ty_can_carry_unknown_raw(tcx, env, output_ty),
        stores_arg_to_upvar: analysis.stores_arg_to_upvar,
        unknown_raw_args_mask: analysis.unknown_raw_args_mask,
        returns_tls_value: (analysis.has_tls_value_read
            || analysis.has_thread_id
            || analysis.has_thread_local_ref)
            && return_obligation == ReturnObligation::None
            && !super::solver::is_unit_or_unit_result(tcx, output_ty),
        is_section_protected_leaf: false,
    };
    if summary.return_obligation != ReturnObligation::None
        && summary.body_effect == BodyEffect::Preemptible
    {
        summary.body_effect = BodyEffect::SelfContainedDeferred;
    }
    let may_be_tls_leaf = analysis.has_thread_local_ref
        || preempt_root_kind(tcx, instance.def_id())
            == Some(rustc_middle::middle::preempt::PreemptRootKind::Tls);
    if may_be_tls_leaf
        && summary.body_effect == BodyEffect::SelfContainedDeferred
        && summary.return_obligation == ReturnObligation::None
        && analysis.poison.is_empty()
        && analysis.callee_poison.is_empty()
        && !local_returns_poison
        && analysis.causes.iter_enumerated().all(|(bb, cause)| {
            (!analysis.deferred[bb] || cause.is_some())
                && cause.is_none_or(|cause| {
                    matches!(cause, DeferralCauseKind::TlsRoot | DeferralCauseKind::UnsafeNonPriv)
                })
        })
    {
        summary.is_section_protected_leaf =
            is_section_protected_tls_leaf(tcx, instance, body, summary);
    }
    PreemptHazardAnalysisResult {
        summary,
        block_deferred_on_entry: analysis.deferred.clone(),
        block_deferred_on_exit: analysis.deferred,
        split_before_safe_call,
        block_primary_cause: analysis.causes,
        block_primary_span: analysis.spans,
        safe_blocks,
        poison_blocks: analysis.poison,
        needs_indefinite_poison: local_returns_poison,
    }
}

fn propagate_body_fixed_point<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    analysis: &mut AnalysisState,
) {
    for _ in 0..body.local_decls.len().saturating_add(1) {
        let mut changed = false;
        for (bb, block) in body.basic_blocks.iter_enumerated() {
            for (stmt_idx, statement) in block.statements.iter().enumerate() {
                if let StatementKind::Assign(assign) = &statement.kind {
                    let (dst, rvalue) = &**assign;
                    changed |= transfer_assignment(
                        tcx,
                        env,
                        body,
                        bb,
                        stmt_idx,
                        statement.source_info.span,
                        *dst,
                        rvalue,
                        analysis,
                    );
                } else if let StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(
                    copy,
                )) = &statement.kind
                {
                    changed |= transfer_copy_nonoverlapping(tcx, env, body, copy, analysis);
                }
            }
            changed |= transfer_terminator(tcx, env, body, bb, block, summaries, analysis);
        }
        if !changed {
            break;
        }
    }
}

fn analyze_sync_targets_and_guards<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    analysis: &mut AnalysisState,
) -> Vec<(BasicBlock, BasicBlock)> {
    let local_count = body.local_decls.len();
    let mut local_targets = IndexVec::from_elem_n(SyncTargetSet::default(), local_count);
    for (local, decl) in body.local_decls.iter_enumerated() {
        if let ClearCrossCrate::Set(info) = &decl.local_info
            && let LocalInfo::StaticRef { def_id, is_thread_local: false } = **info
        {
            local_targets[local]
                .insert(SyncTarget { base: SyncTargetBase::Static(def_id, 0), field: None });
        }
    }
    for (idx, local) in body.args_iter().enumerate() {
        if idx < 64 {
            local_targets[local]
                .insert(SyncTarget { base: SyncTargetBase::Arg(idx as u8), field: None });
        }
    }

    for _ in 0..local_count.saturating_add(1) {
        let mut changed = false;
        for block in body.basic_blocks.iter() {
            for statement in &block.statements {
                let StatementKind::Assign(assign) = &statement.kind else {
                    continue;
                };
                let (dst, rvalue) = &**assign;
                let propagated = match rvalue {
                    Rvalue::Ref(_, _, place)
                    | Rvalue::Reborrow(_, _, place)
                    | Rvalue::RawPtr(_, place)
                    | Rvalue::CopyForDeref(place) => place_sync_targets(&local_targets, *place, true),
                    Rvalue::Use(op, _) | Rvalue::Cast(_, op, _) => {
                        operand_sync_targets(tcx, &local_targets, op)
                    }
                    Rvalue::Aggregate(_, operands) => {
                        for operand in operands {
                            let operand_targets =
                                operand_sync_targets(tcx, &local_targets, operand);
                            changed |= local_targets[dst.local].extend(&operand_targets);
                        }
                        continue;
                    }
                    _ => SyncTargetSet::default(),
                };
                changed |= local_targets[dst.local].extend(&propagated);
            }
            if let TerminatorKind::Call { func, args, destination, .. } = &block.terminator.kind {
                let func_ty = func.ty(&body.local_decls, tcx);
                let def_id = match func_ty.kind() {
                    ty::FnDef(did, _) => Some(did),
                    _ => None,
                };
                let callee_summary = def_id.and_then(|did| {
                    args_instance(tcx, body, func)
                        .and_then(|callee| summaries.get(&callee).copied())
                        .or_else(|| (!did.is_local()).then(|| tcx.preempt_export_summary(did)))
                });
                if let Some(summary) = callee_summary
                    && summary.arg_to_ret_mask != 0
                {
                    for index in 0..args.len().min(64) {
                        if summary.arg_to_ret_mask & (1 << index) == 0 {
                            continue;
                        }
                        let propagated = operand_sync_targets(tcx, &local_targets, &args[index].node);
                        changed |= local_targets[destination.local].extend(&propagated);
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    let block_targets = |bb: BasicBlock| -> SyncTargetSet {
        let TerminatorKind::Call { func, args, .. } = &body.basic_blocks[bb].terminator.kind else {
            return SyncTargetSet::default();
        };
        let func_ty = func.ty(&body.local_decls, tcx);
        let def_id = match func_ty.kind() {
            ty::FnDef(did, _) => Some(did),
            _ => None,
        };
        let is_atomic = def_id
            .and_then(|did| call_atomic_ordering_flags(tcx, body, did, args))
            .is_some();
        if is_atomic {
            args.first()
                .map(|arg| operand_sync_targets(tcx, &local_targets, &arg.node))
                .unwrap_or_default()
        } else {
            let mut out = SyncTargetSet::default();
            for arg in args {
                let arg_ty = arg.node.ty(&body.local_decls, tcx);
                if !matches!(arg_ty.kind(), ty::Ref(..) | ty::RawPtr(..)) {
                    continue;
                }
                for target in operand_sync_targets(tcx, &local_targets, &arg.node).iter() {
                    out.insert(target);
                }
            }
            out
        }
    };

    let mut acq_entries = Vec::new();
    for acq_bb in analysis.sync_acquire_blocks.iter() {
        let targets = block_targets(acq_bb);
        if !targets.is_empty() {
            acq_entries.push((acq_bb, targets));
        }
    }
    let mut rel_blocks = analysis.call_sync_release_blocks.clone();
    rel_blocks.union(&analysis.drop_sync_release_blocks);
    let mut rel_targets = IndexVec::from_elem_n(SyncTargetSet::default(), body.basic_blocks.len());
    for rel_bb in analysis.call_sync_release_blocks.iter() {
        rel_targets[rel_bb] = block_targets(rel_bb);
    }
    for rel_bb in analysis.drop_sync_release_blocks.iter() {
        let TerminatorKind::Drop { place, .. } = &body.basic_blocks[rel_bb].terminator.kind else {
            continue;
        };
        let targets = place_sync_targets(&local_targets, *place, false);
        rel_targets[rel_bb].extend(&targets);
    }
    let mut paired = Vec::new();
    for &(acq_bb, acq_targets) in &acq_entries {
        for rel_bb in rel_blocks.iter() {
            if rel_bb != acq_bb && acq_targets.matches_any(&rel_targets[rel_bb]) {
                paired.push((acq_bb, rel_bb));
            }
        }
    }

    let mut blocking_releases_by_acq = Vec::with_capacity(acq_entries.len());
    for &(acq_bb, acq_targets) in &acq_entries {
        let mut blocking_releases = DenseBitSet::new_empty(body.basic_blocks.len());
        for &(paired_acq, rel_bb) in &paired {
            if paired_acq == acq_bb && !analysis.sync_acquire_blocks.contains(rel_bb) {
                blocking_releases.insert(rel_bb);
            }
        }
        blocking_releases_by_acq.push((acq_bb, acq_targets, blocking_releases));
    }

    let mut promoted_any = false;
    for (bb_ctor, block) in body.basic_blocks.iter_enumerated() {
        if block.is_cleanup {
            continue;
        }
        for statement in &block.statements {
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            let (dst, rvalue) = &**assign;
            if !dst.projection.is_empty() || !matches!(rvalue, Rvalue::Aggregate(..)) {
                continue;
            }
            promoted_any |= promote_sync_guard_local(
                tcx,
                env,
                body,
                summaries,
                bb_ctor,
                dst.local,
                &local_targets,
                &blocking_releases_by_acq,
                analysis,
            );
        }
        if let TerminatorKind::Call { destination, .. } = &block.terminator.kind
            && destination.projection.is_empty()
        {
            promoted_any |= promote_sync_guard_local(
                tcx,
                env,
                body,
                summaries,
                bb_ctor,
                destination.local,
                &local_targets,
                &blocking_releases_by_acq,
                analysis,
            );
        }
    }
    if promoted_any {
        propagate_body_fixed_point(tcx, env, body, summaries, analysis);
    }
    paired
}

fn promote_sync_guard_local<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    bb_ctor: BasicBlock,
    local: Local,
    local_targets: &IndexVec<Local, SyncTargetSet>,
    blocking_releases_by_acq: &[(BasicBlock, SyncTargetSet, DenseBitSet<BasicBlock>)],
    analysis: &mut AnalysisState,
) -> bool {
    let ty = body.local_decls[local].ty;
    if analysis.domains.guard_owned.contains(local)
        || !analysis.domains.local_needs_drop(tcx, env, body, local)
        || ty_is_excluded_refcount_wrapper(tcx, env, ty)
        || local_targets[local].is_empty()
    {
        return false;
    }

    let drop_glue = Instance::resolve_drop_glue(tcx, ty);
    if let Some(summary) = summaries.get(&drop_glue)
        && !summary.has_sync_release
    {
        return false;
    }
    let targets = local_targets[local];
    let mut extra_lock_roots = Vec::new();
    for target in targets.iter() {
        if let SyncTargetBase::Local(root_local) = target.base {
            extra_lock_roots.push(body.local_decls[root_local].ty);
        }
    }
    let looks_like_guard = ty_looks_like_sync_guard_with_extra_roots(
        tcx,
        env,
        body,
        &analysis.domains.global_static_locals,
        &extra_lock_roots,
        ty,
    );
    if !looks_like_guard {
        return false;
    }
    let reaches_matching_acquire = blocking_releases_by_acq.iter().any(
        |(acq_bb, acq_targets, blocking_releases)| {
            targets.matches_any(acq_targets)
                && acquire_reaches_without_release(body, *acq_bb, bb_ctor, blocking_releases)
        },
    );
    if !reaches_matching_acquire {
        return false;
    }

    analysis.domains.guard_owned.insert(local);
    if let Some(target) = analysis.domains.mut_ref_target[local] {
        analysis.domains.guard_owned.insert(target);
    }
    analysis.unsafe_deref_blocks.insert(bb_ctor);
    true
}

pub(crate) fn cfg_has_backedge(body: &Body<'_>) -> bool {
    let dominators = body.basic_blocks.dominators();
    body.basic_blocks.iter_enumerated().any(|(source, block)| {
        block.terminator.successors().any(|target| dominators.dominates(target, source))
    })
}

pub(crate) fn is_section_protected_tls_leaf<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
    summary: PreemptSummary,
) -> bool {
    if tcx.sess.opts.optimize == rustc_session::config::OptLevel::No
        || matches!(
            instance.def,
            ty::InstanceKind::Shim(ty::ShimKind::Reify(
                _,
                Some(ty::ReifyReason::PreemptIndirect { .. })
            ))
        )
        || summary.body_effect != BodyEffect::SelfContainedDeferred
        || summary.return_obligation != ReturnObligation::None
        || summary.is_runtime_internal
        || summary.is_boundary
        || summary.returns_unknown_raw
        || summary.unknown_raw_args_mask != 0
        || summary.stores_arg_to_upvar
        || summary.has_sync_acquire
        || summary.has_sync_release
    {
        return false;
    }

    let is_tls_root = preempt_root_kind(tcx, instance.def_id())
        == Some(rustc_middle::middle::preempt::PreemptRootKind::Tls);
    if !is_tls_root
        && !body.basic_blocks.iter().any(|block| {
            block.statements.iter().any(|statement| match &statement.kind {
                StatementKind::Assign(assign) => {
                    matches!(&assign.1, Rvalue::ThreadLocalRef(_))
                }
                _ => false,
            })
        })
    {
        return false;
    }

    body_is_pure_tls_leaf(tcx, instance, body, is_tls_root, 0, &mut FxHashSet::default())
}

fn body_is_pure_tls_leaf<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
    is_tls_root: bool,
    depth: usize,
    visited: &mut FxHashSet<Instance<'tcx>>,
) -> bool {
    if depth > 8 || !visited.insert(instance) {
        return false;
    }
    let result = body_is_pure_tls_leaf_inner(tcx, body, is_tls_root, depth, visited);
    visited.remove(&instance);
    result
}

fn body_is_pure_tls_leaf_inner<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    is_tls_root: bool,
    depth: usize,
    visited: &mut FxHashSet<Instance<'tcx>>,
) -> bool {
    if cfg_has_backedge(body) {
        return false;
    }

    let mut indirect_calls = 0;
    for block in body.basic_blocks.iter() {
        for statement in &block.statements {
            if depth > 0
                && matches!(
                    &statement.kind,
                    StatementKind::Assign(assign)
                        if matches!(&assign.1, Rvalue::ThreadLocalRef(_))
                )
            {
                return false;
            }
        }
        match &block.terminator.kind {
            TerminatorKind::InlineAsm { .. } => return false,
            TerminatorKind::Drop { place, .. }
                if place.ty(body, tcx).ty.needs_drop(tcx, TypingEnv::fully_monomorphized()) =>
            {
                return false;
            }
            TerminatorKind::Call { func, target, .. } => {
                if target.is_none() {
                    continue;
                }
                let func_ty = func.ty(&body.local_decls, tcx);
                if is_tls_root && depth == 0 && !matches!(func_ty.kind(), ty::FnDef(..)) {
                    indirect_calls += 1;
                    if indirect_calls > 1 {
                        return false;
                    }
                    continue;
                }
                let Some(callee) = args_instance(tcx, body, func) else {
                    return false;
                };
                if let Some(intrinsic) = tcx.intrinsic(callee.def_id()) {
                    if matches!(
                        intrinsic.name,
                        ty::Intrinsic::Rustc(name)
                            if super::solver::def_id_is_pure_intrinsic(tcx, callee.def_id())
                                || name.as_str().starts_with("atomic_load")
                                || name.as_str().starts_with("atomic_store")
                    ) {
                        continue;
                    }
                    return false;
                }
                if matches!(
                    callee.def,
                    ty::InstanceKind::LlvmIntrinsic(did)
                        if super::solver::is_pure_llvm_intrinsic(tcx, did, callee)
                )
                {
                    continue;
                }
                if let ty::InstanceKind::Shim(ty::ShimKind::DropGlue(_, drop_ty)) = callee.def {
                    if drop_ty
                        .is_some_and(|ty| ty.needs_drop(tcx, TypingEnv::fully_monomorphized()))
                    {
                        return false;
                    }
                    continue;
                }
                let target_callee = if let ty::InstanceKind::Shim(
                    ty::ShimKind::ClosureOnce { closure, .. },
                ) = callee.def
                {
                    let Some(ty::Closure(_, closure_args)) =
                        callee.args.types().next().map(Ty::kind)
                    else {
                        return false;
                    };
                    Instance::new_raw(closure, closure_args)
                } else if let ty::InstanceKind::Shim(ty::ShimKind::FnPtr(_, fn_ty)) = callee.def {
                    let ty::FnDef(fn_def_id, fn_args) = fn_ty.kind() else {
                        return false;
                    };
                    let Some(fn_args) = fn_args.no_bound_vars() else {
                        return false;
                    };
                    let Ok(Some(resolved)) = Instance::try_resolve(
                        tcx,
                        TypingEnv::fully_monomorphized(),
                        fn_def_id,
                        fn_args,
                    ) else {
                        return false;
                    };
                    resolved
                } else {
                    callee
                };
                let target_def_id = target_callee.def_id();
                if tcx.is_foreign_item(target_def_id)
                    || preempt_root_kind(tcx, target_def_id).is_some()
                    || is_preempt_runtime_attr(tcx, target_def_id)
                    || rustc_middle::middle::preempt::is_preempt_boundary_attr(tcx, target_def_id)
                    || has_preempt_uninstrumented_attr(tcx, target_def_id)
                    || matches!(tcx.codegen_fn_attrs(target_def_id).inline, InlineAttr::Never)
                    || !tcx.is_mir_available(target_def_id)
                    || (!target_def_id.is_local() && !tcx.cross_crate_inlinable(target_def_id))
                {
                    return false;
                }
                let ok = if target_callee.args.is_empty() {
                    body_is_pure_tls_leaf(
                        tcx,
                        target_callee,
                        tcx.instance_mir(target_callee.def),
                        false,
                        depth + 1,
                        visited,
                    )
                } else {
                    let callee_body = super::solver::fully_monomorphized_body(tcx, target_callee);
                    body_is_pure_tls_leaf(
                        tcx,
                        target_callee,
                        &callee_body,
                        false,
                        depth + 1,
                        visited,
                    )
                };
                if !ok {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

fn transfer_assignment<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    bb: BasicBlock,
    stmt_idx: usize,
    span: Span,
    dst: Place<'tcx>,
    rvalue: &Rvalue<'tcx>,
    analysis: &mut AnalysisState,
) -> bool {
    let state = &mut analysis.domains;
    match rvalue {
        Rvalue::Ref(_, _, place) | Rvalue::Reborrow(_, _, place) | Rvalue::RawPtr(_, place) => {
            if place.projection.is_empty() {
                state.mut_ref_target[dst.local] = Some(place.local);
            } else if place.projection.len() == 1
                && matches!(place.projection[0], ProjectionElem::Deref)
            {
                state.mut_ref_target[dst.local] = state.mut_ref_target[place.local];
            }
        }
        Rvalue::Use(op, _) | Rvalue::Cast(_, op, _) => {
            if let Some(place) = op.place() && dst.local != place.local {
                if place.projection.is_empty() && state.mut_ref_target[dst.local].is_none() {
                    state.mut_ref_target[dst.local] =
                        state.mut_ref_target[place.local].or_else(|| {
                            matches!(
                                body.local_decls[place.local].ty.kind(),
                                ty::RawPtr(_, ty::Mutability::Mut)
                                    | ty::Ref(_, _, ty::Mutability::Mut)
                            )
                            .then_some(place.local)
                        });
                }
                if !state.closure_upvars[place.local].is_empty() {
                    let propagated = state.closure_upvars[place.local].clone();
                    let dst_upvars = &mut state.closure_upvars[dst.local];
                    for upvar in propagated {
                        if !dst_upvars.contains(&upvar) {
                            dst_upvars.push(upvar);
                        }
                    }
                }
            }
        }
        Rvalue::Aggregate(kind, operands) => {
            if matches!(**kind, AggregateKind::Closure(..) | AggregateKind::Coroutine(..)) {
                let mut captures = Vec::new();
                for operand in operands {
                    if let Some(place) = operand.place() {
                        if !captures.contains(&place.local) {
                            captures.push(place.local);
                        }
                        if let Some(target) = state.mut_ref_target[place.local]
                            && !captures.contains(&target)
                        {
                            captures.push(target);
                        }
                        for &upvar in &state.closure_upvars[place.local] {
                            if !captures.contains(&upvar) {
                                captures.push(upvar);
                            }
                        }
                    }
                }
                if !captures.is_empty() {
                    state.closure_upvars[dst.local] = captures;
                }
            } else if let AggregateKind::Adt(def_id, ..) = **kind
                && tcx.is_lang_item(def_id, rustc_attr_ir::LangItem::ManuallyDrop)
            {
                for operand in operands {
                    let suppresses_guard_drop = operand_needs_drop(tcx, env, body, operand, state)
                        && (!operand_is_preempt_guard_free(tcx, env, body, operand, state)
                            || state.operand_has_guard(tcx, env, body, operand));
                    if suppresses_guard_drop
                        || state.operand_origin(tcx, env, operand) == PointerOrigin::Tls
                    {
                        analysis.poison.insert(bb);
                        mark_local!(analysis, bb, DeferralCauseKind::IndefiniteEscalation, span);
                    }
                }
            }
        }
        _ => {}
    }

    let mut changed = false;
    if matches!(rvalue, Rvalue::ThreadLocalRef(_)) {
        analysis.has_thread_local_ref = true;
    }
    changed |= propagate_rvalue_sets(tcx, env, rvalue, dst.local, state);
    let dst_ty = dst.ty(body, tcx).ty;
    if matches!(dst_ty.kind(), ty::Ref(..) | ty::RawPtr(..)) {
        let source_is_ref = match rvalue {
            Rvalue::Ref(_, _, place)
            | Rvalue::Reborrow(_, _, place)
            | Rvalue::CopyForDeref(place)
            | Rvalue::RawPtr(_, place) => state.arg_ref_locals.contains(place.local),
            Rvalue::Use(operand, _) | Rvalue::Cast(_, operand, _) => {
                operand.place().is_some_and(|place| state.arg_ref_locals.contains(place.local))
            }
            _ => false,
        };
        if source_is_ref && state.arg_ref_locals.insert(dst.local) {
            changed = true;
        }
    }
    if !matches!(dst_ty.kind(), ty::Ref(..)) {
        let carries_raw_arg = match rvalue {
            Rvalue::RawPtr(_, place) => {
                state.arg_ref_locals.contains(place.local)
                    || state.arg_raw_ptr.contains(place.local)
            }
            Rvalue::Cast(
                CastKind::PtrToPtr | CastKind::PointerCoercion(..) | CastKind::Transmute,
                op,
                _,
            ) => {
                (matches!(dst_ty.kind(), ty::RawPtr(..))
                    && op.place().is_some_and(|place| state.arg_ref_locals.contains(place.local)))
                    || op.place().is_some_and(|place| state.arg_raw_ptr.contains(place.local))
            }
            Rvalue::Use(op, _) => op.place().is_some_and(|place| {
                !place.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref))
                    && state.arg_raw_ptr.contains(place.local)
            }),
            Rvalue::Aggregate(_, operands) => operands.iter().any(|op| {
                op.place().is_some_and(|place| {
                    !place.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref))
                        && state.arg_raw_ptr.contains(place.local)
                })
            }),
            _ => false,
        };
        if carries_raw_arg && state.arg_raw_ptr.insert(dst.local) {
            changed = true;
        }
    }

    let safe_addr_integer = matches!(
        rvalue,
        Rvalue::Cast(CastKind::Transmute, operand, _)
            if matches!(operand.ty(body, tcx).kind(), ty::RawPtr(..) | ty::Ref(..))
                && matches!(dst_ty.kind(), ty::Uint(_) | ty::Int(_))
                && is_non_escaping_null_or_align_check(body, bb, stmt_idx, dst)
    );
    let exposes_ptr = !safe_addr_integer
        && matches!(
            rvalue,
            Rvalue::Cast(CastKind::PointerExposeProvenance | CastKind::Transmute, _, _)
        );
    let ptr_to_int = matches!(rvalue, Rvalue::Cast(CastKind::PointerExposeProvenance, _, _))
        || matches!(
            rvalue,
            Rvalue::Cast(CastKind::Transmute, operand, _)
                if matches!(operand.ty(body, tcx).kind(), ty::RawPtr(..) | ty::Ref(..))
                    && matches!(dst_ty.kind(), ty::Uint(_) | ty::Int(_))
                    && !safe_addr_integer
        );
    let raw_origin = state.rvalue_origin(tcx, env, body, rvalue);
    if ptr_to_int {
        if raw_origin == PointerOrigin::Tls {
            analysis.poison.insert(bb);
            mark_local!(analysis, bb, DeferralCauseKind::IndefiniteEscalation, span);
        }
        if rvalue_uses_any(rvalue, &state.arg_derived) && state.exposed_arg_addr.insert(dst.local) {
            changed = true;
        }
    }
    let next_origin = if raw_origin == PointerOrigin::SafePrivate {
        PointerOrigin::SafePrivate
    } else {
        let is_ref_ptr_or_fn =
            matches!(dst_ty.kind(), ty::Ref(..) | ty::RawPtr(..)) || ty_contains_fn_ptr(dst_ty);
        if !exposes_ptr
            && !is_ref_ptr_or_fn
            && place_is_preempt_value(tcx, env, body, dst, state)
            && place_is_preempt_guard_free(tcx, env, body, dst, state)
        {
            PointerOrigin::SafePrivate
        } else if raw_origin == PointerOrigin::UnknownRaw
            && !exposes_ptr
            && place_is_preempt_guard_free(tcx, env, body, dst, state)
            && !ty_can_carry_unknown_raw(tcx, env, dst_ty)
        {
            PointerOrigin::SafePrivate
        } else {
            raw_origin
        }
    };
    let constructs_guard = matches!(
        rvalue,
        Rvalue::Aggregate(kind, _)
            if matches!(&**kind, AggregateKind::Adt(did, ..) if !tcx.adt_def(*did).is_enum())
    ) && !place_is_preempt_guard_free(tcx, env, body, dst, state);
    let next_guard = constructs_guard || state.rvalue_transfers_guard(tcx, env, body, rvalue);
    if next_guard {
        changed |= state.guard_owned.insert(dst.local);
        if let Some(target) = state.mut_ref_target[dst.local] {
            changed |= state.guard_owned.insert(target);
        }
    }
    if dst.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref)) {
        let root_ty = body.local_decls[dst.local].ty;
        let is_arg_pointer = dst.local.index() >= 1
            && dst.local.index() <= body.arg_count
            && matches!(
                root_ty.kind(),
                ty::Ref(_, _, ty::Mutability::Mut)
                    | ty::RawPtr(..)
                    | ty::Closure(..)
                    | ty::Coroutine(..)
            );
        let mut derived_arg_pointer_mask = 0u64;
        let dep_mask = state.arg_dep_masks[dst.local];
        if dep_mask != 0 {
            for arg_index in 0..body.arg_count.min(64) {
                if dep_mask & (1u64 << arg_index) != 0 {
                    let arg_ty = body.local_decls[Local::from_usize(arg_index + 1)].ty;
                    if matches!(
                        arg_ty.kind(),
                        ty::Ref(_, _, ty::Mutability::Mut)
                            | ty::RawPtr(..)
                            | ty::Closure(..)
                            | ty::Coroutine(..)
                    ) {
                        derived_arg_pointer_mask |= 1u64 << arg_index;
                    }
                }
            }
        }
        if next_origin == PointerOrigin::Tls || next_guard {
            if state.global_static_locals.contains(dst.local) {
                analysis.poison.insert(bb);
                mark_local!(analysis, bb, DeferralCauseKind::IndefiniteEscalation, span);
            } else if is_arg_pointer {
                let arg_index = dst.local.index() - 1;
                if arg_index < 64 {
                    analysis.tied_args_mask |= 1u64 << arg_index;
                }
                mark_local!(analysis, bb, DeferralCauseKind::EscapingTlsHandle, span);
            } else if derived_arg_pointer_mask != 0 {
                analysis.tied_args_mask |= derived_arg_pointer_mask;
                mark_local!(analysis, bb, DeferralCauseKind::EscapingTlsHandle, span);
            } else if let Some(target) = state.mut_ref_target[dst.local] {
                changed |= set_origin(state, target, next_origin);
                if next_guard {
                    changed |= state.guard_owned.insert(target);
                }
            }
        } else if next_origin == PointerOrigin::UnknownRaw {
            if is_arg_pointer {
                let arg_index = dst.local.index() - 1;
                if arg_index < 64 {
                    analysis.unknown_raw_args_mask |= 1u64 << arg_index;
                }
            } else if derived_arg_pointer_mask != 0 {
                analysis.unknown_raw_args_mask |= derived_arg_pointer_mask;
            } else if let Some(target) = state.mut_ref_target[dst.local] {
                changed |= set_origin(state, target, PointerOrigin::UnknownRaw);
            }
        } else if matches!(
            tcx.def_kind(body.source.def_id()),
            rustc_hir::def::DefKind::Closure | rustc_hir::def::DefKind::SyntheticCoroutineBody
        )
            && (matches!(root_ty.kind(), ty::Closure(..) | ty::Coroutine(..))
                || ((state.arg_dep_masks[dst.local] & 1) != 0
                    && body.arg_count >= 1
                    && matches!(
                        body.local_decls[Local::from_usize(1)].ty.kind(),
                        ty::Closure(..) | ty::Coroutine(..)
                    )))
            && !place_is_preempt_value(tcx, env, body, dst, state)
            && rvalue_uses_any(rvalue, &state.arg_derived)
        {
            analysis.stores_arg_to_upvar = true;
        }
    }
    changed |= set_origin(state, dst.local, next_origin);
    if let Some(target) = state.mut_ref_target[dst.local] {
        let origin = state.ptr_origin[dst.local];
        changed |= set_origin(state, target, origin);
        if state.guard_owned.contains(dst.local) && state.guard_owned.insert(target) {
            changed = true;
        }
    }
    let dst_has_deref = dst.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref));
    let dst_has_raw_deref = state.place_has_raw_deref(tcx, body, dst);
    if state.rvalue_has_raw_deref(tcx, body, rvalue) || dst_has_raw_deref {
        analysis.unsafe_deref_blocks.insert(bb);
    }
    if state.rvalue_has_tainted_deref(body, rvalue)
        || (dst_has_deref
            && (state.ptr_origin[dst.local] >= PointerOrigin::UnknownRaw
                || state.guard_owned.contains(dst.local)))
    {
        mark_deferred(
            bb,
            DeferralCauseKind::UnsafeNonPriv,
            span,
            &mut analysis.deferred,
            &mut analysis.causes,
            &mut analysis.spans,
        );
    }
    changed
}

fn propagate_rvalue_sets<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    rvalue: &Rvalue<'tcx>,
    destination: Local,
    state: &mut AbstractState,
) -> bool {
    let mut changed = false;
    if rvalue_uses_any(rvalue, &state.arg_derived) && state.arg_derived.insert(destination) {
        changed = true;
    }
    if rvalue_uses_any(rvalue, &state.thread_id) && state.thread_id.insert(destination) {
        changed = true;
    }
    if rvalue_uses_any(rvalue, &state.exposed_arg_addr)
        && state.exposed_arg_addr.insert(destination)
    {
        changed = true;
    }
    let dependency_mask = rvalue_arg_dep_mask(rvalue, &state.arg_dep_masks);
    if state.arg_dep_masks[destination] | dependency_mask != state.arg_dep_masks[destination] {
        state.arg_dep_masks[destination] |= dependency_mask;
        changed = true;
    }
    if let Some(target) = state.mut_ref_target[destination]
        && state.arg_dep_masks[target] | dependency_mask != state.arg_dep_masks[target]
    {
        state.arg_dep_masks[target] |= dependency_mask;
        changed = true;
    }
    if rvalue_is_global_static(tcx, rvalue, &state.global_static_locals)
        && state.global_static_locals.insert(destination)
    {
        changed = true;
    }
    if rvalue_is_mutable_global_static(tcx, env, rvalue, &state.global_mut_static_locals)
        && state.global_mut_static_locals.insert(destination)
    {
        changed = true;
    }
    changed
}

fn set_origin(state: &mut AbstractState, local: Local, origin: PointerOrigin) -> bool {
    if origin > state.ptr_origin[local] {
        state.ptr_origin[local] = origin;
        true
    } else {
        false
    }
}

fn transfer_copy_nonoverlapping<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    copy: &CopyNonOverlapping<'tcx>,
    analysis: &mut AnalysisState,
) -> bool {
    let source_origin = analysis.domains.operand_origin_deref(&copy.src);
    let source_guard = analysis.domains.operand_has_guard(tcx, env, body, &copy.src)
        || copy.src.place().is_some_and(|place| {
            analysis.domains.mut_ref_target[place.local]
                .is_some_and(|target| analysis.domains.guard_owned.contains(target))
        });
    if source_origin < PointerOrigin::Tls && !source_guard {
        return false;
    }
    let Some(destination) = copy.dst.place() else { return false };
    let mut changed = set_origin(&mut analysis.domains, destination.local, source_origin);
    if let Some(target) = analysis.domains.mut_ref_target[destination.local] {
        changed |= set_origin(&mut analysis.domains, target, source_origin);
    }
    if source_guard {
        changed |= analysis.domains.taint_target_with_guard(destination.local);
    }
    changed
}

fn transfer_terminator<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    bb: BasicBlock,
    block: &BasicBlockData<'tcx>,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    analysis: &mut AnalysisState,
) -> bool {
    let span = block.terminator.source_info.span;
    match &block.terminator.kind {
        TerminatorKind::InlineAsm { .. } => {
            analysis.term_deferred[bb] = true;
            mark_local!(analysis, bb, DeferralCauseKind::InlineAssembly, span);
            false
        }
        TerminatorKind::TailCall { .. } => {
            analysis.term_deferred[bb] = true;
            mark_local!(analysis, bb, DeferralCauseKind::OpaqueIndirectCall, span);
            false
        }
        TerminatorKind::Drop { place, .. } => {
            let dropped_ty = place.ty(body, tcx).ty;
            let drop_glue = Instance::resolve_drop_glue(tcx, dropped_ty);
            let drop_has_sync_release =
                summaries.get(&drop_glue).is_some_and(|summary| summary.has_sync_release);
            if !place_is_preempt_guard_free(tcx, env, body, *place, &analysis.domains)
                || drop_has_sync_release
            {
                analysis.has_sync_release = true;
                analysis.sync_release_blocks.insert(bb);
                if !ty_is_excluded_refcount_wrapper(tcx, env, dropped_ty) {
                    analysis.drop_sync_release_blocks.insert(bb);
                }
            }
            if analysis.domains.ptr_origin[place.local] == PointerOrigin::Tls {
                analysis.term_deferred[bb] = true;
                mark_local!(analysis, bb, DeferralCauseKind::UnsafeNonPriv, span);
            }
            false
        }
        TerminatorKind::Call { func, args, destination, target, .. } => transfer_call(
            tcx,
            env,
            body,
            bb,
            span,
            func,
            args,
            *destination,
            target.is_none(),
            summaries,
            analysis,
        ),
        _ => false,
    }
}

fn transfer_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    bb: BasicBlock,
    span: Span,
    func: &Operand<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
    destination: Place<'tcx>,
    diverges: bool,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    analysis: &mut AnalysisState,
) -> bool {
    let call_metadata = analysis.call_metadata[bb];
    let state = &mut analysis.domains;
    let tainted_call_arg = args.iter().any(|arg| {
        state.operand_origin(tcx, env, &arg.node) >= PointerOrigin::UnknownRaw
    });
    let destination_ty = destination.ty(body, tcx).ty;
    let func_ty = func.ty(&body.local_decls, tcx);
    let def_id = match func_ty.kind() {
        ty::FnDef(def_id, _) => Some(def_id),
        _ => None,
    };
    let provenance_preserving = super::domains::def_id_is_provenance_preserving(
        tcx,
        body,
        func,
        args,
        destination_ty,
        state,
    );
    let resolved_callee = args_instance(tcx, body, func);
    let is_intrinsic = def_id.is_some_and(|did| tcx.intrinsic(did).is_some())
        || resolved_callee.is_some_and(|instance| {
            matches!(instance.def, ty::InstanceKind::Intrinsic(..) | ty::InstanceKind::LlvmIntrinsic(..))
        });
    let foreign_call = !is_intrinsic
        && (def_id.is_some_and(|did| tcx.is_foreign_item(did))
            || !func_ty.fn_sig_abi(tcx).is_rustic_abi());
    let mut changed = false;
    let destination_is_guard_free =
        place_is_preempt_guard_free(tcx, env, body, destination, state);
    let destination_is_preempt_value =
        place_is_preempt_value(tcx, env, body, destination, state);
    let pointer_from_global_nonfreeze = matches!(destination_ty.kind(), ty::RawPtr(..))
        && args.iter().any(|arg| {
            operand_is_global_static(tcx, &arg.node, &state.global_static_locals)
                && (state.operand_origin(tcx, env, &arg.node) >= PointerOrigin::UnknownRaw
                    || !arg.node.ty(&body.local_decls, tcx).peel_refs().is_freeze(tcx, env))
        });
    let is_rust_allocator = def_id.is_some_and(|did| {
        tcx.codegen_fn_attrs(did).flags.intersects(
            CodegenFnAttrFlags::ALLOCATOR
                | CodegenFnAttrFlags::ALLOCATOR_ZEROED
                | CodegenFnAttrFlags::REALLOCATOR,
        )
    });
    let destination_origin = if !destination_is_guard_free {
        changed |= state.guard_owned.insert(destination.local);
        PointerOrigin::SafePrivate
    } else if pointer_from_global_nonfreeze
        || (foreign_call
            && !is_rust_allocator
            && ((!destination_is_preempt_value
                && ty_can_carry_unknown_raw(tcx, env, destination_ty))
                || ty_contains_fn_ptr(destination_ty)))
    {
        PointerOrigin::UnknownRaw
    } else {
        PointerOrigin::SafePrivate
    };
    changed |= set_origin(state, destination.local, destination_origin);

    if diverges
        && args.iter().any(|arg| {
            !matches!(arg.node.ty(&body.local_decls, tcx).kind(), ty::Ref(..))
                && state.operand_holds_obligation(tcx, env, body, &arg.node)
        })
    {
        analysis.poison.insert(bb);
        analysis.term_deferred[bb] = true;
        mark_deferred(
            bb,
            DeferralCauseKind::IndefiniteEscalation,
            span,
            &mut analysis.deferred,
            &mut analysis.causes,
            &mut analysis.spans,
        );
    }

    let callee_summary = def_id.and_then(|did| {
        resolved_callee
            .and_then(|callee| summaries.get(&callee).copied())
            .or_else(|| (!did.is_local()).then(|| tcx.preempt_export_summary(did)))
    });
    let mut effect = callee_summary.map(|summary| {
        let callee_self_emits_poison =
            def_id.is_some_and(|did| summary.self_emits_poison(tcx, did));
        compose_direct_call(summary, callee_self_emits_poison)
    });
    let atomic_flags = def_id.and_then(|did| call_atomic_ordering_flags(tcx, body, did, args));

    if let Some(did) = def_id {
        analysis.has_thread_id |= preempt_root_kind(tcx, did)
            == Some(rustc_middle::middle::preempt::PreemptRootKind::ThreadId);
        if preempt_root_kind(tcx, did) == Some(rustc_middle::middle::preempt::PreemptRootKind::Tls)
        {
            if !super::solver::is_unit_or_unit_result(tcx, destination_ty) {
                analysis.has_tls_value_read = true;
            }
            for arg in args.iter().skip(1) {
                let arg_ty = arg.node.ty(&body.local_decls, tcx);
                if !operand_is_preempt_value(tcx, env, body, &arg.node, state)
                    && super::domains::ty_contains_ptr_or_ref(tcx, env, arg_ty)
                    && let Some(local) = arg.node.place().map(|place| place.local)
                {
                    changed |= set_origin(state, local, PointerOrigin::Tls);
                }
            }
        }
        if foreign_call {
            analysis.term_deferred[bb] = true;
            mark_deferred(
                bb,
                DeferralCauseKind::ForeignFunctionCall,
                span,
                &mut analysis.deferred,
                &mut analysis.causes,
                &mut analysis.spans,
            );
        }
        if call_metadata.is_ptr_addr {
            if args.iter().any(|arg| {
                state.operand_origin(tcx, env, &arg.node) == PointerOrigin::Tls
            }) {
                analysis.poison.insert(bb);
                analysis.term_deferred[bb] = true;
                mark_deferred(
                    bb,
                    DeferralCauseKind::IndefiniteEscalation,
                    span,
                    &mut analysis.deferred,
                    &mut analysis.causes,
                    &mut analysis.spans,
                );
            }
            if args.iter().any(|arg| {
                arg.node.place().is_some_and(|place| state.arg_derived.contains(place.local))
            }) && state.exposed_arg_addr.insert(destination.local)
            {
                changed = true;
            }
        }
        let is_drop_suppressing_adt = |ty: Ty<'tcx>| match ty.kind() {
            ty::Adt(adt, _) => {
                adt.is_union()
                    || tcx.is_lang_item(adt.did(), rustc_attr_ir::LangItem::ManuallyDrop)
            }
            _ => false,
        };
        let returns_drop_suppressing = is_drop_suppressing_adt(destination_ty);
        let writes_drop_suppressing = returns_drop_suppressing
            || args.first().is_some_and(|arg0| {
                match arg0.node.ty(&body.local_decls, tcx).kind() {
                    ty::Ref(_, inner, ty::Mutability::Mut)
                    | ty::RawPtr(inner, ty::Mutability::Mut) => is_drop_suppressing_adt(inner),
                    _ => false,
                }
            });
        let wrapper_value_args = if returns_drop_suppressing {
            args
        } else {
            args.get(1..).unwrap_or(&[])
        };
        let drop_suppressed_arg_poisons = |arg: &Spanned<Operand<'tcx>>, include_dyn: bool| {
            let arg_ty = arg.node.ty(&body.local_decls, tcx);
            let suppresses_guard_drop = operand_needs_drop(tcx, env, body, &arg.node, state)
                && (!operand_is_preempt_guard_free(tcx, env, body, &arg.node, state)
                    || (include_dyn && ty_owns_dyn(tcx, env, arg_ty))
                    || state.operand_has_guard(tcx, env, body, &arg.node));
            suppresses_guard_drop
                || state.operand_origin(tcx, env, &arg.node) == PointerOrigin::Tls
        };
        if (call_metadata.is_mem_forget
            && args.iter().any(|arg| drop_suppressed_arg_poisons(arg, true)))
            || (writes_drop_suppressing
                && wrapper_value_args.iter().any(|arg| drop_suppressed_arg_poisons(arg, false)))
        {
            analysis.poison.insert(bb);
            analysis.term_deferred[bb] = true;
            mark_deferred(
                bb,
                DeferralCauseKind::IndefiniteEscalation,
                span,
                &mut analysis.deferred,
                &mut analysis.causes,
                &mut analysis.spans,
            );
        }
        let arg0_is_mut_or_sync = args.first().is_some_and(|arg| {
            matches!(
                arg.node.ty(&body.local_decls, tcx).kind(),
                ty::Ref(_, _, ty::Mutability::Mut) | ty::RawPtr(..)
            )
        }) || callee_summary
            .is_some_and(|summary| summary.has_sync_release || summary.has_sync_acquire);
        if args.len() >= 2
            && arg0_is_mut_or_sync
            && super::domains::operand_is_global_static(
                tcx,
                &args[0].node,
                &state.global_static_locals,
            )
        {
            if args.iter().skip(1).any(|arg| {
                state.operand_origin(tcx, env, &arg.node) == PointerOrigin::Tls
                    && (!operand_is_preempt_value(tcx, env, body, &arg.node, state)
                        || !operand_is_preempt_guard_free(tcx, env, body, &arg.node, state))
            }) {
                analysis.poison.insert(bb);
                analysis.term_deferred[bb] = true;
                mark_deferred(
                    bb,
                    DeferralCauseKind::IndefiniteEscalation,
                    span,
                    &mut analysis.deferred,
                    &mut analysis.causes,
                    &mut analysis.spans,
                );
            }
            if args.iter().skip(1).any(|arg| {
                !operand_is_preempt_value(tcx, env, body, &arg.node, state)
                    && arg.node.place().is_some_and(|place| state.arg_derived.contains(place.local))
            }) {
                analysis.escapes_arg_to_global = true;
            }
        }
    }

    let pure_register_intrinsic = def_id
        .or_else(|| resolved_callee.map(|callee| callee.def_id()))
        .zip(resolved_callee)
        .is_some_and(|(did, instance)| {
            super::solver::is_pure_register_intrinsic(tcx, did, instance)
        });
    if !pure_register_intrinsic && tainted_call_arg {
        analysis.term_deferred[bb] = true;
        mark_deferred(
            bb,
            DeferralCauseKind::UnsafeNonPriv,
            span,
            &mut analysis.deferred,
            &mut analysis.causes,
            &mut analysis.spans,
        );
    }

    if destination.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref)) {
        let root_ty = body.local_decls[destination.local].ty;
        let is_arg_pointer = destination.local.index() >= 1
            && destination.local.index() <= body.arg_count
            && matches!(
                root_ty.kind(),
                ty::Ref(_, _, ty::Mutability::Mut)
                    | ty::RawPtr(..)
                    | ty::Closure(..)
                    | ty::Coroutine(..)
            );
        let call_returns_tls = callee_summary.is_some_and(|summary| {
            summary.return_obligation == ReturnObligation::TiedToReturn
                && matches!(
                    summary.primary_cause,
                    DeferralCauseKind::TlsRoot | DeferralCauseKind::EscapingTlsHandle
                )
        });
        let call_uses_arg = args.iter().any(|arg| {
            arg.node.place().is_some_and(|place| state.arg_derived.contains(place.local))
        });
        let closure_store = matches!(
            tcx.def_kind(body.source.def_id()),
            rustc_hir::def::DefKind::Closure | rustc_hir::def::DefKind::SyntheticCoroutineBody
        )
            && destination.local.index() >= 1
            && destination.local.index() <= body.arg_count
            && matches!(root_ty.kind(), ty::Closure(..) | ty::Coroutine(..));
        if is_arg_pointer && call_returns_tls {
            let arg_index = destination.local.index() - 1;
            if arg_index < 64 {
                analysis.tied_args_mask |= 1u64 << arg_index;
            }
            analysis.term_deferred[bb] = true;
            mark_deferred(
                bb,
                DeferralCauseKind::EscapingTlsHandle,
                span,
                &mut analysis.deferred,
                &mut analysis.causes,
                &mut analysis.spans,
            );
        }
        if closure_store && !destination_is_preempt_value && call_uses_arg {
            analysis.stores_arg_to_upvar = true;
            if call_returns_tls {
                let arg_index = destination.local.index() - 1;
                if arg_index < 64 {
                    analysis.tied_args_mask |= 1u64 << arg_index;
                }
            }
        }
        if call_returns_tls {
            if let Some(target) = state.mut_ref_target[destination.local] {
                changed |= set_origin(state, target, PointerOrigin::Tls);
            }
        }
    }

    if provenance_preserving {
        changed |= propagate_call_argument_metadata(args, destination, destination_ty, state);
        for arg in args {
            if let Some(place) = arg.node.place() {
                changed |= set_origin(state, destination.local, state.ptr_origin[place.local]);
            }
        }
    }

    if let (Some(summary), Some(call_effect)) = (callee_summary, effect.as_mut()) {
        if let Some(flags) = atomic_flags {
            if flags.acquire && summary.return_obligation == ReturnObligation::None {
                analysis.has_sync_acquire = true;
                analysis.sync_acquire_blocks.insert(bb);
            }
            if flags.release {
                analysis.has_sync_release = true;
                analysis.sync_release_blocks.insert(bb);
                analysis.call_sync_release_blocks.insert(bb);
            }
        } else {
            if summary.has_sync_acquire && summary.return_obligation == ReturnObligation::None {
                analysis.has_sync_acquire = true;
                analysis.sync_acquire_blocks.insert(bb);
            }
            if summary.has_sync_release {
                analysis.has_sync_release = true;
                analysis.sync_release_blocks.insert(bb);
                analysis.call_sync_release_blocks.insert(bb);
            }
        }
        if summary.returns_tls_value {
            analysis.has_tls_value_read = true;
        }
        if summary.exposes_arg_addr
            && args.iter().any(|arg| {
                arg.node.place().is_some_and(|place| state.arg_derived.contains(place.local))
            })
            && state.exposed_arg_addr.insert(destination.local)
        {
            changed = true;
        }
        if summary.returns_arg_addr
            && !matches!(destination_ty.kind(), ty::Ref(..))
            && args.iter().any(|arg| {
                arg.node.place().is_some_and(|place| {
                    state.arg_ref_locals.contains(place.local)
                        || state.arg_raw_ptr.contains(place.local)
                })
            })
            && state.arg_raw_ptr.insert(destination.local)
        {
            changed = true;
        }
        if summary.escapes_arg_to_global
            && args.iter().any(|arg| {
                arg.node.place().is_some_and(|place| state.arg_derived.contains(place.local))
            })
        {
            analysis.escapes_arg_to_global = true;
        }
        if summary.stores_arg_to_upvar
            && matches!(
                tcx.def_kind(body.source.def_id()),
                rustc_hir::def::DefKind::Closure | rustc_hir::def::DefKind::SyntheticCoroutineBody
            )
            && args.iter().any(|arg| {
                arg.node
                    .place()
                    .is_some_and(|place| (state.arg_dep_masks[place.local] & 1) != 0)
            })
            && args.iter().any(|arg| {
                arg.node
                    .place()
                    .is_some_and(|place| (state.arg_dep_masks[place.local] & !1u64) != 0)
            })
        {
            analysis.stores_arg_to_upvar = true;
        }
        if summary.arg_to_ret_mask != 0 {
            changed |= propagate_arg_to_return(
                tcx,
                env,
                body,
                summary.arg_to_ret_mask,
                args,
                destination,
                destination_ty,
                state,
            );
        }
        if call_effect.record_callee_poison {
            analysis.callee_poison.insert(bb);
        }
        if call_effect.emit_local_poison {
            analysis.poison.insert(bb);
        }
        if call_effect.defer_terminator {
            analysis.term_deferred[bb] = true;
            mark_local!(
                analysis,
                bb,
                call_effect.defer_cause.unwrap_or(DeferralCauseKind::Unknown),
                span,
            );
        }
        if call_effect.dest_gets_tls_origin {
            let local = destination
                .projection
                .iter()
                .any(|elem| matches!(elem, ProjectionElem::Deref))
                .then(|| state.mut_ref_target[destination.local])
                .flatten()
                .unwrap_or(destination.local);
            changed |= set_origin(state, local, PointerOrigin::Tls);
        }
        if call_effect.dest_gets_unknown_raw_origin
            && ((!destination_is_preempt_value && ty_can_carry_unknown_raw(tcx, env, destination_ty))
                || matches!(destination_ty.kind(), ty::Ref(..) | ty::RawPtr(..))
                || ty_contains_fn_ptr(destination_ty))
        {
            let local = destination
                .projection
                .iter()
                .any(|elem| matches!(elem, ProjectionElem::Deref))
                .then(|| state.mut_ref_target[destination.local])
                .flatten()
                .unwrap_or(destination.local);
            changed |= set_origin(state, local, PointerOrigin::UnknownRaw);
        }
        if call_effect.dest_gets_guard_owned {
            if destination.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref)) {
                if let Some(target) = state.mut_ref_target[destination.local] {
                    changed |= state.taint_target_with_guard(target);
                }
            } else {
                changed |= state.taint_target_with_guard(destination.local);
            }
        }
        if call_effect.dest_gets_thread_id {
            changed |= state.thread_id.insert(destination.local);
        }
        for index in 0..args.len().min(64) {
            if call_effect.taint_unknown_raw_arg_mask & (1 << index) != 0
                && let Some(place) = args[index].node.place()
            {
                let mut tainted = vec![place.local];
                if let Some(target) = state.mut_ref_target[place.local] {
                    tainted.push(target);
                }
                tainted.extend(state.closure_upvars[place.local].iter().copied());
                for target in tainted {
                    changed |= set_origin(state, target, PointerOrigin::UnknownRaw);
                    if target.index() >= 1
                        && target.index() <= body.arg_count
                        && matches!(
                            body.local_decls[target].ty.kind(),
                            ty::Ref(_, _, ty::Mutability::Mut)
                                | ty::RawPtr(..)
                                | ty::Closure(..)
                                | ty::Coroutine(..)
                        )
                    {
                        let arg_idx = target.index() - 1;
                        if arg_idx < 64 {
                            analysis.unknown_raw_args_mask |= 1u64 << arg_idx;
                        }
                    }
                }
            }
            if call_effect.taint_arg_mask & (1 << index) != 0
                && let Some(place) = args[index].node.place()
            {
                changed |= state.taint_target_with_guard(place.local);
                let mut tainted = vec![place.local];
                if let Some(target) = state.mut_ref_target[place.local] {
                    tainted.push(target);
                }
                tainted.extend(state.closure_upvars[place.local].iter().copied());
                for target in tainted {
                    if target.index() >= 1 && target.index() <= body.arg_count {
                        let target_ty = body.local_decls[target].ty;
                        if matches!(
                            target_ty.kind(),
                            ty::Ref(_, _, ty::Mutability::Mut)
                                | ty::RawPtr(..)
                                | ty::Closure(..)
                                | ty::Coroutine(..)
                        ) {
                            let arg_idx = target.index() - 1;
                            if arg_idx < 64 {
                                analysis.tied_args_mask |= 1u64 << arg_idx;
                            }
                        }
                    }
                }
            }
        }

        let intrinsic_name =
            def_id.and_then(|did| tcx.intrinsic(did)).and_then(|intrinsic| match intrinsic.name {
                ty::Intrinsic::Rustc(name) => Some(name),
                _ => None,
            });
        let pointer_intrinsic = intrinsic_name.as_ref().is_some_and(|name| {
            matches!(
                name.as_str(),
                "copy"
                    | "copy_nonoverlapping"
                    | "write_bytes"
                    | "raw_eq"
                    | "compare_bytes"
                    | "typed_swap_nonoverlapping"
                    | "read_via_copy"
                    | "write_via_move"
                    | "simd_gather"
                    | "simd_scatter"
                    | "simd_masked_load"
                    | "simd_masked_store"
            )
        });
        if intrinsic_name
            .as_ref()
            .is_some_and(|name| matches!(name.as_str(), "copy" | "copy_nonoverlapping"))
            && args.len() >= 2
        {
            let src_origin = state.operand_origin_deref(&args[0].node);
            let src_guard = state.operand_has_guard(tcx, env, body, &args[0].node)
                || args[0].node.place().is_some_and(|place| {
                    state.mut_ref_target[place.local]
                        .is_some_and(|target| state.guard_owned.contains(target))
                });
            if (src_origin == PointerOrigin::Tls || src_guard)
                && let Some(place) = args[1].node.place()
            {
                changed |= set_origin(state, place.local, src_origin);
                if let Some(target) = state.mut_ref_target[place.local] {
                    changed |= set_origin(state, target, src_origin);
                }
                if src_guard {
                    changed |= state.taint_target_with_guard(place.local);
                }
            }
        }
        let safe_pointer_op = pointer_intrinsic
            && args.iter().all(|arg| {
                state.operand_origin(tcx, env, &arg.node) == PointerOrigin::SafePrivate
            });
        if pointer_intrinsic && !safe_pointer_op {
            analysis.unsafe_deref_blocks.insert(bb);
            analysis.term_deferred[bb] = true;
            mark_deferred(
                bb,
                DeferralCauseKind::UnresolvedRawPtr,
                span,
                &mut analysis.deferred,
                &mut analysis.causes,
                &mut analysis.spans,
            );
        } else if !pointer_intrinsic
            && !summary.is_runtime_internal
            && summary.body_effect == BodyEffect::RequiresCallerDeferral
        {
            analysis.term_deferred[bb] = true;
            mark_deferred(
                bb,
                summary.primary_cause,
                span,
                &mut analysis.deferred,
                &mut analysis.causes,
                &mut analysis.spans,
            );
        }
        match summary.return_obligation {
            ReturnObligation::TiedToReturn => {
                analysis.term_deferred[bb] = true;
                mark_deferred(
                    bb,
                    summary.primary_cause,
                    span,
                    &mut analysis.deferred,
                    &mut analysis.causes,
                    &mut analysis.spans,
                );
            }
            ReturnObligation::TiedToArgs(mask) => {
                analysis.term_deferred[bb] = true;
                mark_deferred(
                    bb,
                    summary.primary_cause,
                    span,
                    &mut analysis.deferred,
                    &mut analysis.causes,
                    &mut analysis.spans,
                );
                for index in 0..args.len().min(64) {
                    if mask & (1 << index) != 0
                        && let Some(place) = args[index].node.place()
                    {
                        state.taint_target_with_guard(place.local);
                    }
                }
            }
            ReturnObligation::Poison | ReturnObligation::None => {}
        }
    } else if !matches!(func_ty.kind(), ty::FnDef(..)) {
        if !func_ty.fn_sig_abi(tcx).is_rustic_abi() {
            analysis.term_deferred[bb] = true;
            mark_deferred(
                bb,
                DeferralCauseKind::ForeignFunctionCall,
                span,
                &mut analysis.deferred,
                &mut analysis.causes,
                &mut analysis.spans,
            );
        } else if state.operand_origin(tcx, env, func) >= PointerOrigin::UnknownRaw {
            analysis.term_deferred[bb] = true;
            mark_deferred(
                bb,
                DeferralCauseKind::OpaqueIndirectCall,
                span,
                &mut analysis.deferred,
                &mut analysis.causes,
                &mut analysis.spans,
            );
        }
    } else {
        analysis.term_deferred[bb] = true;
        mark_deferred(
            bb,
            DeferralCauseKind::OpaqueIndirectCall,
            span,
            &mut analysis.deferred,
            &mut analysis.causes,
            &mut analysis.spans,
        );
    }
    changed
}

fn propagate_call_argument_metadata(
    args: &[Spanned<Operand<'_>>],
    destination: Place<'_>,
    destination_ty: Ty<'_>,
    state: &mut AbstractState,
) -> bool {
    let mut changed = false;
    if args
        .iter()
        .any(|arg| arg.node.place().is_some_and(|place| state.arg_derived.contains(place.local)))
        && state.arg_derived.insert(destination.local)
    {
        changed = true;
    }
    if args.iter().any(|arg| {
        arg.node.place().is_some_and(|place| state.exposed_arg_addr.contains(place.local))
    }) && state.exposed_arg_addr.insert(destination.local)
    {
        changed = true;
    }
    if matches!(destination_ty.kind(), ty::Ref(..) | ty::RawPtr(..))
        && args.iter().any(|arg| {
            arg.node.place().is_some_and(|place| state.arg_ref_locals.contains(place.local))
        })
        && state.arg_ref_locals.insert(destination.local)
    {
        changed = true;
    }
    if !matches!(destination_ty.kind(), ty::Ref(..))
        && ((matches!(destination_ty.kind(), ty::RawPtr(..))
            && args.iter().any(|arg| {
                arg.node.place().is_some_and(|place| state.arg_ref_locals.contains(place.local))
            }))
            || args.iter().any(|arg| {
                arg.node.place().is_some_and(|place| state.arg_raw_ptr.contains(place.local))
            }))
        && state.arg_raw_ptr.insert(destination.local)
    {
        changed = true;
    }
    for arg in args {
        if let Some(place) = arg.node.place() {
            let mask = state.arg_dep_masks[destination.local] | state.arg_dep_masks[place.local];
            if mask != state.arg_dep_masks[destination.local] {
                state.arg_dep_masks[destination.local] = mask;
                changed = true;
            }
        }
    }
    changed
}

fn propagate_arg_to_return<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    mask: u64,
    args: &[Spanned<Operand<'tcx>>],
    destination: Place<'tcx>,
    destination_ty: Ty<'tcx>,
    state: &mut AbstractState,
) -> bool {
    let destination_is_guard_free =
        place_is_preempt_guard_free(tcx, env, body, destination, state);
    let destination_is_preempt_value =
        place_is_preempt_value(tcx, env, body, destination, state);
    let can_carry = matches!(destination_ty.kind(), ty::Ref(..) | ty::RawPtr(..))
        || ptr_like_pointee(tcx, destination_ty, 0).is_some()
        || ty_contains_fn_ptr(destination_ty)
        || !destination_is_preempt_value
        || !destination_is_guard_free;
    let mut changed = false;
    for index in 0..args.len().min(64) {
        if mask & (1 << index) == 0 {
            continue;
        }
        if let Some(place) = args[index].node.place() {
            if state.thread_id.contains(place.local) && state.thread_id.insert(destination.local) {
                changed = true;
            }
            let arg_mask =
                state.arg_dep_masks[destination.local] | state.arg_dep_masks[place.local];
            if arg_mask != state.arg_dep_masks[destination.local] {
                state.arg_dep_masks[destination.local] = arg_mask;
                changed = true;
            }
            if state.arg_derived.contains(place.local)
                && state.arg_derived.insert(destination.local)
            {
                changed = true;
            }
            if state.exposed_arg_addr.contains(place.local)
                && state.exposed_arg_addr.insert(destination.local)
            {
                changed = true;
            }
            if matches!(destination_ty.kind(), ty::Ref(..) | ty::RawPtr(..))
                && state.arg_ref_locals.contains(place.local)
                && state.arg_ref_locals.insert(destination.local)
            {
                changed = true;
            }
            if !matches!(destination_ty.kind(), ty::Ref(..))
                && state.arg_raw_ptr.contains(place.local)
                && state.arg_raw_ptr.insert(destination.local)
            {
                changed = true;
            }
        }
        let source_is_ref =
            matches!(args[index].node.ty(&body.local_decls, tcx).kind(), ty::Ref(..));
        let borrowed_guard_deref = source_is_ref
            && matches!(destination_ty.kind(), ty::Ref(..) | ty::RawPtr(..))
            && destination_is_guard_free;
        if can_carry {
            let origin = state.operand_origin(tcx, env, &args[index].node);
            if origin == PointerOrigin::Tls
                || (origin == PointerOrigin::UnknownRaw
                    && ty_can_carry_unknown_raw(tcx, env, destination_ty))
            {
                changed |= set_origin(state, destination.local, origin);
            }
            if !borrowed_guard_deref && state.operand_has_guard(tcx, env, body, &args[index].node) {
                changed |= state.taint_target_with_guard(destination.local);
            }
        }
    }
    changed
}

fn mark_live_obligations(body: &Body<'_>, analysis: &mut AnalysisState) {
    let count = body.basic_blocks.len();
    let local_count = body.local_decls.len();
    let obligation_locals = body
        .local_decls
        .indices()
        .filter(|&local| analysis.domains.local_holds_obligation(local))
        .collect::<Vec<_>>();
    if obligation_locals.is_empty() {
        return;
    }
    if obligation_locals.len() <= 64 {
        let mut bit_for_local = vec![u8::MAX; local_count];
        for (bit, &local) in obligation_locals.iter().enumerate() {
            bit_for_local[local.index()] = bit as u8;
        }
        let obligation_mask = if obligation_locals.len() == 64 {
            u64::MAX
        } else {
            (1u64 << obligation_locals.len()) - 1
        };
        let mut use_masks = vec![0u64; count];
        let mut def_masks = vec![0u64; count];
        let mut probe = DenseBitSet::new_empty(local_count);
        for (bb, block) in body.basic_blocks.iter_enumerated() {
            transfer_block_liveness_backward(block, &mut probe);
            use_masks[bb.index()] = probe.iter().fold(0, |mask, local| {
                let bit = bit_for_local[local.index()];
                if bit == u8::MAX { mask } else { mask | (1u64 << bit) }
            });

            probe.clear();
            for &local in &obligation_locals {
                probe.insert(local);
            }
            transfer_block_liveness_backward(block, &mut probe);
            let after_mask = probe.iter().fold(0, |mask, local| {
                let bit = bit_for_local[local.index()];
                if bit == u8::MAX { mask } else { mask | (1u64 << bit) }
            });
            def_masks[bb.index()] = obligation_mask & !after_mask;
            probe.clear();
        }

        let mut live_in = vec![0u64; count];
        let mut live_out = vec![0u64; count];
        for _ in 0..count.saturating_mul(obligation_locals.len()).saturating_add(1) {
            let mut changed = false;
            for bb in (0..count).rev().map(BasicBlock::from_usize) {
                let block = &body.basic_blocks[bb];
                let mut next_out = 0u64;
                for successor in block.terminator.successors() {
                    if !block.is_cleanup && body.basic_blocks[successor].is_cleanup {
                        continue;
                    }
                    next_out |= live_in[successor.index()];
                }
                let next_in = (next_out & !def_masks[bb.index()]) | use_masks[bb.index()];
                if live_out[bb.index()] != next_out || live_in[bb.index()] != next_in {
                    live_out[bb.index()] = next_out;
                    live_in[bb.index()] = next_in;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for bb in body.basic_blocks.indices() {
            if live_in[bb.index()] & obligation_mask != 0
                || live_out[bb.index()] & obligation_mask != 0
            {
                analysis.term_deferred[bb] = true;
                mark_local!(analysis, bb, DeferralCauseKind::UnsafeNonPriv, body.span);
            }
        }
        return;
    }

    let mut live_in = vec![DenseBitSet::new_empty(local_count); count];
    let mut live_out = vec![DenseBitSet::new_empty(local_count); count];
    for _ in 0..count.saturating_mul(local_count).saturating_add(1) {
        let mut changed = false;
        for bb in (0..count).rev().map(BasicBlock::from_usize) {
            let mut next_out = DenseBitSet::new_empty(local_count);
            for successor in body.basic_blocks[bb].terminator.successors() {
                if !body.basic_blocks[bb].is_cleanup && body.basic_blocks[successor].is_cleanup {
                    continue;
                }
                next_out.union(&live_in[successor.index()]);
            }
            let mut next_in = next_out.clone();
            transfer_block_liveness_backward(&body.basic_blocks[bb], &mut next_in);
            if live_out[bb.index()] != next_out || live_in[bb.index()] != next_in {
                live_out[bb.index()] = next_out;
                live_in[bb.index()] = next_in;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for bb in body.basic_blocks.indices() {
        if obligation_locals.iter().any(|&local| {
            live_in[bb.index()].contains(local) || live_out[bb.index()].contains(local)
        }) {
            analysis.term_deferred[bb] = true;
            mark_local!(analysis, bb, DeferralCauseKind::UnsafeNonPriv, body.span);
        }
    }
}

fn mark_thread_id_branches(body: &Body<'_>, analysis: &mut AnalysisState) {
    if analysis.domains.thread_id.is_empty() {
        return;
    }
    let count = body.basic_blocks.len();
    let mut stack = Vec::new();
    let mut visited = DenseBitSet::new_empty(count);
    for (bb, block) in body.basic_blocks.iter_enumerated() {
        if !block.is_cleanup
            && let TerminatorKind::SwitchInt { discr, .. } = &block.terminator.kind
            && discr.place().is_some_and(|place| analysis.domains.thread_id.contains(place.local))
            && visited.insert(bb)
        {
            stack.push(bb);
        }
    }
    while let Some(bb) = stack.pop() {
        analysis.term_deferred[bb] = true;
        mark_local!(
            analysis,
            bb,
            DeferralCauseKind::ThreadIdentity,
            body.basic_blocks[bb].terminator.source_info.span,
        );
        for successor in body.basic_blocks[bb].terminator.successors() {
            if !body.basic_blocks[successor].is_cleanup && visited.insert(successor) {
                stack.push(successor);
            }
        }
    }
}

fn poison_union(analysis: &AnalysisState) -> DenseBitSet<BasicBlock> {
    let mut all = analysis.poison.clone();
    all.union(&analysis.callee_poison);
    all
}

fn poison_reaches_return(body: &Body<'_>, poison: &DenseBitSet<BasicBlock>) -> bool {
    if poison.is_empty() {
        return false;
    }
    let mut visited = poison.clone();
    let mut stack: Vec<_> = poison.iter().collect();
    while let Some(bb) = stack.pop() {
        let block = &body.basic_blocks[bb];
        if block.is_cleanup {
            continue;
        }
        if matches!(block.terminator.kind, TerminatorKind::Return) {
            return true;
        }
        for successor in block.terminator.successors() {
            if !body.basic_blocks[successor].is_cleanup && visited.insert(successor) {
                stack.push(successor);
            }
        }
    }
    false
}

fn args_instance<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    func: &Operand<'tcx>,
) -> Option<Instance<'tcx>> {
    let ty::FnDef(def_id, args) = func.ty(&body.local_decls, tcx).kind() else {
        return None;
    };
    let args = args.no_bound_vars()?;
    Instance::try_resolve(tcx, TypingEnv::fully_monomorphized(), def_id, args).ok().flatten()
}

fn mark_deferred(
    bb: BasicBlock,
    cause: DeferralCauseKind,
    span: Span,
    deferred: &mut IndexVec<BasicBlock, bool>,
    causes: &mut IndexVec<BasicBlock, Option<DeferralCauseKind>>,
    spans: &mut IndexVec<BasicBlock, Option<Span>>,
) {
    deferred[bb] = true;
    causes[bb].get_or_insert(cause);
    spans[bb].get_or_insert(span);
}
