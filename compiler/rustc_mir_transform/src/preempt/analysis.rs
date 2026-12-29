use rustc_attr_ir::InlineAttr;
use rustc_data_structures::fx::FxHashMap;
use rustc_index::IndexVec;
use rustc_index::bit_set::DenseBitSet;
use rustc_middle::middle::preempt::{
    BodyEffect, DeferralCauseKind, DiagnosticCause, FnRole, PreemptSummary, SummaryFlags,
    has_preempt_uninstrumented_attr, is_preempt_boundary_attr, is_preempt_runtime_attr,
    preempt_root_kind,
};
use rustc_middle::mir::*;
use rustc_middle::ty::{self, Instance, Ty, TyCtxt, TypingEnv};
use rustc_span::{Span, sym};
use std::cell::RefCell;

use super::domains::{
    AbstractState, PointerOrigin, def_id_is_ptr_addr, ty_can_carry_unknown_raw,
    ty_contains_non_send_shared_ref, ty_is_mut_outparam_carrier, ty_is_tls_index_key,
};
use super::sync_locks::{
    compute_sync_critical_section, has_unacquired_sync_release,
    has_unreleased_acquire_reaching_return,
};
pub(crate) use super::obligations::{cfg_has_backedge, is_section_protected_tls_leaf};
pub(crate) use super::solver::{fully_monomorphized_body, is_naked_fn};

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
    pub block_primary_cause: IndexVec<BasicBlock, Option<DiagnosticCause>>,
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

pub(super) struct AnalysisState<'tcx> {
    pub(super) domains: AbstractState,
    pub(super) initial_origin: IndexVec<Local, PointerOrigin>,
    pub(super) initial_guard: DenseBitSet<Local>,
    pub(super) initial_guard_fields: IndexVec<Local, u64>,
    pub(super) current_guard_fields: IndexVec<Local, u64>,
    pub(super) dirty_origins: DenseBitSet<Local>,
    pub(super) tls_origins: DenseBitSet<Local>,
    pub(super) dirty_fields: DenseBitSet<Local>,
    pub(super) drop_release_cache: RefCell<FxHashMap<Ty<'tcx>, bool>>,
    pub(super) promoted_guard_defs: Vec<(BasicBlock, Local)>,
    pub(super) flow: Option<super::provenance::FlowFacts>,
    pub(super) call_metadata: IndexVec<BasicBlock, CallMetadata<'tcx>>,
    pub(super) deferred: IndexVec<BasicBlock, bool>,
    pub(super) term_deferred: IndexVec<BasicBlock, bool>,
    pub(super) causes: IndexVec<BasicBlock, Option<DiagnosticCause>>,
    pub(super) spans: IndexVec<BasicBlock, Option<Span>>,
    pub(super) poison: DenseBitSet<BasicBlock>,
    pub(super) callee_poison: DenseBitSet<BasicBlock>,
    pub(super) sync_acquire_blocks: DenseBitSet<BasicBlock>,
    pub(super) sync_release_blocks: DenseBitSet<BasicBlock>,
    pub(super) unacquired_candidate_releases: DenseBitSet<BasicBlock>,
    pub(super) call_sync_release_blocks: DenseBitSet<BasicBlock>,
    pub(super) drop_sync_release_blocks: DenseBitSet<BasicBlock>,
    pub(super) locally_acquired_guards: DenseBitSet<Local>,
    pub(super) unsafe_deref_blocks: DenseBitSet<BasicBlock>,
    pub(super) has_sync_acquire: bool,
    pub(super) has_backedge: bool,
    pub(super) has_loop_or_opaque_call: bool,
    pub(super) has_thread_id: bool,
    pub(super) has_thread_local_ref: bool,
    pub(super) has_tls_value_read: bool,
    pub(super) tail_call_requires_caller_deferral: bool,
    pub(super) guard_args_mask: u64,
    pub(super) tls_args_mask: u64,
    pub(super) arg_to_arg_matrix: u64,
    pub(super) manually_drop_guard_sites: Vec<(BasicBlock, Local, u64)>,
    pub(super) non_manually_drop_poison: DenseBitSet<BasicBlock>,
    pub(super) stores_arg_to_upvar: bool,
    pub(super) unknown_raw_args_mask: u64,
    pub(super) body_cause: DeferralCauseKind,
    pub(super) escapes_arg_to_global: bool,
}

pub(super) struct DropReleaseCache<'a, 'tcx> {
    cache: &'a RefCell<FxHashMap<Ty<'tcx>, bool>>,
}

impl<'a, 'tcx> DropReleaseCache<'a, 'tcx> {
    pub(super) fn new(cache: &'a RefCell<FxHashMap<Ty<'tcx>, bool>>) -> Self {
        Self { cache }
    }

    pub(super) fn drop_ty_has_unacquired_release(
        &self,
        tcx: TyCtxt<'tcx>,
        env: TypingEnv<'tcx>,
        ty: Ty<'tcx>,
        instance: Instance<'tcx>,
        summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    ) -> bool {
        if ty.is_trivially_preempt_guard_free() {
            return false;
        }
        if let Some(&result) = self.cache.borrow().get(&ty) {
            return result;
        }
        let result = super::solver::drop_ty_has_unacquired_release(tcx, env, ty, instance, summaries);
        self.cache.borrow_mut().insert(ty, result);
        result
    }
}

#[derive(Clone, Copy, Default)]
pub(super) struct CallMetadata<'tcx> {
    pub(super) resolved_callee: Option<Instance<'tcx>>,
    pub(super) atomic_flags: Option<super::intrinsics::AtomicOrderingFlags>,
    pub(super) is_intrinsic: bool,
    pub(super) noinline: bool,
    pub(super) is_mem_forget: bool,
    pub(super) is_ptr_addr: bool,
}

impl<'tcx> AnalysisState<'tcx> {
    fn new(
        tcx: TyCtxt<'tcx>,
        env: TypingEnv<'tcx>,
        instance: Instance<'tcx>,
        body: &Body<'tcx>,
        summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    ) -> Self {
        let blocks = body.basic_blocks.len();
        let domains = AbstractState::new(tcx, env, instance, body);
        let initial_origin = domains.ptr_origin.clone();
        let initial_guard = domains.guard_owned.clone();
        let mut initial_guard_fields = IndexVec::from_elem_n(0, body.local_decls.len());
        for local in body.local_decls.indices() {
            if domains.ptr_origin[local] == PointerOrigin::Tls || domains.guard_owned.contains(local) {
                initial_guard_fields[local] = u64::MAX;
            }
        }
        let local_count = body.local_decls.len();
        let mut dirty_origins = DenseBitSet::new_empty(local_count);
        let mut tls_origins = DenseBitSet::new_empty(local_count);
        for local in domains.ptr_origin.indices() {
            if domains.ptr_origin[local] != PointerOrigin::SafePrivate {
                dirty_origins.insert(local);
            }
            if domains.ptr_origin[local] == PointerOrigin::Tls {
                tls_origins.insert(local);
            }
        }
        let has_backedge = super::obligations::cfg_has_backedge(body);
        let mut call_metadata = IndexVec::from_elem_n(CallMetadata::default(), blocks);
        for (bb, block) in body.basic_blocks.iter_enumerated() {
            if block.is_cleanup {
                continue;
            }
            let (func, args) = match &block.terminator.kind {
                TerminatorKind::Call { func, args, .. }
                | TerminatorKind::TailCall { func, args, .. } => (func, args),
                _ => continue,
            };
            let func_ty = func.ty(&body.local_decls, tcx);
            let def_id = match func_ty.kind() {
                ty::FnDef(def_id, _) => Some(def_id),
                _ => None,
            };
            let resolved_callee = args_instance(tcx, body, func);
            let noinline = def_id.is_some_and(|did| {
                matches!(
                    tcx.def_kind(did),
                    rustc_hir::def::DefKind::Fn
                        | rustc_hir::def::DefKind::AssocFn
                        | rustc_hir::def::DefKind::Closure
                        | rustc_hir::def::DefKind::SyntheticCoroutineBody
                ) && matches!(tcx.codegen_fn_attrs(did).inline, InlineAttr::Never)
            });
            let is_intrinsic = def_id.is_some_and(|did| tcx.intrinsic(did).is_some())
                || resolved_callee.is_some_and(|callee| {
                    matches!(
                        callee.def,
                        ty::InstanceKind::Intrinsic(..) | ty::InstanceKind::LlvmIntrinsic(..)
                    )
                });
            let atomic_flags = def_id
                .and_then(|did| super::intrinsics::call_atomic_ordering_flags(tcx, body, did, args));
            let (is_mem_forget, is_ptr_addr) = if let Some(did) = def_id {
                let crate_name = tcx.crate_name(did.krate);
                if crate_name == sym::core || crate_name == sym::std {
                    (
                        tcx.is_diagnostic_item(sym::mem_forget, did),
                        def_id_is_ptr_addr(tcx, did),
                    )
                } else {
                    (false, false)
                }
            } else {
                (false, false)
            };
            call_metadata[bb] = CallMetadata {
                resolved_callee,
                atomic_flags,
                is_intrinsic,
                noinline,
                is_mem_forget,
                is_ptr_addr,
            };
        }
        Self {
            domains,
            initial_origin,
            initial_guard,
            initial_guard_fields,
            current_guard_fields: IndexVec::from_elem_n(0, local_count),
            dirty_origins,
            tls_origins,
            dirty_fields: DenseBitSet::new_empty(local_count),
            drop_release_cache: RefCell::new(FxHashMap::default()),
            promoted_guard_defs: Vec::new(),
            flow: None,
            call_metadata,
            deferred: IndexVec::from_elem_n(false, blocks),
            term_deferred: IndexVec::from_elem_n(false, blocks),
            causes: IndexVec::from_elem_n(None, blocks),
            spans: IndexVec::from_elem_n(None, blocks),
            poison: DenseBitSet::new_empty(blocks),
            callee_poison: DenseBitSet::new_empty(blocks),
            sync_acquire_blocks: DenseBitSet::new_empty(blocks),
            sync_release_blocks: DenseBitSet::new_empty(blocks),
            unacquired_candidate_releases: DenseBitSet::new_empty(blocks),
            call_sync_release_blocks: DenseBitSet::new_empty(blocks),
            drop_sync_release_blocks: DenseBitSet::new_empty(blocks),
            locally_acquired_guards: DenseBitSet::new_empty(local_count),
            unsafe_deref_blocks: DenseBitSet::new_empty(blocks),
            has_sync_acquire: summaries.get(&instance).is_some_and(|summary| {
                summary.flags.contains(SummaryFlags::HAS_UNRELEASED_ACQUIRE)
            }),
            has_backedge,
            has_loop_or_opaque_call: has_backedge,
            has_thread_id: preempt_root_kind(tcx, instance.def_id())
                == Some(rustc_middle::middle::preempt::PreemptRootKind::ThreadId),
            has_thread_local_ref: false,
            has_tls_value_read: false,
            tail_call_requires_caller_deferral: false,
            guard_args_mask: 0,
            tls_args_mask: 0,
            arg_to_arg_matrix: 0,
            manually_drop_guard_sites: Vec::new(),
            non_manually_drop_poison: DenseBitSet::new_empty(blocks),
            stores_arg_to_upvar: false,
            unknown_raw_args_mask: 0,
            body_cause: DeferralCauseKind::Unknown,
            escapes_arg_to_global: false,
        }
    }

    pub(super) fn drop_ty_has_unacquired_release(
        &self,
        tcx: TyCtxt<'tcx>,
        env: TypingEnv<'tcx>,
        ty: Ty<'tcx>,
        instance: Instance<'tcx>,
        summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    ) -> bool {
        DropReleaseCache::new(&self.drop_release_cache)
            .drop_ty_has_unacquired_release(tcx, env, ty, instance, summaries)
    }

    pub(super) fn record_poison(&mut self, bb: BasicBlock) {
        self.poison.insert(bb);
        self.non_manually_drop_poison.insert(bb);
    }
}

pub(super) fn ty_is_sync_acquire_status<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
) -> bool {
    if ty.is_unit() || matches!(ty.kind(), ty::Bool) {
        return true;
    }
    if let Ok(layout) = tcx.layout_of(env.as_query_input(ty))
        && layout.is_zst()
    {
        return true;
    }
    if let ty::Adt(adt, args) = ty.kind()
        && tcx.is_diagnostic_item(sym::Option, adt.did())
        && let Some(inner) = args.types().next()
        && let Ok(layout) = tcx.layout_of(env.as_query_input(inner))
        && layout.is_zst()
    {
        return true;
    }
    false
}

pub(crate) fn analyze_body_with_summaries<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
) -> PreemptHazardAnalysisResult {
    let env = TypingEnv::fully_monomorphized();
    let block_count = body.basic_blocks.len();
    if let Some(summary) = super::provenance::try_fast_path_summary(tcx, instance, body, summaries) {
        let mut safe_blocks = DenseBitSet::new_empty(block_count);
        for (bb, block) in body.basic_blocks.iter_enumerated() {
            if !block.is_cleanup {
                safe_blocks.insert(bb);
            }
        }
        return PreemptHazardAnalysisResult {
            summary,
            block_deferred_on_entry: IndexVec::from_elem_n(false, block_count),
            block_deferred_on_exit: IndexVec::from_elem_n(false, block_count),
            split_before_safe_call: DenseBitSet::new_empty(block_count),
            block_primary_cause: IndexVec::from_elem_n(None, block_count),
            block_primary_span: IndexVec::from_elem_n(None, block_count),
            safe_blocks,
            poison_blocks: DenseBitSet::new_empty(block_count),
            needs_indefinite_poison: false,
        };
    }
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
                    analysis.record_poison(bb);
                }
            }
        } else {
            for (bb, block) in body.basic_blocks.iter_enumerated() {
                if matches!(block.terminator.kind, TerminatorKind::Return) {
                    analysis.record_poison(bb);
                    mark_local!(analysis, bb, DeferralCauseKind::OpaqueIndirectCall, body.span);
                }
            }
        }
    }

    super::provenance::propagate_body_fixed_point(tcx, env, instance, body, summaries, &mut analysis);

    let return_ty = body.return_ty();
    if !return_ty.is_preempt_guard_free(tcx, env)
        || analysis.drop_ty_has_unacquired_release(tcx, env, return_ty, instance, summaries)
    {
        let mut manually_drop_blocks = DenseBitSet::new_empty(block_count);
        for &(bb, _, _) in &analysis.manually_drop_guard_sites {
            manually_drop_blocks.insert(bb);
        }
        for bb in manually_drop_blocks.iter() {
            if analysis.non_manually_drop_poison.contains(bb)
                || super::provenance::block_has_unwind_on_return_path(tcx, body, bb)
            {
                continue;
            }
            let sites_are_transferred = analysis
                .manually_drop_guard_sites
                .iter()
                .filter(|(site_bb, _, _)| *site_bb == bb)
                .all(|(_, _, source_mask)| {
                    *source_mask != 0
                        && (*source_mask & analysis.domains.arg_dep_masks[RETURN_PLACE]) != 0
                });
            if sites_are_transferred {
                analysis.poison.remove(bb);
            }
        }
    }

    // Detect owned `!PreemptGuardFree` parameters silently dropped by MIR DCE
    // (such as `-O2` eliminating `let _ = ManuallyDrop::new(guard_param);`).
    let has_normal_return = body.basic_blocks.iter().any(|block| {
        !block.is_cleanup
            && matches!(block.terminator.kind, TerminatorKind::Return | TerminatorKind::TailCall { .. })
    });
    if has_normal_return && !tcx.is_diagnostic_item(sym::mem_forget, body.source.def_id()) {
        for local in body.args_iter() {
            let arg_index = local.index() - 1;
            let arg_ty = body.local_decls[local].ty;
            if matches!(arg_ty.kind(), ty::Ref(..) | ty::RawPtr(..))
                || arg_ty.is_preempt_guard_free(tcx, env)
                || !arg_ty.needs_drop(tcx, env)
            {
                continue;
            }
            let bit = if arg_index < 64 { 1u64 << arg_index } else { 0 };
            let returned = (analysis.domains.arg_dep_masks[RETURN_PLACE] & bit) != 0;
            let stored_to_arg = arg_index < 8
                && (0..body.arg_count.min(8)).any(|dst| {
                    PreemptSummary::arg_to_arg_bit(dst, arg_index) & analysis.arg_to_arg_matrix != 0
                });
            if returned || stored_to_arg || analysis.escapes_arg_to_global || analysis.stores_arg_to_upvar {
                continue;
            }
            let mut param_set = DenseBitSet::new_empty(body.local_decls.len());
            param_set.insert(local);
            let handled_in_body = body.basic_blocks.iter().any(|block| {
                if block.is_cleanup {
                    return false;
                }
                let used_in_stmt = block.statements.iter().any(|stmt| match &stmt.kind {
                    StatementKind::Assign(assign) => {
                        let (dst, rvalue) = &**assign;
                        dst.local == local || super::domains::rvalue_uses_any(rvalue, &param_set)
                    }
                    StatementKind::SetDiscriminant { place, .. } => place.local == local,
                    StatementKind::Intrinsic(intrinsic) => match &**intrinsic {
                        NonDivergingIntrinsic::CopyNonOverlapping(copy) => {
                            copy.src.place().is_some_and(|p| p.local == local)
                                || copy.dst.place().is_some_and(|p| p.local == local)
                        }
                        NonDivergingIntrinsic::Assume(_) => false,
                    },
                    _ => false,
                });
                if used_in_stmt {
                    return true;
                }
                match &block.terminator.kind {
                    TerminatorKind::Drop { place, .. } => place.local == local,
                    TerminatorKind::Call { args, .. } | TerminatorKind::TailCall { args, .. } => {
                        args.iter().any(|arg| {
                            arg.node.place().is_some_and(|place| {
                                place.local == local
                                    || (analysis.domains.arg_dep_masks[place.local] & bit) != 0
                            })
                        })
                    }
                    TerminatorKind::SwitchInt { discr, .. } => {
                        discr.place().is_some_and(|place| place.local == local)
                    }
                    TerminatorKind::InlineAsm { operands, .. } => operands.iter().any(|op| match op {
                        InlineAsmOperand::In { value, .. } => {
                            value.place().is_some_and(|p| p.local == local)
                        }
                        InlineAsmOperand::InOut { in_value, out_place, .. } => {
                            in_value.place().is_some_and(|p| p.local == local)
                                || out_place.is_some_and(|p| p.local == local)
                        }
                        InlineAsmOperand::Out { place, .. } => {
                            place.is_some_and(|p| p.local == local)
                        }
                        InlineAsmOperand::Const { .. }
                        | InlineAsmOperand::SymFn { .. }
                        | InlineAsmOperand::SymStatic { .. }
                        | InlineAsmOperand::Label { .. } => false,
                    }),
                    _ => false,
                }
            });
            if !handled_in_body {
                analysis.record_poison(START_BLOCK);
                analysis.term_deferred[START_BLOCK] = true;
                mark_local!(
                    analysis,
                    START_BLOCK,
                    DeferralCauseKind::IndefiniteEscalation,
                    body.span,
                );
            }
        }
    }

    let paired_releases = if analysis.sync_acquire_blocks.is_empty()
        && analysis.unacquired_candidate_releases.is_empty()
    {
        Vec::new()
    } else {
        super::obligations::analyze_sync_targets_and_guards(tcx, env, instance, body, summaries, &mut analysis)
    };

    for bb in analysis.drop_sync_release_blocks.iter() {
        if let TerminatorKind::Drop { place, .. } = &body.basic_blocks[bb].terminator.kind
            && analysis.locally_acquired_guards.contains(place.local)
        {
            analysis.unacquired_candidate_releases.remove(bb);
        }
    }
    for bb in analysis.call_sync_release_blocks.iter() {
        if let TerminatorKind::Call { args, .. } = &body.basic_blocks[bb].terminator.kind
            && args.len() == 1
            && args[0].node.place().is_some_and(|place| {
                !matches!(body.local_decls[place.local].ty.kind(), ty::Ref(..) | ty::RawPtr(..))
                    && analysis.locally_acquired_guards.contains(place.local)
            })
        {
            analysis.unacquired_candidate_releases.remove(bb);
        }
    }

    super::obligations::mark_live_obligations(body, &mut analysis);
    super::obligations::mark_thread_id_branches(body, &mut analysis);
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
            || analysis.drop_ty_has_unacquired_release(tcx, env, output_ty, instance, summaries));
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
    let local_returns_poison = super::obligations::poison_reaches_return(body, &analysis.poison);
    let callee_poison_reaches_return = super::obligations::poison_reaches_return(body, &analysis.callee_poison);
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
        ty_is_sync_acquire_status(tcx, env, output_ty),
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

    let output_is_guard_free = analysis.domains.local_is_guard_free(tcx, env, body, RETURN_PLACE);
    let mut flags = SummaryFlags::empty();
    if local_returns_poison || callee_poison_reaches_return {
        flags.insert(SummaryFlags::SELF_EMITS_POISON);
    }
    if analysis.domains.ptr_origin[RETURN_PLACE] == PointerOrigin::Tls || tls_returns_non_sync_ref {
        flags.insert(SummaryFlags::RETURNS_TLS_ORIGIN);
    }
    if analysis.domains.thread_id.contains(RETURN_PLACE) || thread_id_returns_guard {
        flags.insert(SummaryFlags::RETURNS_THREAD_ID);
    }
    if analysis.domains.guard_owned.contains(RETURN_PLACE)
        || !output_is_guard_free
        || sync_returns_guard
    {
        flags.insert(SummaryFlags::RETURNS_GUARD);
    }
    if (analysis.has_tls_value_read || analysis.has_thread_id || analysis.has_thread_local_ref)
        && !flags.intersects(
            SummaryFlags::RETURNS_GUARD
                .union(SummaryFlags::RETURNS_TLS_ORIGIN)
                .union(SummaryFlags::RETURNS_THREAD_ID),
        )
        && !super::solver::is_unit_or_unit_result(tcx, output_ty)
        && ty_is_tls_index_key(tcx, env, output_ty)
    {
        flags.insert(SummaryFlags::RETURNS_TLS_VALUE);
    }
    if analysis.domains.ptr_origin[RETURN_PLACE] == PointerOrigin::UnknownRaw
        && ty_can_carry_unknown_raw(tcx, env, output_ty)
    {
        flags.insert(SummaryFlags::RETURNS_UNKNOWN_RAW);
    }
    let source_def_id = body.source.def_id();
    let is_coroutine_body = tcx.is_coroutine(source_def_id)
        || matches!(
            tcx.def_kind(source_def_id),
            rustc_hir::def::DefKind::SyntheticCoroutineBody
        );
    let trait_did = tcx
        .opt_associated_item(source_def_id)
        .and_then(|item| {
            item.trait_item_def_id()
                .map(|trait_item| tcx.parent(trait_item))
                .or_else(|| item.trait_container(tcx))
        });
    let is_drop_fn = matches!(
        instance.def,
        ty::InstanceKind::Shim(ty::ShimKind::DropGlue(..))
    ) || trait_did.is_some_and(|did| tcx.is_lang_item(did, rustc_attr_ir::LangItem::Drop));
    let is_future_poll =
        trait_did.is_some_and(|did| tcx.is_lang_item(did, rustc_attr_ir::LangItem::Future));
    if has_unreleased_sync_acquire
        && !sync_returns_guard
        && !self_contained_sync_section
        && !is_coroutine_body
        && !is_drop_fn
        && !is_future_poll
        && !analysis.domains.local_needs_drop(tcx, env, body, RETURN_PLACE)
        && body.args_iter().any(|local| {
            matches!(body.local_decls[local].ty.kind(), ty::Ref(..) | ty::RawPtr(..))
        })
    {
        flags.insert(SummaryFlags::HAS_UNRELEASED_ACQUIRE);
    }
    let has_unacquired_release = if super::obligations::is_refcount_alloc_method(tcx, env, instance, body)
        || flags.contains(SummaryFlags::RETURNS_GUARD)
        || is_coroutine_body
        || is_future_poll
    {
        false
    } else {
        has_unacquired_sync_release(
            body,
            &analysis.sync_acquire_blocks,
            &analysis.unacquired_candidate_releases,
            &paired_releases,
        )
    };
    if has_unacquired_release {
        flags.insert(SummaryFlags::HAS_UNACQUIRED_RELEASE);
    }
    if analysis.domains.exposed_arg_addr.contains(RETURN_PLACE) {
        flags.insert(SummaryFlags::EXPOSES_ARG_ADDR);
    }
    if analysis.domains.arg_raw_ptr.contains(RETURN_PLACE) {
        flags.insert(SummaryFlags::RETURNS_ARG_ADDR);
    }
    if analysis.escapes_arg_to_global {
        flags.insert(SummaryFlags::ESCAPES_ARG_TO_GLOBAL);
    }
    if analysis.stores_arg_to_upvar {
        flags.insert(SummaryFlags::STORES_ARG_TO_UPVAR);
    }
    if analysis.has_loop_or_opaque_call
        || has_preempt_uninstrumented_attr(tcx, body.source.def_id())
    {
        flags.insert(SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL);
    }
    let diagnostic_cause = if local_returns_poison || callee_poison_reaches_return {
        DiagnosticCause::new(DeferralCauseKind::IndefiniteEscalation)
    } else if analysis.domains.thread_id.contains(RETURN_PLACE) || thread_id_returns_guard {
        DiagnosticCause::new(DeferralCauseKind::ThreadIdentity)
    } else if tls_returns_non_sync_ref {
        DiagnosticCause::new(DeferralCauseKind::TlsRoot)
    } else {
        analysis
            .causes
            .iter()
            .flatten()
            .next()
            .copied()
            .unwrap_or_else(|| DiagnosticCause::new(analysis.body_cause))
    };
    let role = if is_preempt_runtime_attr(tcx, body.source.def_id()) {
        FnRole::RuntimeInternal
    } else if is_preempt_boundary_attr(tcx, body.source.def_id()) {
        FnRole::BoundaryTrampoline
    } else {
        FnRole::Normal
    };
    let mut guard_args_mask = analysis.guard_args_mask;
    if let Some(flow) = &analysis.flow {
        for (bb, block) in body.basic_blocks.iter_enumerated() {
            if block.is_cleanup
                || !matches!(
                    block.terminator.kind,
                    TerminatorKind::Return | TerminatorKind::TailCall { .. }
                )
            {
                continue;
            }
            for local in body.args_iter() {
                let arg_index = local.index() - 1;
                if arg_index >= 64 {
                    continue;
                }
                let arg_ty = body.local_decls[local].ty;
                if ty_is_mut_outparam_carrier(tcx, arg_ty)
                    && !analysis.initial_guard.contains(local)
                    && flow.block_has_guard_out(bb, local)
                {
                    guard_args_mask |= 1u64 << arg_index;
                }
            }
        }
    }
    let mut summary = PreemptSummary {
        role,
        body_effect: if analysis.tail_call_requires_caller_deferral {
            BodyEffect::RequiresCallerDeferral
        } else if analysis.deferred.iter().any(|deferred| *deferred) {
            BodyEffect::SelfContainedDeferred
        } else {
            BodyEffect::Preemptible
        },
        flags,
        guard_args_mask,
        tls_args_mask: analysis.tls_args_mask,
        unknown_raw_args_mask: analysis.unknown_raw_args_mask,
        arg_to_ret_mask: analysis.domains.arg_dep_masks[RETURN_PLACE],
        arg_to_arg_matrix: analysis.arg_to_arg_matrix,
        diagnostic_cause,
    };
    if summary.has_any_return_obligation()
        && summary.body_effect == BodyEffect::Preemptible
    {
        summary.body_effect = BodyEffect::SelfContainedDeferred;
    }
    if super::obligations::is_section_protected_tls_leaf(tcx, instance, body, summary) {
        summary.role = FnRole::SectionLeaf;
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

pub(super) fn args_instance<'tcx>(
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

pub(super) fn mark_deferred(
    bb: BasicBlock,
    cause: impl Into<DiagnosticCause>,
    span: Span,
    deferred: &mut IndexVec<BasicBlock, bool>,
    causes: &mut IndexVec<BasicBlock, Option<DiagnosticCause>>,
    spans: &mut IndexVec<BasicBlock, Option<Span>>,
) {
    deferred[bb] = true;
    causes[bb].get_or_insert_with(|| cause.into());
    spans[bb].get_or_insert(span);
}
