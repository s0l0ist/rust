use rustc_attr_ir::InlineAttr;
use rustc_data_structures::fx::FxHashMap;
use rustc_index::IndexVec;
use rustc_index::bit_set::DenseBitSet;
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::middle::preempt::{
    BodyEffect, DeferralCauseKind, DiagnosticCause, PreemptSummary, SummaryFlags,
    has_preempt_uninstrumented_attr, preempt_root_kind,
};
use rustc_middle::mir::visit::Visitor;
use rustc_middle::mir::*;
use rustc_middle::ty::{self, Instance, Ty, TyCtxt, TypingEnv};
use rustc_span::{Span, Spanned, sym};
use smallvec::SmallVec;

use super::analysis::{AnalysisState, DropReleaseCache, args_instance, mark_deferred};
use super::compose::compose_direct_call;
use super::domains::{
    AbstractState, PointerOrigin, constant_global_static_target, def_id_is_ptr_addr,
    is_non_escaping_null_or_align_check, operand_is_global_static, ptr_like_pointee,
    rvalue_arg_dep_mask, rvalue_is_global_static, rvalue_is_mutable_global_static, rvalue_uses_any,
    ty_can_carry_unknown_raw, ty_contains_fn_ptr, ty_contains_non_send_shared_ref,
    ty_contains_ptr_or_ref, ty_is_mut_outparam_carrier, ty_is_std_thread_id, ty_is_tls_index_key,
    ty_owns_dyn,
};
use super::intrinsics::call_atomic_ordering_flags;
use super::sync_locks::ty_is_excluded_refcount_wrapper;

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

fn local_arg_dep_mask(local: Local, state: &AbstractState) -> u64 {
    let mut mask = state.arg_dep_masks[local];
    state.mut_ref_targets[local].for_each(|target| mask |= state.arg_dep_masks[target]);
    for &upvar in &state.closure_upvars[local] {
        mask |= state.arg_dep_masks[upvar];
    }
    mask
}

fn operand_arg_dep_mask(operand: &Operand<'_>, state: &AbstractState) -> u64 {
    operand.place().map_or(0, |place| local_arg_dep_mask(place.local, state))
}

fn rvalue_flow_arg_dep_mask(rvalue: &Rvalue<'_>, state: &AbstractState) -> u64 {
    let operand_mask = |operand: &Operand<'_>| operand_arg_dep_mask(operand, state);
    match rvalue {
        Rvalue::Use(operand, _)
        | Rvalue::Cast(_, operand, _)
        | Rvalue::UnaryOp(_, operand)
        | Rvalue::Repeat(operand, _)
        | Rvalue::WrapUnsafeBinder(operand, _) => operand_mask(operand),
        Rvalue::Aggregate(_, operands) => {
            operands.iter().fold(0, |mask, operand| mask | operand_mask(operand))
        }
        Rvalue::BinaryOp(_, operands) => operand_mask(&operands.0) | operand_mask(&operands.1),
        Rvalue::Ref(_, _, place)
        | Rvalue::RawPtr(_, place)
        | Rvalue::Reborrow(_, _, place)
        | Rvalue::CopyForDeref(place) => local_arg_dep_mask(place.local, state),
        Rvalue::ThreadLocalRef(..) | Rvalue::Discriminant(..) => 0,
    }
}

fn record_arg_to_arg<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    matrix: &mut u64,
    dst_mask: u64,
    src_mask: u64,
) {
    for dst_arg in 0..body.arg_count.min(8) {
        if dst_mask & (1u64 << dst_arg) == 0
            || !ty_contains_ptr_or_ref(
                tcx,
                env,
                body.local_decls[Local::from_usize(dst_arg + 1)].ty,
            )
        {
            continue;
        }
        for src_arg in 0..8 {
            if src_arg != dst_arg && src_mask & (1u64 << src_arg) != 0 {
                *matrix |= PreemptSummary::arg_to_arg_bit(dst_arg, src_arg);
            }
        }
    }
}

fn rvalue_has_nonconstant_place(rvalue: &Rvalue<'_>) -> bool {
    let operand_has_place = |operand: &Operand<'_>| operand.place().is_some();
    match rvalue {
        Rvalue::Use(operand, _)
        | Rvalue::Cast(_, operand, _)
        | Rvalue::UnaryOp(_, operand)
        | Rvalue::Repeat(operand, _)
        | Rvalue::WrapUnsafeBinder(operand, _) => operand_has_place(operand),
        Rvalue::Aggregate(_, operands) => operands.iter().any(operand_has_place),
        Rvalue::BinaryOp(_, operands) => {
            operand_has_place(&operands.0) || operand_has_place(&operands.1)
        }
        Rvalue::Ref(..) | Rvalue::RawPtr(..) | Rvalue::Reborrow(..) | Rvalue::CopyForDeref(..) => {
            true
        }
        Rvalue::ThreadLocalRef(..) | Rvalue::Discriminant(..) => false,
    }
}

fn rvalue_has_flow_carrying_place<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    rvalue: &Rvalue<'tcx>,
) -> bool {
    let operand_carries_flow = |operand: &Operand<'tcx>| {
        operand.place().is_some() && {
            let ty = operand.ty(&body.local_decls, tcx);
            !ty.is_preempt_guard_free(tcx, env) || ty_contains_ptr_or_ref(tcx, env, ty)
        }
    };
    match rvalue {
        Rvalue::Use(operand, _)
        | Rvalue::Cast(_, operand, _)
        | Rvalue::UnaryOp(_, operand)
        | Rvalue::Repeat(operand, _)
        | Rvalue::WrapUnsafeBinder(operand, _) => operand_carries_flow(operand),
        Rvalue::Aggregate(_, operands) => operands.iter().any(operand_carries_flow),
        Rvalue::BinaryOp(_, operands) => {
            operand_carries_flow(&operands.0) || operand_carries_flow(&operands.1)
        }
        Rvalue::Ref(..) | Rvalue::RawPtr(..) | Rvalue::Reborrow(..) | Rvalue::CopyForDeref(..) => {
            false
        }
        Rvalue::ThreadLocalRef(..) | Rvalue::Discriminant(..) => false,
    }
}

pub(super) fn block_has_unwind_on_return_path<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    start: BasicBlock,
) -> bool {
    let mut seen = DenseBitSet::new_empty(body.basic_blocks.len());
    let mut pending = vec![start];
    while let Some(bb) = pending.pop() {
        if seen.contains(bb) {
            continue;
        }
        seen.insert(bb);
        let block = &body.basic_blocks[bb];
        if block.is_cleanup {
            continue;
        }
        let may_unwind = matches!(
            block.terminator.unwind(),
            Some(UnwindAction::Cleanup(_) | UnwindAction::Continue)
        ) && match &block.terminator.kind {
            TerminatorKind::Call { func, .. } => {
                args_instance(tcx, body, func).is_none_or(|callee| {
                    !matches!(callee.def, ty::InstanceKind::Item(..))
                        || !tcx.body_is_nounwind(callee.def_id())
                })
            }
            TerminatorKind::Drop { place, .. } => {
                let drop_ty = place.ty(body, tcx).ty;
                let drop_glue = Instance::resolve_drop_glue(tcx, drop_ty);
                !tcx.body_is_nounwind(drop_glue.def_id())
            }
            _ => true,
        };
        if may_unwind {
            return true;
        }
        pending.extend(
            block
                .terminator
                .successors()
                .filter(|successor| !body.basic_blocks[*successor].is_cleanup),
        );
    }
    false
}

pub(super) fn place_is_preempt_guard_free<'tcx>(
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

pub(super) fn place_is_preempt_value<'tcx>(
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

pub(super) fn operand_is_preempt_guard_free<'tcx>(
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

pub(super) fn operand_is_preempt_value<'tcx>(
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

pub(super) fn operand_needs_drop<'tcx>(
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

struct HazardConstantScan<'tcx> {
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    found: bool,
}

impl<'tcx> Visitor<'tcx> for HazardConstantScan<'tcx> {
    fn visit_const_operand(&mut self, constant: &ConstOperand<'tcx>, location: Location) {
        let ty = constant.const_.ty();
        let static_reference = super::domains::constant_has_global_static(self.tcx, constant)
            || constant_global_static_target(self.tcx, constant)
            .is_some_and(|(def_id, _)| {
                matches!(self.tcx.def_kind(def_id), rustc_hir::def::DefKind::Static { .. })
            }) || matches!(constant.const_, Const::Unevaluated(value, _) if matches!(
                self.tcx.def_kind(value.def), rustc_hir::def::DefKind::Static { .. }
            ));
        let tls_reference =
            super::domains::constant_is_thread_local_static(self.tcx, self.env, constant);
        let non_guard_free_zst = !ty.is_preempt_guard_free(self.tcx, self.env)
            && self.tcx.layout_of(self.env.as_query_input(ty)).is_ok_and(|layout| layout.is_zst());
        self.found |= static_reference || tls_reference || non_guard_free_zst;
        self.super_const_operand(constant, location);
    }
}

pub(super) fn try_fast_path_summary<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
) -> Option<PreemptSummary> {
    let return_ty = body.return_ty();
    if !return_ty.is_trivially_preempt_value()
        || matches!(return_ty.kind(), ty::Ref(..) | ty::RawPtr(..))
        || matches!(
            tcx.def_kind(body.source.def_id()),
            rustc_hir::def::DefKind::Closure | rustc_hir::def::DefKind::SyntheticCoroutineBody
        )
        || preempt_root_kind(tcx, instance.def_id()).is_some()
        || matches!(
            instance.def,
            ty::InstanceKind::Shim(ty::ShimKind::Reify(
                _,
                Some(ty::ReifyReason::PreemptIndirect { .. })
            ))
        )
        || rustc_middle::middle::preempt::is_preempt_runtime_attr(tcx, body.source.def_id())
        || rustc_middle::middle::preempt::is_preempt_boundary_attr(tcx, body.source.def_id())
        || has_preempt_uninstrumented_attr(tcx, body.source.def_id())
    {
        return None;
    }
    let returns_addr_int = matches!(
        return_ty.kind(),
        ty::Uint(ty::UintTy::Usize | ty::UintTy::U64)
            | ty::Int(ty::IntTy::Isize | ty::IntTy::I64)
    );
    if returns_addr_int
        && body.args_iter().any(|local| {
            matches!(
                body.local_decls[local].ty.kind(),
                ty::Uint(ty::UintTy::Usize | ty::UintTy::U64)
                    | ty::Int(ty::IntTy::Isize | ty::IntTy::I64)
            )
        })
    {
        return None;
    }

    let env = TypingEnv::fully_monomorphized();
    let instance_ty = instance.ty(tcx, env);
    let rustic_abi = match instance_ty.kind() {
        ty::FnDef(..) | ty::FnPtr(..) => instance_ty.fn_sig_abi(tcx).is_rustic_abi(),
        _ => true,
    };
    for local in body.args_iter() {
        let ty = body.local_decls[local].ty;
        if (!rustic_abi && matches!(ty.kind(), ty::RawPtr(..)))
            || !ty.is_preempt_guard_free(tcx, env)
            || ty_is_std_thread_id(tcx, ty)
        {
            return None;
        }
    }
    for decl in body.local_decls.iter() {
        if matches!(
            &decl.local_info,
            ClearCrossCrate::Set(info) if matches!(**info, LocalInfo::StaticRef { .. })
        ) {
            return None;
        }
    }

    let mut constants = HazardConstantScan { tcx, env, found: false };
    let mut has_loop_or_opaque_call = super::obligations::cfg_has_backedge(body);
    for (bb, block) in body.basic_blocks.iter_enumerated() {
        for (stmt_idx, statement) in block.statements.iter().enumerate() {
            if let StatementKind::Assign(assign) = &statement.kind {
                let (dst, rvalue) = &**assign;
                if body.arg_count >= 2
                    && dst.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref))
                    && !dst.ty(body, tcx).ty.is_trivially_preempt_value()
                    && rvalue_has_nonconstant_place(rvalue)
                    && (ty_is_mut_outparam_carrier(tcx, body.local_decls[dst.local].ty)
                        || rvalue_has_flow_carrying_place(tcx, env, body, rvalue))
                {
                    return None;
                }
                match rvalue {
                    Rvalue::ThreadLocalRef(_) => return None,
                    Rvalue::Cast(CastKind::PointerExposeProvenance, operand, target_ty) => {
                        let source_ty = operand.ty(&body.local_decls, tcx);
                        let pointer_exposure = matches!(source_ty.kind(), ty::Ref(..) | ty::RawPtr(..))
                            && matches!(target_ty.kind(), ty::Int(_) | ty::Uint(_));
                        let safe_addr = pointer_exposure
                            && dst.projection.is_empty()
                            && is_non_escaping_null_or_align_check(body, bb, stmt_idx, *dst);
                        if !safe_addr {
                            return None;
                        }
                    }
                    Rvalue::Cast(CastKind::PointerWithExposedProvenance, _, _) => {
                        return None;
                    }
                    Rvalue::Cast(CastKind::Transmute, _, _) => {
                        let safe_addr = dst.projection.is_empty()
                            && is_non_escaping_null_or_align_check(body, bb, stmt_idx, *dst);
                        if !safe_addr {
                            return None;
                        }
                    }
                    Rvalue::Aggregate(kind, _) => {
                        let dst_ty = dst.ty(body, tcx).ty;
                        if let AggregateKind::Adt(def_id, ..) = **kind {
                            let adt = tcx.adt_def(def_id);
                            if adt.is_union()
                                || tcx.is_lang_item(def_id, rustc_attr_ir::LangItem::ManuallyDrop)
                                || !dst_ty.is_preempt_guard_free(tcx, env)
                            {
                                return None;
                            }
                        }
                    }
                    Rvalue::Use(..)
                    | Rvalue::Repeat(..)
                    | Rvalue::Ref(..)
                    | Rvalue::RawPtr(..)
                    | Rvalue::Cast(..)
                    | Rvalue::BinaryOp(..)
                    | Rvalue::UnaryOp(..)
                    | Rvalue::Discriminant(..)
                    | Rvalue::CopyForDeref(..)
                    | Rvalue::WrapUnsafeBinder(..)
                    | Rvalue::Reborrow(..) => {}
                }
            }
            constants.visit_statement(statement, Location { block: bb, statement_index: stmt_idx });
        }
        constants.visit_terminator(
            &block.terminator,
            Location { block: bb, statement_index: block.statements.len() },
        );
        if constants.found {
            return None;
        }
        match &block.terminator.kind {
            TerminatorKind::InlineAsm { .. } | TerminatorKind::TailCall { .. } => return None,
            TerminatorKind::Drop { place, .. } if !block.is_cleanup => {
                let drop_ty = place.ty(body, tcx).ty;
                if drop_ty.needs_drop(tcx, env) {
                    let drop_instance = Instance::resolve_drop_glue(tcx, drop_ty);
                    let Some(drop_summary) = summaries.get(&drop_instance).copied() else {
                        return None;
                    };
                    if drop_summary.body_effect != BodyEffect::Preemptible
                        || drop_summary.flags.contains(SummaryFlags::HAS_UNACQUIRED_RELEASE)
                    {
                        return None;
                    }
                    if drop_summary.flags.contains(SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL) {
                        has_loop_or_opaque_call = true;
                    }
                }
            }
            TerminatorKind::Call { func, args, destination, target, .. } => {
                let func_ty = func.ty(&body.local_decls, tcx);
                let ty::FnDef(def_id, _) = func_ty.kind() else {
                    return None;
                };
                let Some(callee) = args_instance(tcx, body, func) else {
                    return None;
                };
                if matches!(callee.def, ty::InstanceKind::Virtual(..)) {
                    return None;
                }
                if tcx.is_foreign_item(def_id)
                    || !func_ty.fn_sig_abi(tcx).is_rustic_abi()
                    || preempt_root_kind(tcx, def_id).is_some()
                    || def_id_is_ptr_addr(tcx, def_id)
                    || tcx.is_diagnostic_item(sym::mem_forget, def_id)
                    || call_atomic_ordering_flags(tcx, body, def_id, args).is_some()
                    || !destination.ty(body, tcx).ty.is_preempt_guard_free(tcx, env)
                    || matches!(
                        destination.ty(body, tcx).ty.kind(),
                        ty::Adt(adt, _) if tcx.is_lang_item(adt.did(), rustc_attr_ir::LangItem::ManuallyDrop)
                    )
                    || args.first().is_some_and(|arg| {
                        matches!(
                            arg.node.ty(&body.local_decls, tcx).kind(),
                            ty::Ref(_, inner, ty::Mutability::Mut)
                            | ty::RawPtr(inner, ty::Mutability::Mut)
                                if matches!(inner.kind(), ty::Adt(adt, _) if tcx.is_lang_item(adt.did(), rustc_attr_ir::LangItem::ManuallyDrop))
                        )
                    })
                {
                    return None;
                }
                let callee_summary = summaries
                    .get(&callee)
                    .copied()
                    .or_else(|| (!def_id.is_local()).then(|| tcx.preempt_export_summary(def_id)));
                let Some(summary) = callee_summary else { return None };
                let unsafe_flags = SummaryFlags::RETURNS_UNKNOWN_RAW
                    .union(SummaryFlags::RETURNS_TLS_VALUE)
                    .union(SummaryFlags::HAS_UNRELEASED_ACQUIRE)
                    .union(SummaryFlags::HAS_UNACQUIRED_RELEASE)
                    .union(SummaryFlags::EXPOSES_ARG_ADDR)
                    .union(SummaryFlags::RETURNS_ARG_ADDR)
                    .union(SummaryFlags::ESCAPES_ARG_TO_GLOBAL)
                    .union(SummaryFlags::STORES_ARG_TO_UPVAR);
                if summary.body_effect != BodyEffect::Preemptible
                    || summary.has_any_return_obligation()
                    || summary.flags.intersects(unsafe_flags)
                    || summary.unknown_raw_args_mask != 0
                    || summary.arg_to_arg_matrix != 0
                    || super::intrinsics::ptr_copy_transfer(tcx, def_id).is_some()
                {
                    return None;
                }
                let noinline = matches!(
                    tcx.def_kind(def_id),
                    rustc_hir::def::DefKind::Fn
                        | rustc_hir::def::DefKind::AssocFn
                        | rustc_hir::def::DefKind::Closure
                        | rustc_hir::def::DefKind::SyntheticCoroutineBody
                ) && matches!(tcx.codegen_fn_attrs(def_id).inline, InlineAttr::Never);
                if target.is_some()
                    && !noinline
                    && (summary.flags.contains(SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL)
                        || summary.body_effect == BodyEffect::RequiresCallerDeferral)
                {
                    has_loop_or_opaque_call = true;
                }
            }
            _ => {}
        }
    }
    let mut summary = PreemptSummary::preemptible();
    if has_loop_or_opaque_call {
        summary.flags.insert(SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL);
    }
    Some(summary)
}

pub(super) struct FlowFacts {
    pub(super) block_origin_out: IndexVec<BasicBlock, Vec<(Local, PointerOrigin)>>,
    pub(super) block_guard_out: IndexVec<BasicBlock, Vec<Local>>,
    pub(super) block_guard_fields_out: IndexVec<BasicBlock, Vec<(Local, u64)>>,
    pub(super) block_obligation_in: IndexVec<BasicBlock, Vec<Local>>,
    pub(super) block_obligation_out: IndexVec<BasicBlock, Vec<Local>>,
    pub(super) block_obligation_defined: IndexVec<BasicBlock, Vec<Local>>,
    pub(super) any_obligation: bool,
}

impl FlowFacts {
    fn new(block_count: usize) -> Self {
        Self {
            block_origin_out: IndexVec::from_fn_n(|_| Vec::new(), block_count),
            block_guard_out: IndexVec::from_fn_n(|_| Vec::new(), block_count),
            block_guard_fields_out: IndexVec::from_fn_n(|_| Vec::new(), block_count),
            block_obligation_in: IndexVec::from_fn_n(|_| Vec::new(), block_count),
            block_obligation_out: IndexVec::from_fn_n(|_| Vec::new(), block_count),
            block_obligation_defined: IndexVec::from_fn_n(|_| Vec::new(), block_count),
            any_obligation: false,
        }
    }

    pub(super) fn block_has_guard_out(&self, bb: BasicBlock, local: Local) -> bool {
        self.block_guard_out[bb].contains(&local)
            || self.block_guard_fields_out[bb].iter().any(|&(l, mask)| l == local && mask != 0)
    }
}

#[inline]
fn is_local_obligation_active(
    origins: &IndexVec<Local, PointerOrigin>,
    guards: &DenseBitSet<Local>,
    fields: &IndexVec<Local, u64>,
    local: Local,
) -> bool {
    origins[local] == PointerOrigin::Tls || guards.contains(local) || fields[local] != 0
}

fn collect_active_obligations(
    tls_origins: &DenseBitSet<Local>,
    guards: &DenseBitSet<Local>,
    dirty_fields: &DenseBitSet<Local>,
    active_scratch: &mut DenseBitSet<Local>,
    out: &mut Vec<Local>,
) {
    active_scratch.clear();
    active_scratch.union(tls_origins);
    active_scratch.union(guards);
    active_scratch.union(dirty_fields);
    out.clear();
    out.extend(active_scratch.iter());
}

fn push_unique_local(vec: &mut Vec<Local>, local: Local) {
    if !vec.contains(&local) {
        vec.push(local);
    }
}

pub(super) fn propagate_body_fixed_point<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    analysis: &mut AnalysisState<'tcx>,
) {
    let local_count = body.local_decls.len();
    let blocks = body.basic_blocks.len();
    let mut flow = analysis.flow.take().unwrap_or_else(|| FlowFacts::new(blocks));
    let rpo: Vec<_> = body.basic_blocks.reverse_postorder().iter().copied().collect();
    let predecessors = body.basic_blocks.predecessors();

    let mut origin_scratch = IndexVec::from_elem_n(PointerOrigin::SafePrivate, local_count);
    let mut guard_scratch = DenseBitSet::new_empty(local_count);
    let mut fields_scratch = IndexVec::from_elem_n(0u64, local_count);
    let mut dirty_origins_scratch = DenseBitSet::new_empty(local_count);
    let mut tls_origins_scratch = DenseBitSet::new_empty(local_count);
    let mut dirty_fields_scratch = DenseBitSet::new_empty(local_count);
    let mut active_scratch = DenseBitSet::new_empty(local_count);
    let mut initial_dirty_origins = DenseBitSet::new_empty(local_count);
    let mut initial_dirty_fields = DenseBitSet::new_empty(local_count);
    for local in analysis.initial_origin.indices() {
        if analysis.initial_origin[local] != PointerOrigin::SafePrivate {
            initial_dirty_origins.insert(local);
        }
        if analysis.initial_guard_fields[local] != 0 {
            initial_dirty_fields.insert(local);
        }
    }
    let mut before_term_obligations = Vec::new();
    let mut after_term_obligations = Vec::new();
    let mut sparse_origin = Vec::new();
    let mut sparse_guard = Vec::new();
    let mut sparse_fields = Vec::new();

    let mut converged = false;
    for _ in 0..16 {
        let mut meta_changed = false;
        let mut flow_changed = false;
        for &bb in &rpo {
            let block = &body.basic_blocks[bb];
            if block.is_cleanup {
                continue;
            }

            if bb == START_BLOCK {
                while let Some(local) = dirty_origins_scratch.iter().next() {
                    clear_origin(
                        &mut origin_scratch,
                        &mut dirty_origins_scratch,
                        &mut tls_origins_scratch,
                        local,
                    );
                }
                dirty_origins_scratch.clear();
                tls_origins_scratch.clear();
                for local in initial_dirty_origins.iter() {
                    set_origin(
                        &mut origin_scratch,
                        &mut dirty_origins_scratch,
                        &mut tls_origins_scratch,
                        local,
                        analysis.initial_origin[local],
                    );
                }
                guard_scratch.clone_from(&analysis.initial_guard);
                while let Some(local) = dirty_fields_scratch.iter().next() {
                    set_guard_fields(&mut fields_scratch, &mut dirty_fields_scratch, local, 0);
                }
                for local in initial_dirty_fields.iter() {
                    set_guard_fields(
                        &mut fields_scratch,
                        &mut dirty_fields_scratch,
                        local,
                        analysis.initial_guard_fields[local],
                    );
                }
            } else {
                while let Some(local) = dirty_origins_scratch.iter().next() {
                    clear_origin(
                        &mut origin_scratch,
                        &mut dirty_origins_scratch,
                        &mut tls_origins_scratch,
                        local,
                    );
                }
                guard_scratch.clear();
                while let Some(local) = dirty_fields_scratch.iter().next() {
                    set_guard_fields(&mut fields_scratch, &mut dirty_fields_scratch, local, 0);
                }
            }
            for &pred in &predecessors[bb] {
                if body.basic_blocks[pred].is_cleanup {
                    continue;
                }
                for &(local, origin) in &flow.block_origin_out[pred] {
                    set_origin(
                        &mut origin_scratch,
                        &mut dirty_origins_scratch,
                        &mut tls_origins_scratch,
                        local,
                        origin,
                    );
                }
                for &local in &flow.block_guard_out[pred] {
                    guard_scratch.insert(local);
                }
                for &(local, mask) in &flow.block_guard_fields_out[pred] {
                    let merged_mask = fields_scratch[local] | mask;
                    set_guard_fields(
                        &mut fields_scratch,
                        &mut dirty_fields_scratch,
                        local,
                        merged_mask,
                    );
                }
            }

            std::mem::swap(&mut analysis.domains.ptr_origin, &mut origin_scratch);
            std::mem::swap(&mut analysis.domains.guard_owned, &mut guard_scratch);
            std::mem::swap(&mut analysis.current_guard_fields, &mut fields_scratch);
            std::mem::swap(&mut analysis.dirty_origins, &mut dirty_origins_scratch);
            std::mem::swap(&mut analysis.tls_origins, &mut tls_origins_scratch);
            std::mem::swap(&mut analysis.dirty_fields, &mut dirty_fields_scratch);

            flow.block_obligation_defined[bb].clear();
            collect_active_obligations(
                &analysis.tls_origins,
                &analysis.domains.guard_owned,
                &analysis.dirty_fields,
                &mut active_scratch,
                &mut flow.block_obligation_in[bb],
            );

            for (stmt_idx, statement) in block.statements.iter().enumerate() {
                match &statement.kind {
                    StatementKind::Assign(assign) => {
                        let (dst, rvalue) = &**assign;
                        let was_active = is_local_obligation_active(
                            &analysis.domains.ptr_origin,
                            &analysis.domains.guard_owned,
                            &analysis.current_guard_fields,
                            dst.local,
                        );
                        meta_changed |= transfer_assignment(
                            tcx,
                            env,
                            instance,
                            body,
                            bb,
                            stmt_idx,
                            statement.source_info.span,
                            *dst,
                            rvalue,
                            summaries,
                            analysis,
                        );
                        let now_active = is_local_obligation_active(
                            &analysis.domains.ptr_origin,
                            &analysis.domains.guard_owned,
                            &analysis.current_guard_fields,
                            dst.local,
                        );
                        if now_active && (dst.projection.is_empty() || !was_active) {
                            push_unique_local(&mut flow.block_obligation_defined[bb], dst.local);
                        }
                    }
                    StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(copy)) => {
                        let dst_local = copy.dst.place().map(|place| place.local);
                        let was_active = dst_local.is_some_and(|local| {
                            is_local_obligation_active(
                                &analysis.domains.ptr_origin,
                                &analysis.domains.guard_owned,
                                &analysis.current_guard_fields,
                                local,
                            )
                        });
                        meta_changed |= transfer_copy_nonoverlapping(
                            tcx, env, instance, body, copy, summaries, analysis,
                        );
                        if let Some(local) = dst_local
                            && !was_active
                            && is_local_obligation_active(
                                &analysis.domains.ptr_origin,
                                &analysis.domains.guard_owned,
                                &analysis.current_guard_fields,
                                local,
                            )
                        {
                            push_unique_local(&mut flow.block_obligation_defined[bb], local);
                        }
                    }
                    StatementKind::StorageDead(local) | StatementKind::StorageLive(local) => {
                        clear_origin(
                            &mut analysis.domains.ptr_origin,
                            &mut analysis.dirty_origins,
                            &mut analysis.tls_origins,
                            *local,
                        );
                        analysis.domains.guard_owned.remove(*local);
                        set_guard_fields(
                            &mut analysis.current_guard_fields,
                            &mut analysis.dirty_fields,
                            *local,
                            0,
                        );
                    }
                    _ => {}
                }
            }

            collect_active_obligations(
                &analysis.tls_origins,
                &analysis.domains.guard_owned,
                &analysis.dirty_fields,
                &mut active_scratch,
                &mut before_term_obligations,
            );
            meta_changed |= transfer_terminator(tcx, env, instance, body, bb, block, summaries, analysis);
            collect_active_obligations(
                &analysis.tls_origins,
                &analysis.domains.guard_owned,
                &analysis.dirty_fields,
                &mut active_scratch,
                &mut after_term_obligations,
            );
            for &local in &after_term_obligations {
                if !before_term_obligations.contains(&local) {
                    push_unique_local(&mut flow.block_obligation_defined[bb], local);
                }
            }
            if let TerminatorKind::Call { destination, .. } = &block.terminator.kind
                && after_term_obligations.contains(&destination.local)
            {
                push_unique_local(&mut flow.block_obligation_defined[bb], destination.local);
            }
            if let TerminatorKind::Drop { place, .. } = &block.terminator.kind {
                if place.projection.is_empty() {
                    analysis.domains.guard_owned.remove(place.local);
                    clear_origin(
                        &mut analysis.domains.ptr_origin,
                        &mut analysis.dirty_origins,
                        &mut analysis.tls_origins,
                        place.local,
                    );
                    set_guard_fields(
                        &mut analysis.current_guard_fields,
                        &mut analysis.dirty_fields,
                        place.local,
                        0,
                    );
                } else if let Some(field) = exact_top_level_field(body, *place)
                    && field < 63
                {
                    clear_guard_field(
                        tcx,
                        env,
                        instance,
                        body,
                        place.local,
                        field,
                        summaries,
                        &mut analysis.current_guard_fields,
                        &mut analysis.dirty_fields,
                        &mut analysis.domains.guard_owned,
                        &mut analysis.domains.ptr_origin,
                        &mut analysis.dirty_origins,
                        &mut analysis.tls_origins,
                        DropReleaseCache::new(&analysis.drop_release_cache),
                    );
                }
            }

            collect_active_obligations(
                &analysis.tls_origins,
                &analysis.domains.guard_owned,
                &analysis.dirty_fields,
                &mut active_scratch,
                &mut flow.block_obligation_out[bb],
            );

            sparse_origin.clear();
            for local in analysis.dirty_origins.iter() {
                sparse_origin.push((local, analysis.domains.ptr_origin[local]));
            }
            sparse_guard.clear();
            for local in analysis.domains.guard_owned.iter() {
                sparse_guard.push(local);
            }
            sparse_fields.clear();
            for local in analysis.dirty_fields.iter() {
                sparse_fields.push((local, analysis.current_guard_fields[local]));
            }

            if flow.block_origin_out[bb] != sparse_origin
                || flow.block_guard_out[bb] != sparse_guard
                || flow.block_guard_fields_out[bb] != sparse_fields
            {
                flow.block_origin_out[bb].clone_from(&sparse_origin);
                flow.block_guard_out[bb].clone_from(&sparse_guard);
                flow.block_guard_fields_out[bb].clone_from(&sparse_fields);
                flow_changed = true;
            }

            std::mem::swap(&mut analysis.domains.ptr_origin, &mut origin_scratch);
            std::mem::swap(&mut analysis.domains.guard_owned, &mut guard_scratch);
            std::mem::swap(&mut analysis.current_guard_fields, &mut fields_scratch);
            std::mem::swap(&mut analysis.dirty_origins, &mut dirty_origins_scratch);
            std::mem::swap(&mut analysis.tls_origins, &mut tls_origins_scratch);
            std::mem::swap(&mut analysis.dirty_fields, &mut dirty_fields_scratch);
        }
        if !meta_changed && (!flow_changed || !analysis.has_backedge) {
            converged = true;
            break;
        }
    }

    if !converged {
        while let Some(local) = dirty_origins_scratch.iter().next() {
            clear_origin(
                &mut origin_scratch,
                &mut dirty_origins_scratch,
                &mut tls_origins_scratch,
                local,
            );
        }
        for local in initial_dirty_origins.iter() {
            set_origin(
                &mut origin_scratch,
                &mut dirty_origins_scratch,
                &mut tls_origins_scratch,
                local,
                analysis.initial_origin[local],
            );
        }
        guard_scratch.clone_from(&analysis.initial_guard);
        while let Some(local) = dirty_fields_scratch.iter().next() {
            set_guard_fields(&mut fields_scratch, &mut dirty_fields_scratch, local, 0);
        }
        for local in initial_dirty_fields.iter() {
            set_guard_fields(
                &mut fields_scratch,
                &mut dirty_fields_scratch,
                local,
                analysis.initial_guard_fields[local],
            );
        }
        for &bb in &rpo {
            if body.basic_blocks[bb].is_cleanup {
                continue;
            }
            for &(local, origin) in &flow.block_origin_out[bb] {
                set_origin(
                    &mut origin_scratch,
                    &mut dirty_origins_scratch,
                    &mut tls_origins_scratch,
                    local,
                    origin,
                );
            }
            for &local in &flow.block_guard_out[bb] {
                guard_scratch.insert(local);
            }
            for &(local, mask) in &flow.block_guard_fields_out[bb] {
                let merged_mask = fields_scratch[local] | mask;
                set_guard_fields(
                    &mut fields_scratch,
                    &mut dirty_fields_scratch,
                    local,
                    merged_mask,
                );
            }
        }
        sparse_origin.clear();
        for local in dirty_origins_scratch.iter() {
            sparse_origin.push((local, origin_scratch[local]));
        }
        sparse_guard.clear();
        for local in guard_scratch.iter() {
            sparse_guard.push(local);
        }
        sparse_fields.clear();
        for local in dirty_fields_scratch.iter() {
            sparse_fields.push((local, fields_scratch[local]));
        }
        collect_active_obligations(
            &tls_origins_scratch,
            &guard_scratch,
            &dirty_fields_scratch,
            &mut active_scratch,
            &mut after_term_obligations,
        );
        for &bb in &rpo {
            if body.basic_blocks[bb].is_cleanup {
                continue;
            }
            flow.block_origin_out[bb].clone_from(&sparse_origin);
            flow.block_guard_out[bb].clone_from(&sparse_guard);
            flow.block_guard_fields_out[bb].clone_from(&sparse_fields);
            flow.block_obligation_in[bb].clone_from(&after_term_obligations);
            flow.block_obligation_out[bb].clone_from(&after_term_obligations);
            flow.block_obligation_defined[bb].clone_from(&after_term_obligations);
        }
    }

    flow.any_obligation = false;
    clear_origin(
        &mut analysis.domains.ptr_origin,
        &mut analysis.dirty_origins,
        &mut analysis.tls_origins,
        RETURN_PLACE,
    );
    analysis.domains.guard_owned.remove(RETURN_PLACE);
    for &bb in &rpo {
        if body.basic_blocks[bb].is_cleanup {
            continue;
        }
        if !flow.block_obligation_in[bb].is_empty()
            || !flow.block_obligation_out[bb].is_empty()
            || !flow.block_obligation_defined[bb].is_empty()
        {
            flow.any_obligation = true;
        }
        if matches!(
            body.basic_blocks[bb].terminator.kind,
            TerminatorKind::Return | TerminatorKind::TailCall { .. }
        ) {
            if let Some(&(_, origin)) =
                flow.block_origin_out[bb].iter().find(|&&(local, _)| local == RETURN_PLACE)
            {
                set_origin(
                    &mut analysis.domains.ptr_origin,
                    &mut analysis.dirty_origins,
                    &mut analysis.tls_origins,
                    RETURN_PLACE,
                    origin,
                );
            }
            if flow.block_has_guard_out(bb, RETURN_PLACE) {
                analysis.domains.guard_owned.insert(RETURN_PLACE);
            }
        }
    }
    analysis.flow = Some(flow);
}

const ALL_FIELDS: u64 = u64::MAX;

#[inline]
fn top_level_field(body: &Body<'_>, place: Place<'_>) -> Option<usize> {
    if matches!(body.local_decls[place.local].ty.kind(), ty::Ref(..)) {
        match place.projection.as_slice() {
            [ProjectionElem::Deref, ProjectionElem::Field(field, _), ..] => Some(field.index()),
            _ => None,
        }
    } else {
        match place.projection.as_slice() {
            [ProjectionElem::Field(field, _), ..] => Some(field.index()),
            _ => None,
        }
    }
}

#[inline]
fn exact_top_level_field(body: &Body<'_>, place: Place<'_>) -> Option<usize> {
    if matches!(body.local_decls[place.local].ty.kind(), ty::Ref(..)) {
        match place.projection.as_slice() {
            [ProjectionElem::Deref, ProjectionElem::Field(field, _)] => Some(field.index()),
            _ => None,
        }
    } else {
        match place.projection.as_slice() {
            [ProjectionElem::Field(field, _)] => Some(field.index()),
            _ => None,
        }
    }
}

fn clear_guard_field<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
    local: Local,
    field: usize,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    fields: &mut IndexVec<Local, u64>,
    dirty_fields: &mut DenseBitSet<Local>,
    guard_owned: &mut DenseBitSet<Local>,
    origins: &mut IndexVec<Local, PointerOrigin>,
    dirty_origins: &mut DenseBitSet<Local>,
    tls_origins: &mut DenseBitSet<Local>,
    analysis: DropReleaseCache<'_, 'tcx>,
) {
    let has_tls_origin = origins[local] == PointerOrigin::Tls;
    let current_fields = fields[local];
    let remaining = if current_fields == ALL_FIELDS
        || (current_fields == 0 && guard_owned.contains(local))
    {
        let container_ty = body.local_decls[local].ty.peel_refs();
        let check_siblings = |siblings: &mut dyn Iterator<Item = Option<Ty<'tcx>>>| {
            let mut remaining = 0u64;
            for (idx, sibling_ty) in siblings.enumerate() {
                if idx == field {
                    continue;
                }
                let Some(sibling_ty) = sibling_ty else {
                    remaining = ALL_FIELDS;
                    break;
                };
                let sibling_clean = sibling_ty.is_preempt_guard_free(tcx, env)
                    && (!has_tls_origin || sibling_ty.is_preempt_value(tcx, env))
                    && !analysis.drop_ty_has_unacquired_release(
                        tcx, env, sibling_ty, instance, summaries,
                    );
                if !sibling_clean {
                    if idx >= 63 {
                        remaining = ALL_FIELDS;
                        break;
                    }
                    remaining |= 1u64 << idx;
                }
            }
            remaining
        };
        match container_ty.kind() {
            ty::Adt(adt, args) if adt.is_struct() => {
                let mut iter = adt
                    .non_enum_variant()
                    .fields
                    .iter()
                    .map(|sibling| tcx.try_normalize_erasing_regions(env, sibling.ty(tcx, args)).ok());
                check_siblings(&mut iter)
            }
            ty::Tuple(elems) => {
                let mut iter = elems.iter().map(Some);
                check_siblings(&mut iter)
            }
            _ => current_fields,
        }
    } else {
        current_fields & !(1u64 << field)
    };
    set_guard_fields(fields, dirty_fields, local, remaining);
    if remaining == 0 {
        guard_owned.remove(local);
        clear_origin(origins, dirty_origins, tls_origins, local);
    }
}

fn flow_place_has_guard<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
    place: Place<'tcx>,
    fields: &IndexVec<Local, u64>,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    state: &AbstractState,
    analysis: &DropReleaseCache<'_, 'tcx>,
) -> bool {
    if !state.place_has_guard(tcx, env, body, place) {
        return false;
    }
    if place.projection.is_empty() {
        return true;
    }
    let Some(field) = top_level_field(body, place) else {
        return true;
    };
    let mask = fields[place.local];
    if mask == ALL_FIELDS || field >= 63 || mask & (1u64 << field) != 0 {
        return true;
    }
    let projected_ty = place.ty(body, tcx).ty;
    !(projected_ty.is_preempt_guard_free(tcx, env)
        && !analysis.drop_ty_has_unacquired_release(tcx, env, projected_ty, instance, summaries))
}

fn flow_place_origin(
    body: &Body<'_>,
    place: Place<'_>,
    fields: &IndexVec<Local, u64>,
    state: &AbstractState,
) -> PointerOrigin {
    let origin = state.ptr_origin[place.local];
    if place.projection.is_empty() || origin != PointerOrigin::Tls {
        return origin;
    }
    let Some(field) = top_level_field(body, place) else {
        return origin;
    };
    let mask = fields[place.local];
    if mask == ALL_FIELDS || field >= 63 || mask & (1u64 << field) != 0 {
        return origin;
    }
    PointerOrigin::SafePrivate
}

fn flow_operand_origin<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    operand: &Operand<'tcx>,
    fields: &IndexVec<Local, u64>,
    state: &AbstractState,
) -> PointerOrigin {
    operand.place().map_or_else(
        || state.operand_origin(tcx, env, operand),
        |place| flow_place_origin(body, place, fields, state),
    )
}

fn flow_operand_origin_deref<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    operand: &Operand<'tcx>,
    fields: &IndexVec<Local, u64>,
    state: &AbstractState,
) -> PointerOrigin {
    let mut origin = flow_operand_origin(tcx, env, body, operand, fields, state);
    if let Some(place) = operand.place()
        && (place.projection.is_empty() || origin != PointerOrigin::SafePrivate)
    {
        state.mut_ref_targets[place.local]
            .for_each(|target| origin = origin.max(state.ptr_origin[target]));
    }
    origin
}

fn flow_operand_has_guard<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
    operand: &Operand<'tcx>,
    fields: &IndexVec<Local, u64>,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    state: &AbstractState,
    analysis: &DropReleaseCache<'_, 'tcx>,
) -> bool {
    if let Some(place) = operand.place() {
        flow_place_has_guard(tcx, env, instance, body, place, fields, summaries, state, analysis)
    } else {
        state.operand_has_guard(tcx, env, body, operand)
    }
}

fn flow_rvalue_has_guard<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
    value: &Rvalue<'tcx>,
    fields: &IndexVec<Local, u64>,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    state: &AbstractState,
    analysis: &DropReleaseCache<'_, 'tcx>,
) -> bool {
    let operand_has = |operand: &Operand<'tcx>| {
        flow_operand_has_guard(tcx, env, instance, body, operand, fields, summaries, state, analysis)
    };
    match value {
        Rvalue::Use(operand, _)
        | Rvalue::Cast(_, operand, _)
        | Rvalue::Repeat(operand, _)
        | Rvalue::WrapUnsafeBinder(operand, _) => operand_has(operand),
        Rvalue::Aggregate(_, operands) => operands.iter().any(operand_has),
        Rvalue::Ref(_, _, place)
        | Rvalue::RawPtr(_, place)
        | Rvalue::Reborrow(_, _, place)
        | Rvalue::CopyForDeref(place) => {
            flow_place_has_guard(tcx, env, instance, body, *place, fields, summaries, state, analysis)
        }
        Rvalue::ThreadLocalRef(_)
        | Rvalue::BinaryOp(..)
        | Rvalue::UnaryOp(..)
        | Rvalue::Discriminant(..) => false,
    }
}

fn flow_rvalue_origin<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    value: &Rvalue<'tcx>,
    fields: &IndexVec<Local, u64>,
    state: &AbstractState,
) -> PointerOrigin {
    let operand_origin = |operand: &Operand<'tcx>| {
        operand.place().map_or_else(
            || state.operand_origin(tcx, env, operand),
            |place| flow_place_origin(body, place, fields, state),
        )
    };
    match value {
        Rvalue::Use(operand, _) => operand_origin(operand),
        Rvalue::Cast(kind, operand, dst) => match kind {
            CastKind::PointerCoercion(..)
            | CastKind::PtrToPtr
            | CastKind::PointerExposeProvenance
            | CastKind::FnPtrToPtr
            | CastKind::BoxDerefTransmute => operand_origin(operand),
            CastKind::Transmute => {
                let origin = operand_origin(operand);
                let src = operand.ty(&body.local_decls, tcx);
                let src_is_pointer_like = ptr_like_pointee(tcx, src, 0).is_some()
                    || matches!(src.kind(), ty::FnPtr(..));
                if ty_contains_fn_ptr(tcx, *dst) && !src_is_pointer_like {
                    origin.max(PointerOrigin::UnknownRaw)
                } else {
                    origin
                }
            }
            CastKind::PointerWithExposedProvenance => {
                let small_integer = matches!(
                    operand,
                    Operand::Constant(constant)
                        if matches!(
                            constant.const_,
                            Const::Val(
                                ConstValue::Scalar(rustc_middle::mir::interpret::Scalar::Int(int)),
                                _
                            ) if int.to_bits_unchecked() <= 4096
                        )
                );
                if small_integer && !ty_contains_fn_ptr(tcx, *dst) {
                    operand_origin(operand)
                } else {
                    operand_origin(operand).max(PointerOrigin::UnknownRaw)
                }
            }
            CastKind::IntToInt
            | CastKind::FloatToInt
            | CastKind::FloatToFloat
            | CastKind::IntToFloat
            | CastKind::Subtype => PointerOrigin::SafePrivate,
        },
        Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place) => {
            let base = flow_place_origin(body, *place, fields, state);
            if base >= PointerOrigin::UnknownRaw {
                return base;
            }
            if matches!(value, Rvalue::RawPtr(..))
                && state.global_static_locals.contains(place.local)
                && !place.ty(body, tcx).ty.peel_refs().is_freeze(tcx, env)
            {
                PointerOrigin::UnknownRaw
            } else {
                PointerOrigin::SafePrivate
            }
        }
        Rvalue::Reborrow(_, _, place) | Rvalue::CopyForDeref(place) => {
            flow_place_origin(body, *place, fields, state)
        }
        Rvalue::ThreadLocalRef(_) => PointerOrigin::Tls,
        Rvalue::Repeat(operand, _) | Rvalue::WrapUnsafeBinder(operand, _) => {
            operand_origin(operand)
        }
        Rvalue::Aggregate(_, operands) => operands
            .iter()
            .fold(PointerOrigin::SafePrivate, |origin, operand| {
                origin.max(operand_origin(operand))
            }),
        Rvalue::BinaryOp(_, operands) => {
            operand_origin(&operands.0).max(operand_origin(&operands.1))
        }
        Rvalue::UnaryOp(..) | Rvalue::Discriminant(..) => PointerOrigin::SafePrivate,
    }
}

fn flow_rvalue_field_mask<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
    value: &Rvalue<'tcx>,
    fields: &IndexVec<Local, u64>,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    state: &AbstractState,
    analysis: &DropReleaseCache<'_, 'tcx>,
) -> u64 {
    if let Rvalue::Use(operand, _) | Rvalue::Cast(_, operand, _) = value
        && let Some(place) = operand.place()
        && place.projection.is_empty()
    {
        let mask = fields[place.local];
        return if mask == 0 { ALL_FIELDS } else { mask };
    }
    if let Rvalue::Aggregate(_, operands) = value {
        let mut mask = 0;
        for (index, operand) in operands.iter().enumerate() {
            let has_guard = flow_operand_has_guard(
                tcx, env, instance, body, operand, fields, summaries, state, analysis,
            );
            let has_tls =
                flow_operand_origin(tcx, env, body, operand, fields, state) == PointerOrigin::Tls;
            if has_guard || has_tls {
                if index >= 63 {
                    return ALL_FIELDS;
                }
                mask |= 1u64 << index;
            }
        }
        mask
    } else {
        ALL_FIELDS
    }
}

pub(super) fn transfer_assignment<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
    bb: BasicBlock,
    stmt_idx: usize,
    span: Span,
    dst: Place<'tcx>,
    rvalue: &Rvalue<'tcx>,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    analysis: &mut AnalysisState<'tcx>,
) -> bool {
    let state = &mut analysis.domains;
    let mut changed = false;
    match rvalue {
        Rvalue::Ref(_, _, place) | Rvalue::Reborrow(_, _, place) | Rvalue::RawPtr(_, place) => {
            if place.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref)) {
                let targets = state.mut_ref_targets[place.local].clone();
                changed |=
                    state.mut_ref_targets[dst.local].extend_from(&targets, body.local_decls.len());
                if targets.is_empty()
                    && ty_is_mut_outparam_carrier(tcx, body.local_decls[place.local].ty)
                {
                    changed |= state.mut_ref_targets[dst.local]
                        .insert(place.local, body.local_decls.len());
                }
            } else {
                changed |=
                    state.mut_ref_targets[dst.local].insert(place.local, body.local_decls.len());
            }
        }
        Rvalue::Use(op, _) | Rvalue::Cast(_, op, _) => {
            if let Some(place) = op.place() && dst.local != place.local {
                let place_ty = body.local_decls[place.local].ty;
                let dst_local_ty = body.local_decls[dst.local].ty;
                let is_pin_field_zero = matches!(
                    place.projection.as_slice(),
                    [ProjectionElem::Field(field, _)] if field.index() == 0
                ) && matches!(
                    place_ty.kind(),
                    ty::Adt(adt, _) if tcx.is_lang_item(adt.did(), rustc_attr_ir::LangItem::Pin)
                );
                let dst_is_ptr_wrapper = matches!(
                    dst_local_ty.kind(),
                    ty::Ref(..) | ty::RawPtr(..)
                ) || ptr_like_pointee(tcx, dst_local_ty, 0).is_some()
                    || matches!(
                        dst_local_ty.kind(),
                        ty::Adt(adt, _) if tcx.is_lang_item(adt.did(), rustc_attr_ir::LangItem::Pin)
                    )
                    || (dst_local_ty
                        .preempt_ty_props(tcx)
                        .contains(rustc_middle::middle::preempt::PreemptTyProps::CONTAINS_PTR_OR_REF)
                        && !matches!(place_ty.kind(), ty::Ref(..) | ty::RawPtr(..)));
                let source_owns_boxed_or_pinned = place_ty.is_box()
                    || matches!(
                        place_ty.kind(),
                        ty::Adt(adt, _) if tcx.is_lang_item(adt.did(), rustc_attr_ir::LangItem::Pin)
                    );
                if place.projection.is_empty() || is_pin_field_zero || dst_is_ptr_wrapper {
                    let targets = state.mut_ref_targets[place.local].clone();
                    changed |= state.mut_ref_targets[dst.local]
                        .extend_from(&targets, body.local_decls.len());
                    if (place.projection.is_empty() || is_pin_field_zero)
                        && (matches!(
                            place_ty.kind(),
                            ty::RawPtr(_, ty::Mutability::Mut)
                                | ty::Ref(_, _, ty::Mutability::Mut)
                        ) || matches!(
                            place_ty.kind(),
                            ty::Adt(adt, _)
                                if tcx.is_lang_item(adt.did(), rustc_attr_ir::LangItem::Pin)
                                    && ty_is_mut_outparam_carrier(tcx, place_ty)
                        ) || (targets.is_empty()
                            && matches!(
                                place_ty.kind(),
                                ty::Closure(..) | ty::Coroutine(..)
                            )
                            && place.local.index() >= 1
                            && place.local.index() <= body.arg_count
                        ))
                    {
                        changed |= state.mut_ref_targets[dst.local]
                            .insert(place.local, body.local_decls.len());
                    } else if targets.is_empty()
                        && dst_is_ptr_wrapper
                        && source_owns_boxed_or_pinned
                        && !place
                            .projection
                            .iter()
                            .any(|elem| matches!(elem, ProjectionElem::Deref))
                    {
                        changed |= state.mut_ref_targets[dst.local]
                            .insert(place.local, body.local_decls.len());
                    }
                }
                if !state.closure_upvars[place.local].is_empty() {
                    let propagated = state.closure_upvars[place.local].clone();
                    let dst_upvars = &mut state.closure_upvars[dst.local];
                    for upvar in propagated {
                        if !dst_upvars.contains(&upvar) {
                            changed = true;
                            dst_upvars.push(upvar);
                        }
                    }
                }
            }
        }
        Rvalue::Aggregate(kind, operands) => {
            match &**kind {
                AggregateKind::Closure(..)
                | AggregateKind::Coroutine(..)
                | AggregateKind::CoroutineClosure(..) => {
                    let mut captures = Vec::new();
                    for operand in operands {
                        if let Some(place) = operand.place() {
                            if ty_is_mut_outparam_carrier(
                                tcx,
                                operand.ty(&body.local_decls, tcx),
                            ) {
                                if !captures.contains(&place.local) {
                                    captures.push(place.local);
                                }
                                let targets = state.mut_ref_targets[place.local].clone();
                                targets.for_each(|target| {
                                    if !captures.contains(&target) {
                                        captures.push(target);
                                    }
                                });
                            }
                            for &upvar in &state.closure_upvars[place.local] {
                                if !captures.contains(&upvar) {
                                    captures.push(upvar);
                                }
                            }
                        }
                    }
                    let dst_upvars = &mut state.closure_upvars[dst.local];
                    for capture in captures {
                        if !dst_upvars.contains(&capture) {
                            changed = true;
                            dst_upvars.push(capture);
                        }
                    }
                }
                AggregateKind::Adt(def_id, ..)
                    if tcx.is_lang_item(*def_id, rustc_attr_ir::LangItem::Pin) =>
                {
                    if let Some(place) = operands.raw.first().and_then(|operand| operand.place()) {
                        let targets = state.mut_ref_targets[place.local].clone();
                        changed |= state.mut_ref_targets[dst.local]
                            .extend_from(&targets, body.local_decls.len());
                        if ty_is_mut_outparam_carrier(tcx, body.local_decls[place.local].ty) {
                            changed |= state.mut_ref_targets[dst.local]
                                .insert(place.local, body.local_decls.len());
                        }
                        let mut propagated_upvars = SmallVec::<[Local; 8]>::new();
                        propagated_upvars.extend(state.closure_upvars[place.local].iter().copied());
                        targets.for_each(|target| {
                            if !propagated_upvars.contains(&target) {
                                propagated_upvars.push(target);
                            }
                            propagated_upvars.extend(state.closure_upvars[target].iter().copied());
                        });
                        let dst_upvars = &mut state.closure_upvars[dst.local];
                        for upvar in propagated_upvars {
                            if !dst_upvars.contains(&upvar) {
                                changed = true;
                                dst_upvars.push(upvar);
                            }
                        }
                    }
                }
                AggregateKind::Adt(def_id, ..)
                    if tcx.is_lang_item(*def_id, rustc_attr_ir::LangItem::ManuallyDrop) =>
                {
                    for operand in operands {
                        let suppresses_guard_drop =
                            operand_needs_drop(tcx, env, body, operand, state)
                                && (!operand_is_preempt_guard_free(tcx, env, body, operand, state)
                                || flow_operand_has_guard(
                                    tcx,
                                    env,
                                    instance,
                                    body,
                                    operand,
                                    &analysis.current_guard_fields,
                                    summaries,
                                    state,
                                    &DropReleaseCache::new(&analysis.drop_release_cache),
                                ));
                        let source_is_tls = flow_operand_origin(
                            tcx,
                            env,
                            body,
                            operand,
                            &analysis.current_guard_fields,
                            state,
                        ) == PointerOrigin::Tls;
                        if suppresses_guard_drop {
                            let source_mask = operand_arg_dep_mask(operand, state);
                            let site = (bb, dst.local, source_mask);
                            if !analysis.manually_drop_guard_sites.contains(&site) {
                                analysis.manually_drop_guard_sites.push(site);
                            }
                            analysis.poison.insert(bb);
                        }
                        if source_is_tls {
                            analysis.poison.insert(bb);
                            analysis.non_manually_drop_poison.insert(bb);
                        }
                        if suppresses_guard_drop || source_is_tls {
                            mark_local!(
                                analysis,
                                bb,
                                DeferralCauseKind::IndefiniteEscalation,
                                span,
                            );
                        }
                    }
                }
                AggregateKind::Adt(..)
                | AggregateKind::Array(..)
                | AggregateKind::Tuple => {
                    let mut propagated_upvars = SmallVec::<[Local; 8]>::new();
                    for operand in operands {
                        if let Some(place) = operand.place() {
                            for &upvar in &state.closure_upvars[place.local] {
                                if !propagated_upvars.contains(&upvar) {
                                    propagated_upvars.push(upvar);
                                }
                            }
                        }
                    }
                    if !propagated_upvars.is_empty() {
                        let dst_upvars = &mut state.closure_upvars[dst.local];
                        for upvar in propagated_upvars {
                            if !dst_upvars.contains(&upvar) {
                                changed = true;
                                dst_upvars.push(upvar);
                            }
                        }
                    }
                }
                AggregateKind::RawPtr(..) => {}
            }
        }
        Rvalue::Repeat(..)
        | Rvalue::ThreadLocalRef(..)
        | Rvalue::BinaryOp(..)
        | Rvalue::UnaryOp(..)
        | Rvalue::Discriminant(..)
        | Rvalue::CopyForDeref(..)
        | Rvalue::WrapUnsafeBinder(..) => {}
    }

    if matches!(rvalue, Rvalue::ThreadLocalRef(_)) {
        analysis.has_thread_local_ref = true;
    }
    changed |= propagate_rvalue_sets(tcx, env, body, rvalue, dst.local, state);
    if dst.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref)) {
        let dst_mask = local_arg_dep_mask(dst.local, state);
        let src_mask = rvalue_flow_arg_dep_mask(rvalue, state);
        record_arg_to_arg(
            tcx,
            env,
            body,
            &mut analysis.arg_to_arg_matrix,
            dst_mask,
            src_mask,
        );
        let targets = state.mut_ref_targets[dst.local].clone();
        targets.for_each(|target| {
            if state.arg_dep_masks[target] | src_mask != state.arg_dep_masks[target] {
                state.arg_dep_masks[target] |= src_mask;
                changed = true;
            }
        });
    }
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
            Rvalue::Repeat(..)
            | Rvalue::ThreadLocalRef(..)
            | Rvalue::BinaryOp(..)
            | Rvalue::UnaryOp(..)
            | Rvalue::Discriminant(..)
            | Rvalue::Aggregate(..)
            | Rvalue::WrapUnsafeBinder(..) => false,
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
            Rvalue::Cast(kind, op, _) => match kind {
                CastKind::PtrToPtr | CastKind::PointerCoercion(..) | CastKind::Transmute => {
                    (matches!(dst_ty.kind(), ty::RawPtr(..))
                        && op
                            .place()
                            .is_some_and(|place| state.arg_ref_locals.contains(place.local)))
                        || op
                            .place()
                            .is_some_and(|place| state.arg_raw_ptr.contains(place.local))
                }
                CastKind::PointerExposeProvenance
                | CastKind::PointerWithExposedProvenance
                | CastKind::IntToInt
                | CastKind::FloatToInt
                | CastKind::FloatToFloat
                | CastKind::IntToFloat
                | CastKind::FnPtrToPtr
                | CastKind::BoxDerefTransmute
                | CastKind::Subtype => false,
            },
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
            Rvalue::Ref(..)
            | Rvalue::Reborrow(..)
            | Rvalue::CopyForDeref(..)
            | Rvalue::Repeat(..)
            | Rvalue::ThreadLocalRef(..)
            | Rvalue::BinaryOp(..)
            | Rvalue::UnaryOp(..)
            | Rvalue::Discriminant(..)
            | Rvalue::WrapUnsafeBinder(..) => false,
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
    let raw_origin =
        flow_rvalue_origin(tcx, env, body, rvalue, &analysis.current_guard_fields, state);
    if ptr_to_int {
        if raw_origin == PointerOrigin::Tls {
            analysis.poison.insert(bb);
            analysis.non_manually_drop_poison.insert(bb);
            mark_local!(analysis, bb, DeferralCauseKind::IndefiniteEscalation, span);
        }
        if rvalue_uses_any(rvalue, &state.arg_derived) && state.exposed_arg_addr.insert(dst.local) {
            changed = true;
        }
    }
    let tls_indexed_non_send_ref = if !state.tls_value_locals.is_empty() {
        let place = match rvalue {
            Rvalue::Ref(_, _, place)
            | Rvalue::RawPtr(_, place)
            | Rvalue::Reborrow(_, _, place)
            | Rvalue::CopyForDeref(place) => Some(*place),
            Rvalue::Use(Operand::Copy(place) | Operand::Move(place), _) => Some(*place),
            Rvalue::Use(Operand::Constant(_) | Operand::RuntimeChecks(_), _)
            | Rvalue::Repeat(..)
            | Rvalue::ThreadLocalRef(..)
            | Rvalue::Cast(..)
            | Rvalue::BinaryOp(..)
            | Rvalue::UnaryOp(..)
            | Rvalue::Discriminant(..)
            | Rvalue::Aggregate(..)
            | Rvalue::WrapUnsafeBinder(..) => None,
        };
        place.is_some_and(|place| {
            place.projection.iter().any(|elem| {
                matches!(
                    elem,
                    ProjectionElem::Index(index) if state.tls_value_locals.contains(index)
                )
            })
                && ty_contains_non_send_shared_ref(tcx, env, dst_ty)
        })
    } else {
        false
    };
    if tls_indexed_non_send_ref {
        analysis.has_tls_value_read = true;
    }
    let next_origin = if tls_indexed_non_send_ref {
        PointerOrigin::Tls
    } else if raw_origin == PointerOrigin::SafePrivate {
        PointerOrigin::SafePrivate
    } else {
        let is_ref_ptr_or_fn = matches!(dst_ty.kind(), ty::Ref(..) | ty::RawPtr(..))
            || ty_contains_fn_ptr(tcx, dst_ty);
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
    let value_guard = flow_rvalue_has_guard(
        tcx,
        env,
        instance,
        body,
        rvalue,
        &analysis.current_guard_fields,
        summaries,
        state,
        &DropReleaseCache::new(&analysis.drop_release_cache),
    );
    let promoted_guard = dst.projection.is_empty()
        && analysis.promoted_guard_defs.contains(&(bb, dst.local));
    let next_guard = constructs_guard || value_guard || promoted_guard;
    let value_field_mask = if dst.projection.is_empty()
        && !promoted_guard
        && (next_guard || next_origin == PointerOrigin::Tls)
    {
        flow_rvalue_field_mask(
            tcx,
            env,
            instance,
            body,
            rvalue,
            &analysis.current_guard_fields,
            summaries,
            state,
            &DropReleaseCache::new(&analysis.drop_release_cache),
        )
    } else {
        0
    };
    if dst.projection.is_empty() {
        clear_origin(&mut state.ptr_origin, &mut analysis.dirty_origins, &mut analysis.tls_origins, dst.local);
        state.guard_owned.remove(dst.local);
        set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, dst.local, 0);
    }
    if next_guard {
        state.guard_owned.insert(dst.local);
        let targets = state.mut_ref_targets[dst.local].clone();
        targets.for_each(|target| {
            state.guard_owned.insert(target);
            set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, target, ALL_FIELDS);
        });
    }
    if constructs_guard
        || (next_guard && rvalue_uses_any(rvalue, &analysis.locally_acquired_guards))
    {
        changed |= analysis.locally_acquired_guards.insert(dst.local);
    }
    if dst.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref)) {
        let root_ty = body.local_decls[dst.local].ty;
        let is_arg_pointer = dst.local.index() >= 1
            && dst.local.index() <= body.arg_count
            && ty_is_mut_outparam_carrier(tcx, root_ty);
        let mut derived_arg_pointer_mask = 0u64;
        let dep_mask = state.arg_dep_masks[dst.local];
        if dep_mask != 0 {
            for arg_index in 0..body.arg_count.min(64) {
                if dep_mask & (1u64 << arg_index) != 0 {
                    let arg_ty = body.local_decls[Local::from_usize(arg_index + 1)].ty;
                    if ty_is_mut_outparam_carrier(tcx, arg_ty) {
                        derived_arg_pointer_mask |= 1u64 << arg_index;
                    }
                }
            }
        }
        if next_origin == PointerOrigin::Tls || next_guard {
            if state.global_static_locals.contains(dst.local) {
                analysis.poison.insert(bb);
                analysis.non_manually_drop_poison.insert(bb);
                mark_local!(analysis, bb, DeferralCauseKind::IndefiniteEscalation, span);
            } else if is_arg_pointer {
                let arg_index = dst.local.index() - 1;
                let has_field_proj = dst
                    .projection
                    .iter()
                    .any(|elem| matches!(elem, ProjectionElem::Field(..)));
                if arg_index < 64 {
                    if next_origin == PointerOrigin::Tls {
                        let bit = 1u64 << arg_index;
                        if analysis.tls_args_mask & bit == 0 {
                            analysis.tls_args_mask |= bit;
                            changed = true;
                        }
                    }
                    if next_guard && !has_field_proj {
                        let bit = 1u64 << arg_index;
                        if analysis.guard_args_mask & bit == 0 {
                            analysis.guard_args_mask |= bit;
                            changed = true;
                        }
                    }
                }
                mark_local!(analysis, bb, DeferralCauseKind::EscapingTlsHandle, span);
            } else if derived_arg_pointer_mask != 0 {
                if next_origin == PointerOrigin::Tls {
                    if analysis.tls_args_mask | derived_arg_pointer_mask != analysis.tls_args_mask
                    {
                        analysis.tls_args_mask |= derived_arg_pointer_mask;
                        changed = true;
                    }
                }
                if next_guard {
                    if analysis.guard_args_mask | derived_arg_pointer_mask
                        != analysis.guard_args_mask
                    {
                        analysis.guard_args_mask |= derived_arg_pointer_mask;
                        changed = true;
                    }
                }
                mark_local!(analysis, bb, DeferralCauseKind::EscapingTlsHandle, span);
            } else {
                let targets = state.mut_ref_targets[dst.local].clone();
                targets.for_each(|target| {
                    if next_origin == PointerOrigin::Tls {
                        set_origin(&mut state.ptr_origin, &mut analysis.dirty_origins, &mut analysis.tls_origins, target, PointerOrigin::Tls);
                        set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, target, ALL_FIELDS);
                    }
                    if next_guard {
                        state.guard_owned.insert(target);
                        set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, target, ALL_FIELDS);
                    }
                });
            }
        } else if next_origin == PointerOrigin::UnknownRaw {
            if is_arg_pointer {
                let arg_index = dst.local.index() - 1;
                if arg_index < 64 {
                    let bit = 1u64 << arg_index;
                    if analysis.unknown_raw_args_mask & bit == 0 {
                        analysis.unknown_raw_args_mask |= bit;
                        changed = true;
                    }
                }
            } else if derived_arg_pointer_mask != 0 {
                if analysis.unknown_raw_args_mask | derived_arg_pointer_mask
                    != analysis.unknown_raw_args_mask
                {
                    analysis.unknown_raw_args_mask |= derived_arg_pointer_mask;
                    changed = true;
                }
            } else {
                let targets = state.mut_ref_targets[dst.local].clone();
                targets.for_each(|target| {
                    set_origin(&mut state.ptr_origin, &mut analysis.dirty_origins, &mut analysis.tls_origins, target, PointerOrigin::UnknownRaw);
                });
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
            if !analysis.stores_arg_to_upvar {
                analysis.stores_arg_to_upvar = true;
                changed = true;
            }
        }
    }
    set_origin(&mut state.ptr_origin, &mut analysis.dirty_origins, &mut analysis.tls_origins, dst.local, next_origin);
    if dst.projection.is_empty() {
        if next_guard || next_origin == PointerOrigin::Tls {
            set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, dst.local, if promoted_guard || value_field_mask == 0 { ALL_FIELDS } else { value_field_mask });
        }
    } else if let Some(field) = top_level_field(body, dst) {
        if next_guard || next_origin == PointerOrigin::Tls {
            let mask = if field >= 63 {
                ALL_FIELDS
            } else {
                analysis.current_guard_fields[dst.local] | (1u64 << field)
            };
            set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, dst.local, mask);
        } else if exact_top_level_field(body, dst).is_some() && field < 63 {
            clear_guard_field(
                tcx,
                env,
                instance,
                body,
                dst.local,
                field,
                summaries,
                &mut analysis.current_guard_fields,
                &mut analysis.dirty_fields,
                &mut state.guard_owned,
                &mut state.ptr_origin,
                &mut analysis.dirty_origins,
                &mut analysis.tls_origins,
                DropReleaseCache::new(&analysis.drop_release_cache),
            );
        }
    } else if next_guard || next_origin == PointerOrigin::Tls {
        set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, dst.local, ALL_FIELDS);
    }
    let dst_origin = state.ptr_origin[dst.local];
    let dst_guarded = state.guard_owned.contains(dst.local);
    if dst_origin != PointerOrigin::SafePrivate || dst_guarded {
        let targets = state.mut_ref_targets[dst.local].clone();
        targets.for_each(|target| {
            set_origin(
                &mut state.ptr_origin,
                &mut analysis.dirty_origins,
                &mut analysis.tls_origins,
                target,
                dst_origin,
            );
            if dst_origin == PointerOrigin::Tls {
                set_guard_fields(
                    &mut analysis.current_guard_fields,
                    &mut analysis.dirty_fields,
                    target,
                    ALL_FIELDS,
                );
            }
            if dst_guarded {
                state.guard_owned.insert(target);
                set_guard_fields(
                    &mut analysis.current_guard_fields,
                    &mut analysis.dirty_fields,
                    target,
                    ALL_FIELDS,
                );
            }
        });
    }
    if dst.projection.is_empty()
        && let Rvalue::Use(Operand::Move(src), _) = rvalue
        && src.projection.is_empty()
        && src.local != dst.local
    {
        clear_origin(&mut state.ptr_origin, &mut analysis.dirty_origins, &mut analysis.tls_origins, src.local);
        state.guard_owned.remove(src.local);
        set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, src.local, 0);
    }
    if !analysis.unsafe_deref_blocks.contains(bb)
        && (state.place_has_raw_deref(tcx, body, dst)
            || state.rvalue_has_raw_deref(tcx, body, rvalue))
    {
        analysis.unsafe_deref_blocks.insert(bb);
    }
    if !analysis.deferred[bb]
        && (!analysis.dirty_origins.is_empty() || !state.guard_owned.is_empty())
        && ((dst.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref))
            && (state.ptr_origin[dst.local] >= PointerOrigin::UnknownRaw
                || state.guard_owned.contains(dst.local)))
            || state.rvalue_has_tainted_deref(body, rvalue))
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

pub(super) fn propagate_rvalue_sets<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    rvalue: &Rvalue<'tcx>,
    destination: Local,
    state: &mut AbstractState,
) -> bool {
    let mut changed = false;
    if !state.arg_derived.is_empty()
        && rvalue_uses_any(rvalue, &state.arg_derived)
        && state.arg_derived.insert(destination)
    {
        changed = true;
    }
    if !state.thread_id.is_empty()
        && rvalue_uses_any(rvalue, &state.thread_id)
        && state.thread_id.insert(destination)
    {
        changed = true;
    }
    if !state.exposed_arg_addr.is_empty()
        && rvalue_uses_any(rvalue, &state.exposed_arg_addr)
        && state.exposed_arg_addr.insert(destination)
    {
        changed = true;
    }
    if !state.tls_value_locals.is_empty()
        && rvalue_uses_any(rvalue, &state.tls_value_locals)
        && ty_is_tls_index_key(tcx, env, body.local_decls[destination].ty)
        && state.tls_value_locals.insert(destination)
    {
        changed = true;
    }
    let dependency_mask = rvalue_arg_dep_mask(rvalue, &state.arg_dep_masks);
    if dependency_mask != 0 {
        if state.arg_dep_masks[destination] | dependency_mask != state.arg_dep_masks[destination] {
            state.arg_dep_masks[destination] |= dependency_mask;
            changed = true;
        }
        let targets = state.mut_ref_targets[destination].clone();
        targets.for_each(|target| {
            if state.arg_dep_masks[target] | dependency_mask != state.arg_dep_masks[target] {
                state.arg_dep_masks[target] |= dependency_mask;
                changed = true;
            }
        });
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

#[inline]
pub(super) fn set_origin(
    origins: &mut IndexVec<Local, PointerOrigin>,
    dirty_origins: &mut DenseBitSet<Local>,
    tls_origins: &mut DenseBitSet<Local>,
    local: Local,
    origin: PointerOrigin,
) -> bool {
    let origin = origins[local].max(origin);
    if origin == origins[local] {
        return false;
    }
    origins[local] = origin;
    if origin == PointerOrigin::SafePrivate {
        dirty_origins.remove(local);
    } else {
        dirty_origins.insert(local);
    }
    if origin == PointerOrigin::Tls {
        tls_origins.insert(local);
    } else {
        tls_origins.remove(local);
    }
    true
}

#[inline]
fn clear_origin(
    origins: &mut IndexVec<Local, PointerOrigin>,
    dirty_origins: &mut DenseBitSet<Local>,
    tls_origins: &mut DenseBitSet<Local>,
    local: Local,
) {
    origins[local] = PointerOrigin::SafePrivate;
    dirty_origins.remove(local);
    tls_origins.remove(local);
}

#[inline]
fn set_guard_fields(
    fields: &mut IndexVec<Local, u64>,
    dirty_fields: &mut DenseBitSet<Local>,
    local: Local,
    mask: u64,
) {
    fields[local] = mask;
    if mask == 0 {
        dirty_fields.remove(local);
    } else {
        dirty_fields.insert(local);
    }
}

pub(super) fn transfer_copy_nonoverlapping<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
    copy: &CopyNonOverlapping<'tcx>,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    analysis: &mut AnalysisState<'tcx>,
) -> bool {
    let source_origin = flow_operand_origin_deref(
        tcx, env, body, &copy.src, &analysis.current_guard_fields, &analysis.domains,
    );
    let source_guard = flow_operand_has_guard(
        tcx, env, instance, body, &copy.src, &analysis.current_guard_fields, summaries,
        &analysis.domains,
        &DropReleaseCache::new(&analysis.drop_release_cache),
    )
        || copy.src.place().is_some_and(|place| {
            let source_is_projected_safe = !place.projection.is_empty()
                && source_origin == PointerOrigin::SafePrivate;
            if source_is_projected_safe {
                false
            } else {
                let targets = analysis.domains.mut_ref_targets[place.local].clone();
                let mut found = false;
                targets.for_each(|target| found |= analysis.domains.guard_owned.contains(target));
                found
            }
        });
    if source_origin < PointerOrigin::Tls && !source_guard {
        return false;
    }
    let Some(destination) = copy.dst.place() else { return false };
    set_origin(&mut analysis.domains.ptr_origin, &mut analysis.dirty_origins, &mut analysis.tls_origins, destination.local, source_origin);
    let targets = analysis.domains.mut_ref_targets[destination.local].clone();
    targets.for_each(|target| {
        set_origin(&mut analysis.domains.ptr_origin, &mut analysis.dirty_origins, &mut analysis.tls_origins, target, source_origin);
        if source_guard || source_origin == PointerOrigin::Tls {
            set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, target, ALL_FIELDS);
        }
    });
    if source_guard {
        analysis.domains.taint_target_with_guard(destination.local);
    }
    if source_guard || source_origin == PointerOrigin::Tls {
        set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, destination.local, ALL_FIELDS);
    }
    false
}

pub(super) fn transfer_terminator<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
    bb: BasicBlock,
    block: &BasicBlockData<'tcx>,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    analysis: &mut AnalysisState<'tcx>,
) -> bool {
    let span = block.terminator.source_info.span;
    match &block.terminator.kind {
        TerminatorKind::InlineAsm { .. } => {
            analysis.has_loop_or_opaque_call = true;
            analysis.term_deferred[bb] = true;
            mark_local!(analysis, bb, DeferralCauseKind::InlineAssembly, span);
            false
        }
        TerminatorKind::TailCall { func, args, .. } => transfer_call(
            tcx,
            env,
            instance,
            body,
            bb,
            span,
            func,
            args,
            Place::return_place(),
            false,
            true,
            summaries,
            analysis,
        ),
        TerminatorKind::Drop { place, .. } => {
            let dropped_ty = place.ty(body, tcx).ty;
            let drop_has_sync_release = analysis.drop_ty_has_unacquired_release(
                tcx, env, dropped_ty, instance, summaries,
            );
            if drop_has_sync_release && !ty_is_excluded_refcount_wrapper(tcx, env, dropped_ty) {
                analysis.sync_release_blocks.insert(bb);
                analysis.drop_sync_release_blocks.insert(bb);
                if !analysis.locally_acquired_guards.contains(place.local) {
                    analysis.unacquired_candidate_releases.insert(bb);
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
            instance,
            body,
            bb,
            span,
            func,
            args,
            *destination,
            target.is_none(),
            false,
            summaries,
            analysis,
        ),
        _ => false,
    }
}

pub(super) fn transfer_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
    bb: BasicBlock,
    span: Span,
    func: &Operand<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
    destination: Place<'tcx>,
    diverges: bool,
    tail_call: bool,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    analysis: &mut AnalysisState<'tcx>,
) -> bool {
    let call_metadata = analysis.call_metadata[bb];
    let state = &mut analysis.domains;
    let tainted_call_arg = args.iter().any(|arg| {
        flow_operand_origin(tcx, env, body, &arg.node, &analysis.current_guard_fields, state)
            >= PointerOrigin::UnknownRaw
    });
    let destination_ty = destination.ty(body, tcx).ty;
    let func_ty = func.ty(&body.local_decls, tcx);
    let def_id = match func_ty.kind() {
        ty::FnDef(def_id, _) => Some(def_id),
        _ => None,
    };
    let resolved_callee = call_metadata.resolved_callee;
    let noinline = call_metadata.noinline;
    let indirect_call = def_id.is_none()
        || resolved_callee.is_some_and(|callee| matches!(callee.def, ty::InstanceKind::Virtual(..)));
    if indirect_call && !diverges && !noinline {
        analysis.has_loop_or_opaque_call = true;
    }
    let is_intrinsic = call_metadata.is_intrinsic;
    let foreign_call = !is_intrinsic
        && (def_id.is_some_and(|did| tcx.is_foreign_item(did))
            || !func_ty.fn_sig_abi(tcx).is_rustic_abi());
    let mut changed = false;
    let destination_is_guard_free =
        place_is_preempt_guard_free(tcx, env, body, destination, state);
    let mut destination_is_preempt_value_cache: Option<bool> = None;
    let mut destination_is_preempt_value = |state: &AbstractState| {
        *destination_is_preempt_value_cache
            .get_or_insert_with(|| place_is_preempt_value(tcx, env, body, destination, state))
    };
    let pointer_from_global_nonfreeze = matches!(destination_ty.kind(), ty::RawPtr(..))
        && args.iter().any(|arg| {
            operand_is_global_static(tcx, &arg.node, &state.global_static_locals)
                && (flow_operand_origin(tcx, env, body, &arg.node, &analysis.current_guard_fields, state)
                    >= PointerOrigin::UnknownRaw
                    || !arg.node.ty(&body.local_decls, tcx).peel_refs().is_freeze(tcx, env))
        });
    let is_rust_allocator = foreign_call
        && def_id.is_some_and(|did| {
            tcx.codegen_fn_attrs(did).flags.intersects(
                CodegenFnAttrFlags::ALLOCATOR
                    | CodegenFnAttrFlags::ALLOCATOR_ZEROED
                    | CodegenFnAttrFlags::REALLOCATOR,
            )
        });
    if destination.projection.is_empty() {
        clear_origin(&mut state.ptr_origin, &mut analysis.dirty_origins, &mut analysis.tls_origins, destination.local);
        state.guard_owned.remove(destination.local);
        set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, destination.local, 0);
    }
    let mut dest_got_obligation = false;
    let destination_origin = if !destination_is_guard_free {
        state.guard_owned.insert(destination.local);
        changed |= analysis.locally_acquired_guards.insert(destination.local);
        dest_got_obligation = true;
        PointerOrigin::SafePrivate
    } else if pointer_from_global_nonfreeze
        || (foreign_call
            && !is_rust_allocator
            && ((!destination_is_preempt_value(state)
                && ty_can_carry_unknown_raw(tcx, env, destination_ty))
                || ty_contains_fn_ptr(tcx, destination_ty)))
    {
        PointerOrigin::UnknownRaw
    } else {
        PointerOrigin::SafePrivate
    };
    set_origin(&mut state.ptr_origin, &mut analysis.dirty_origins, &mut analysis.tls_origins, destination.local, destination_origin);
    if destination.projection.is_empty()
        && analysis.promoted_guard_defs.contains(&(bb, destination.local))
    {
        state.guard_owned.insert(destination.local);
        dest_got_obligation = true;
    }
    if indirect_call
        && ((!destination_is_preempt_value(state)
            && ty_can_carry_unknown_raw(tcx, env, destination_ty))
            || matches!(destination_ty.kind(), ty::RawPtr(..))
            || ty_contains_fn_ptr(tcx, destination_ty))
    {
        set_origin(&mut state.ptr_origin, &mut analysis.dirty_origins, &mut analysis.tls_origins, destination.local, PointerOrigin::UnknownRaw);
    }

    if diverges
        && args.iter().any(|arg| {
            !matches!(arg.node.ty(&body.local_decls, tcx).kind(), ty::Ref(..))
                && (flow_operand_origin(tcx, env, body, &arg.node, &analysis.current_guard_fields, state)
                    == PointerOrigin::Tls
                    || flow_operand_has_guard(
                        tcx, env, instance, body, &arg.node, &analysis.current_guard_fields,
                        summaries, state, &DropReleaseCache::new(&analysis.drop_release_cache),
                    ))
        })
    {
        analysis.poison.insert(bb);
        analysis.non_manually_drop_poison.insert(bb);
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
    if tail_call
        && (indirect_call
            || foreign_call
            || callee_summary.is_none_or(|summary| {
                summary.body_effect == BodyEffect::RequiresCallerDeferral
            }))
    {
        analysis.tail_call_requires_caller_deferral = true;
        analysis.has_loop_or_opaque_call = true;
    }
    let destination_is_pin = matches!(
        destination_ty.kind(),
        ty::Adt(adt, _) if tcx.is_lang_item(adt.did(), rustc_attr_ir::LangItem::Pin)
    );
    let destination_carries_closure_state = destination_is_pin
        || matches!(
            destination_ty.kind(),
            ty::Closure(..) | ty::Coroutine(..) | ty::CoroutineClosure(..)
        );
    let destination_is_mut_carrier = ty_is_mut_outparam_carrier(tcx, destination_ty);
    let arg_to_return_mask = callee_summary.map_or(0, |summary| summary.arg_to_ret_mask);
    if destination.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref))
        && arg_to_return_mask != 0
    {
        let dst_mask = local_arg_dep_mask(destination.local, state);
        let mut src_mask = 0;
        for (src_idx, arg) in args.iter().enumerate().take(64) {
            if arg_to_return_mask & (1u64 << src_idx) != 0 {
                src_mask |= operand_arg_dep_mask(&arg.node, state);
            }
        }
        record_arg_to_arg(
            tcx,
            env,
            body,
            &mut analysis.arg_to_arg_matrix,
            dst_mask,
            src_mask,
        );
        let targets = state.mut_ref_targets[destination.local].clone();
        targets.for_each(|target| {
            if state.arg_dep_masks[target] | src_mask != state.arg_dep_masks[target] {
                state.arg_dep_masks[target] |= src_mask;
                changed = true;
            }
        });
    }
    if let Some(summary) = callee_summary {
        for dst_idx in 0..args.len().min(8) {
            let Some(dst_place) = args[dst_idx].node.place() else { continue };
            for src_idx in 0..args.len().min(8) {
                if !summary.arg_flows_to_arg(src_idx, dst_idx) {
                    continue;
                }
                let src = &args[src_idx].node;
                let dst = &args[dst_idx].node;
                let dst_mask = operand_arg_dep_mask(dst, state);
                let src_mask = operand_arg_dep_mask(src, state);
                record_arg_to_arg(
                    tcx,
                    env,
                    body,
                    &mut analysis.arg_to_arg_matrix,
                    dst_mask,
                    src_mask,
                );
                let src_origin = flow_operand_origin_deref(
                    tcx,
                    env,
                    body,
                    src,
                    &analysis.current_guard_fields,
                    state,
                );
                let src_ty = src.ty(&body.local_decls, tcx);
                let dst_ty = dst.ty(&body.local_decls, tcx);
                let drop_cache = DropReleaseCache::new(&analysis.drop_release_cache);
                let dst_is_mut_store = matches!(
                    dst_ty.kind(),
                    ty::Ref(_, _, ty::Mutability::Mut) | ty::RawPtr(..)
                ) || ty_is_mut_outparam_carrier(tcx, dst_ty);
                let ty_can_hold_guard = |ty: Ty<'tcx>| {
                    !ty.is_preempt_guard_free(tcx, env)
                        || drop_cache.drop_ty_has_unacquired_release(tcx, env, ty, instance, summaries)
                };
                let dst_pointee = match dst_ty.kind() {
                    ty::Ref(_, inner, _) | ty::RawPtr(inner, _) => inner,
                    _ => dst_ty,
                };
                let src_value_ty = match src_ty.kind() {
                    ty::Ref(_, _, ty::Mutability::Not) => None,
                    ty::Ref(_, inner, ty::Mutability::Mut) | ty::RawPtr(inner, _) => Some(inner),
                    _ => Some(src_ty),
                };
                let src_guard = dst_is_mut_store
                    && ty_can_hold_guard(dst_pointee)
                    && src_value_ty.is_some_and(ty_can_hold_guard)
                    && (flow_operand_has_guard(
                        tcx,
                        env,
                        instance,
                        body,
                        src,
                        &analysis.current_guard_fields,
                        summaries,
                        state,
                        &drop_cache,
                    ) || src.place().is_some_and(|place| {
                        let mut found = false;
                        state.mut_ref_targets[place.local]
                            .for_each(|target| found |= state.guard_owned.contains(target));
                        found
                    }));
                let mut targets = SmallVec::<[Local; 8]>::new();
                targets.push(dst_place.local);
                state.mut_ref_targets[dst_place.local]
                    .for_each(|target| targets.push(target));
                targets.extend(state.closure_upvars[dst_place.local].iter().copied());
                let mut cursor = 0;
                while cursor < targets.len() {
                    let target = targets[cursor];
                    for &upvar in &state.closure_upvars[target] {
                        if !targets.contains(&upvar) {
                            targets.push(upvar);
                        }
                    }
                    cursor += 1;
                }
                for target in targets {
                    if state.arg_dep_masks[target] | src_mask != state.arg_dep_masks[target] {
                        state.arg_dep_masks[target] |= src_mask;
                        changed = true;
                    }
                    if src_guard {
                        state.taint_target_with_guard(target);
                    }
                    if src_origin == PointerOrigin::Tls {
                        set_origin(
                            &mut state.ptr_origin,
                            &mut analysis.dirty_origins,
                            &mut analysis.tls_origins,
                            target,
                            PointerOrigin::Tls,
                        );
                        set_guard_fields(
                            &mut analysis.current_guard_fields,
                            &mut analysis.dirty_fields,
                            target,
                            ALL_FIELDS,
                        );
                    }
                    if target.index() >= 1
                        && target.index() <= body.arg_count
                        && ty_is_mut_outparam_carrier(tcx, body.local_decls[target].ty)
                    {
                        let arg_idx = target.index() - 1;
                        if arg_idx < 64 {
                            if src_guard {
                                analysis.guard_args_mask |= 1u64 << arg_idx;
                            }
                            if src_origin == PointerOrigin::Tls {
                                analysis.tls_args_mask |= 1u64 << arg_idx;
                            }
                        }
                    }
                }
            }
        }
    }
    let take_replaces_with_empty = def_id.is_some_and(|did| {
        tcx.crate_name(did.krate) == sym::core
            && tcx.item_name(did).as_str() == "take"
            && (tcx.def_path(did).data.iter().any(|elem| {
                matches!(elem.data, rustc_hir::definitions::DefPathData::TypeNs(name) if name.as_str() == "mem")
            })
                || args.first().is_some_and(|arg| {
                    let receiver_ty = arg.node.ty(&body.local_decls, tcx).peel_refs();
                    matches!(receiver_ty.kind(), ty::Adt(adt, _) if tcx.is_diagnostic_item(sym::Option, adt.did()))
                }))
    });
    if destination_carries_closure_state || destination_is_mut_carrier {
        for (index, arg) in args.iter().enumerate() {
            let flows_to_return = index < 64 && (arg_to_return_mask & (1u64 << index) != 0);
            if !destination_carries_closure_state && !flows_to_return {
                continue;
            }
            let Some(place) = arg.node.place() else { continue };
            let targets = state.mut_ref_targets[place.local].clone();
            if destination_is_mut_carrier {
                changed |= state.mut_ref_targets[destination.local]
                    .extend_from(&targets, body.local_decls.len());
                if targets.is_empty()
                    && ty_is_mut_outparam_carrier(tcx, body.local_decls[place.local].ty)
                {
                    changed |= state.mut_ref_targets[destination.local]
                        .insert(place.local, body.local_decls.len());
                }
            }
            if destination_carries_closure_state {
                let mut propagated_upvars = SmallVec::<[Local; 8]>::new();
                propagated_upvars.extend(state.closure_upvars[place.local].iter().copied());
                targets.for_each(|target| {
                    propagated_upvars.extend(state.closure_upvars[target].iter().copied());
                });
                let destination_upvars = &mut state.closure_upvars[destination.local];
                for upvar in propagated_upvars {
                    if !destination_upvars.contains(&upvar) {
                        changed = true;
                        destination_upvars.push(upvar);
                    }
                }
            }
        }
    }
    let mut effect = callee_summary.map(compose_direct_call);
    let atomic_flags = call_metadata.atomic_flags;
    let root_returns_tls_or_thread_id = def_id.is_some_and(|did| {
        matches!(
            preempt_root_kind(tcx, did),
            Some(
                rustc_middle::middle::preempt::PreemptRootKind::Tls
                    | rustc_middle::middle::preempt::PreemptRootKind::ThreadId
            )
        ) && !super::solver::is_unit_or_unit_result(tcx, destination_ty)
    });
    let call_returns_tls_value = root_returns_tls_or_thread_id
        || callee_summary
            .is_some_and(|summary| summary.flags.contains(SummaryFlags::RETURNS_TLS_VALUE))
        || effect.as_ref().is_some_and(|call_effect| {
            call_effect.dest_gets_tls_value || call_effect.dest_gets_thread_id
        });
    if call_returns_tls_value && ty_is_tls_index_key(tcx, env, destination_ty) {
        changed |= state.tls_value_locals.insert(destination.local);
    }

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
                    set_origin(&mut state.ptr_origin, &mut analysis.dirty_origins, &mut analysis.tls_origins, local, PointerOrigin::Tls);
                    set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, local, ALL_FIELDS);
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
                flow_operand_origin(tcx, env, body, &arg.node, &analysis.current_guard_fields, state)
                    == PointerOrigin::Tls
            }) {
                analysis.poison.insert(bb);
                analysis.non_manually_drop_poison.insert(bb);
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
        let returns_manually_drop = matches!(destination_ty.kind(),
            ty::Adt(adt, _) if tcx.is_lang_item(adt.did(), rustc_attr_ir::LangItem::ManuallyDrop)
                && def_id.is_some_and(|did| {
                    tcx.opt_associated_item(did).is_some_and(|item| {
                        item.name() == sym::new
                            && item.impl_container(tcx).is_some_and(|impl_did| {
                                matches!(
                                    tcx.type_of(impl_did).instantiate_identity().skip_norm_wip().kind(),
                                    ty::Adt(impl_adt, _) if impl_adt.did() == adt.did()
                                )
                            })
                    })
                })
        );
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
                    || flow_operand_has_guard(
                        tcx, env, instance, body, &arg.node, &analysis.current_guard_fields,
                        summaries, state, &DropReleaseCache::new(&analysis.drop_release_cache),
                    ));
            suppresses_guard_drop
                || flow_operand_origin(tcx, env, body, &arg.node, &analysis.current_guard_fields, state)
                    == PointerOrigin::Tls
        };
        let drop_suppressed_call = (call_metadata.is_mem_forget
            && args.iter().any(|arg| drop_suppressed_arg_poisons(arg, true)))
            || (writes_drop_suppressing
                && wrapper_value_args.iter().any(|arg| drop_suppressed_arg_poisons(arg, false)));
        if drop_suppressed_call {
            if returns_manually_drop && let Some(arg) = args.first() {
                let source_guard = operand_needs_drop(tcx, env, body, &arg.node, state)
                    && (!operand_is_preempt_guard_free(tcx, env, body, &arg.node, state)
                        || flow_operand_has_guard(
                            tcx,
                            env,
                            instance,
                            body,
                            &arg.node,
                            &analysis.current_guard_fields,
                            summaries,
                            state,
                            &DropReleaseCache::new(&analysis.drop_release_cache),
                        ));
                let source_tls = flow_operand_origin(
                    tcx,
                    env,
                    body,
                    &arg.node,
                    &analysis.current_guard_fields,
                    state,
                ) == PointerOrigin::Tls;
                if source_guard {
                    let site = (bb, destination.local, operand_arg_dep_mask(&arg.node, state));
                    if !analysis.manually_drop_guard_sites.contains(&site) {
                        analysis.manually_drop_guard_sites.push(site);
                    }
                    analysis.poison.insert(bb);
                }
                if source_tls {
                    analysis.poison.insert(bb);
                    analysis.non_manually_drop_poison.insert(bb);
                }
            } else {
                analysis.poison.insert(bb);
                analysis.non_manually_drop_poison.insert(bb);
            }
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
            .is_some_and(|summary| {
                summary.flags.contains(SummaryFlags::HAS_UNACQUIRED_RELEASE)
                    || summary.flags.contains(SummaryFlags::HAS_UNRELEASED_ACQUIRE)
            });
        if args.len() >= 2
            && arg0_is_mut_or_sync
            && super::domains::operand_is_global_static(
                tcx,
                &args[0].node,
                &state.global_static_locals,
            )
        {
            if args.iter().skip(1).any(|arg| {
                flow_operand_origin(tcx, env, body, &arg.node, &analysis.current_guard_fields, state)
                    == PointerOrigin::Tls
                    && (!operand_is_preempt_value(tcx, env, body, &arg.node, state)
                        || !operand_is_preempt_guard_free(tcx, env, body, &arg.node, state))
            }) {
                analysis.poison.insert(bb);
                analysis.non_manually_drop_poison.insert(bb);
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
            && ty_is_mut_outparam_carrier(tcx, root_ty);
        let call_returns_tls = callee_summary.is_some_and(|summary| {
            summary.flags.contains(SummaryFlags::RETURNS_TLS_ORIGIN)
        });
        let call_returns_guard = callee_summary.is_some_and(|summary| {
            summary.flags.contains(SummaryFlags::RETURNS_GUARD)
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
                analysis.tls_args_mask |= 1u64 << arg_index;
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
        if is_arg_pointer && call_returns_guard {
            let arg_index = destination.local.index() - 1;
            if arg_index < 64 {
                analysis.guard_args_mask |= 1u64 << arg_index;
            }
        }
        if closure_store && !destination_is_preempt_value(state) && call_uses_arg {
            analysis.stores_arg_to_upvar = true;
            if call_returns_tls {
                let arg_index = destination.local.index() - 1;
                if arg_index < 64 {
                    analysis.tls_args_mask |= 1u64 << arg_index;
                }
            }
            if call_returns_guard {
                let arg_index = destination.local.index() - 1;
                if arg_index < 64 {
                    analysis.guard_args_mask |= 1u64 << arg_index;
                }
            }
        }
        let targets = state.mut_ref_targets[destination.local].clone();
        targets.for_each(|target| {
            if call_returns_tls {
                set_origin(&mut state.ptr_origin, &mut analysis.dirty_origins, &mut analysis.tls_origins, target, PointerOrigin::Tls);
                set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, target, ALL_FIELDS);
            }
            if call_returns_guard {
                state.guard_owned.insert(target);
                set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, target, ALL_FIELDS);
            }
        });
    }

    if let (Some(summary), Some(call_effect)) = (callee_summary, effect.as_mut()) {
        if !diverges
            && !noinline
            && (summary.flags.contains(SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL)
                || summary.body_effect == BodyEffect::RequiresCallerDeferral)
        {
            analysis.has_loop_or_opaque_call = true;
        }
        if let Some(flags) = atomic_flags {
            if flags.acquire && !summary.has_any_return_obligation() {
                analysis.has_sync_acquire = true;
                analysis.sync_acquire_blocks.insert(bb);
            }
            if flags.release {
                analysis.sync_release_blocks.insert(bb);
                analysis.call_sync_release_blocks.insert(bb);
                analysis.unacquired_candidate_releases.insert(bb);
            }
        } else {
            if summary.flags.contains(SummaryFlags::HAS_UNRELEASED_ACQUIRE)
                && !summary.has_any_return_obligation()
            {
                analysis.has_sync_acquire = true;
                analysis.sync_acquire_blocks.insert(bb);
            }
            if summary.flags.contains(SummaryFlags::HAS_UNACQUIRED_RELEASE) {
                analysis.sync_release_blocks.insert(bb);
                analysis.call_sync_release_blocks.insert(bb);
                analysis.unacquired_candidate_releases.insert(bb);
            }
        }
        if call_effect.dest_gets_tls_value
            || summary.flags.contains(SummaryFlags::RETURNS_TLS_VALUE)
        {
            analysis.has_tls_value_read = true;
        }
        if summary.flags.contains(SummaryFlags::EXPOSES_ARG_ADDR)
            && args.iter().any(|arg| {
                arg.node.place().is_some_and(|place| state.arg_derived.contains(place.local))
            })
            && state.exposed_arg_addr.insert(destination.local)
        {
            changed = true;
        }
        if summary.flags.contains(SummaryFlags::RETURNS_ARG_ADDR)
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
        if summary.flags.contains(SummaryFlags::ESCAPES_ARG_TO_GLOBAL)
            && args.iter().any(|arg| {
                arg.node.place().is_some_and(|place| state.arg_derived.contains(place.local))
            })
        {
            analysis.escapes_arg_to_global = true;
        }
        if summary.flags.contains(SummaryFlags::STORES_ARG_TO_UPVAR)
            && ((matches!(
                tcx.def_kind(body.source.def_id()),
                rustc_hir::def::DefKind::Closure | rustc_hir::def::DefKind::SyntheticCoroutineBody
            ) && args.iter().any(|arg| {
                arg.node
                    .place()
                    .is_some_and(|place| (state.arg_dep_masks[place.local] & 1) != 0)
            }) && args.iter().any(|arg| {
                arg.node
                    .place()
                    .is_some_and(|place| (state.arg_dep_masks[place.local] & !1u64) != 0)
            })) || args.iter().any(|arg| {
                matches!(arg.node.ty(&body.local_decls, tcx).peel_refs().kind(), ty::Closure(..))
                    && arg.node.place().is_some_and(|place| state.arg_dep_masks[place.local] != 0)
            }))
        {
            analysis.stores_arg_to_upvar = true;
        }
        if summary.arg_to_ret_mask != 0 {
            let (meta_changed, arg_ret_obligation) = propagate_arg_to_return(
                tcx,
                env,
                instance,
                body,
                summary.arg_to_ret_mask,
                args,
                destination,
                destination_ty,
                state,
                &analysis.current_guard_fields,
                &mut analysis.dirty_origins,
                &mut analysis.tls_origins,
                &DropReleaseCache::new(&analysis.drop_release_cache),
                summaries,
                &mut analysis.locally_acquired_guards,
            );
            changed |= meta_changed;
            dest_got_obligation |= arg_ret_obligation;
        }
        if take_replaces_with_empty && let Some(arg0) = args.first()
            && let Some(place) = arg0.node.place()
        {
            let taken_ty = arg0.node.ty(&body.local_decls, tcx).peel_refs();
            let is_option = matches!(taken_ty.kind(), ty::Adt(adt, _) if tcx.is_diagnostic_item(sym::Option, adt.did()));
            if is_option || taken_ty.is_preempt_guard_free(tcx, env) {
                let mut targets = SmallVec::<[Local; 8]>::new();
                targets.push(place.local);
                state.mut_ref_targets[place.local].for_each(|target| targets.push(target));
                for target in targets {
                    state.guard_owned.remove(target);
                    clear_origin(
                        &mut state.ptr_origin,
                        &mut analysis.dirty_origins,
                        &mut analysis.tls_origins,
                        target,
                    );
                    set_guard_fields(
                        &mut analysis.current_guard_fields,
                        &mut analysis.dirty_fields,
                        target,
                        0,
                    );
                }
            }
        }
        if call_effect.record_callee_poison {
            analysis.callee_poison.insert(bb);
        }
        if call_effect.emit_local_poison {
            analysis.poison.insert(bb);
            analysis.non_manually_drop_poison.insert(bb);
        }
        if call_effect.defer_terminator && !tail_call {
            analysis.term_deferred[bb] = true;
            mark_local!(
                analysis,
                bb,
                call_effect.defer_cause.unwrap_or_else(DiagnosticCause::unknown),
                span,
            );
        }
        if call_effect.dest_gets_tls_origin {
            if destination.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref)) {
                let targets = state.mut_ref_targets[destination.local].clone();
                targets.for_each(|target| {
                    set_origin(&mut state.ptr_origin, &mut analysis.dirty_origins, &mut analysis.tls_origins, target, PointerOrigin::Tls);
                    set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, target, ALL_FIELDS);
                });
            } else {
                set_origin(&mut state.ptr_origin, &mut analysis.dirty_origins, &mut analysis.tls_origins, destination.local, PointerOrigin::Tls);
                dest_got_obligation = true;
            }
        }
        if call_effect.dest_gets_unknown_raw_origin
            && ((!destination_is_preempt_value(state)
                && ty_can_carry_unknown_raw(tcx, env, destination_ty))
                || matches!(destination_ty.kind(), ty::RawPtr(..))
                || ty_contains_fn_ptr(tcx, destination_ty))
        {
            if destination.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref)) {
                let targets = state.mut_ref_targets[destination.local].clone();
                targets.for_each(|target| {
                    set_origin(&mut state.ptr_origin, &mut analysis.dirty_origins, &mut analysis.tls_origins, target, PointerOrigin::UnknownRaw);
                });
            } else {
                set_origin(&mut state.ptr_origin, &mut analysis.dirty_origins, &mut analysis.tls_origins, destination.local, PointerOrigin::UnknownRaw);
            }
        }
        if call_effect.dest_gets_guard_owned {
            super::obligations::record_locally_acquired_guard(
                body,
                destination.local,
                &mut analysis.locally_acquired_guards,
                &mut analysis.unacquired_candidate_releases,
            );
            if destination.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref)) {
                let targets = state.mut_ref_targets[destination.local].clone();
                targets.for_each(|target| {
                    state.taint_target_with_guard(target);
                    set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, target, ALL_FIELDS);
                });
            } else {
                state.taint_target_with_guard(destination.local);
                dest_got_obligation = true;
            }
        }
        if call_effect.dest_gets_thread_id {
            changed |= state.thread_id.insert(destination.local);
        }
        for index in 0..args.len().min(64) {
            if call_effect.taint_unknown_raw_arg_mask & (1 << index) != 0
                && let Some(place) = args[index].node.place()
            {
                let mut tainted = SmallVec::<[Local; 4]>::new();
                tainted.push(place.local);
                tainted.extend(state.closure_upvars[place.local].iter().copied());
                state.mut_ref_targets[place.local].for_each(|target| {
                    tainted.push(target);
                    tainted.extend(state.closure_upvars[target].iter().copied());
                });
                if matches!(body.local_decls[place.local].ty.kind(), ty::Closure(..) | ty::Coroutine(..)) {
                    let dep_mask = state.arg_dep_masks[place.local];
                    for arg_idx in 0..body.arg_count.min(64) {
                        if dep_mask & (1u64 << arg_idx) != 0 {
                            let arg_local = Local::from_usize(arg_idx + 1);
                            if ty_is_mut_outparam_carrier(tcx, body.local_decls[arg_local].ty) {
                                analysis.unknown_raw_args_mask |= 1u64 << arg_idx;
                            }
                        }
                    }
                }
                for target in tainted {
                    set_origin(&mut state.ptr_origin, &mut analysis.dirty_origins, &mut analysis.tls_origins, target, PointerOrigin::UnknownRaw);
                    if target.index() >= 1
                        && target.index() <= body.arg_count
                        && ty_is_mut_outparam_carrier(tcx, body.local_decls[target].ty)
                    {
                        let arg_idx = target.index() - 1;
                        if arg_idx < 64 {
                            analysis.unknown_raw_args_mask |= 1u64 << arg_idx;
                        }
                    }
                }
            }
            if call_effect.taint_guard_arg_mask & (1 << index) != 0
                && let Some(place) = args[index].node.place()
            {
                state.taint_target_with_guard(place.local);
                set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, place.local, ALL_FIELDS);
                let mut tainted = SmallVec::<[Local; 4]>::new();
                tainted.push(place.local);
                tainted.extend(state.closure_upvars[place.local].iter().copied());
                state.mut_ref_targets[place.local].for_each(|target| {
                    tainted.push(target);
                    tainted.extend(state.closure_upvars[target].iter().copied());
                });
                if matches!(body.local_decls[place.local].ty.kind(), ty::Closure(..) | ty::Coroutine(..)) {
                    let dep_mask = state.arg_dep_masks[place.local];
                    for arg_idx in 0..body.arg_count.min(64) {
                        if dep_mask & (1u64 << arg_idx) != 0 {
                            let arg_local = Local::from_usize(arg_idx + 1);
                            if ty_is_mut_outparam_carrier(tcx, body.local_decls[arg_local].ty) {
                                analysis.guard_args_mask |= 1u64 << arg_idx;
                            }
                        }
                    }
                }
                for target in tainted {
                    state.taint_target_with_guard(target);
                    set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, target, ALL_FIELDS);
                    if target.index() >= 1 && target.index() <= body.arg_count {
                        let target_ty = body.local_decls[target].ty;
                        if ty_is_mut_outparam_carrier(tcx, target_ty) {
                            let arg_idx = target.index() - 1;
                            if arg_idx < 64 {
                                analysis.guard_args_mask |= 1u64 << arg_idx;
                            }
                        }
                    }
                }
            }
            if call_effect.taint_tls_arg_mask & (1 << index) != 0
                && let Some(place) = args[index].node.place()
            {
                let mut tainted = SmallVec::<[Local; 4]>::new();
                tainted.push(place.local);
                tainted.extend(state.closure_upvars[place.local].iter().copied());
                state.mut_ref_targets[place.local].for_each(|target| {
                    tainted.push(target);
                    tainted.extend(state.closure_upvars[target].iter().copied());
                });
                if matches!(body.local_decls[place.local].ty.kind(), ty::Closure(..) | ty::Coroutine(..)) {
                    let dep_mask = state.arg_dep_masks[place.local];
                    for arg_idx in 0..body.arg_count.min(64) {
                        if dep_mask & (1u64 << arg_idx) != 0 {
                            let arg_local = Local::from_usize(arg_idx + 1);
                            if ty_is_mut_outparam_carrier(tcx, body.local_decls[arg_local].ty) {
                                analysis.tls_args_mask |= 1u64 << arg_idx;
                            }
                        }
                    }
                }
                for target in tainted {
                    set_origin(&mut state.ptr_origin, &mut analysis.dirty_origins, &mut analysis.tls_origins, target, PointerOrigin::Tls);
                    set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, target, ALL_FIELDS);
                    if target.index() >= 1 && target.index() <= body.arg_count {
                        let target_ty = body.local_decls[target].ty;
                        if ty_is_mut_outparam_carrier(tcx, target_ty) {
                            let arg_idx = target.index() - 1;
                            if arg_idx < 64 {
                                analysis.tls_args_mask |= 1u64 << arg_idx;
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
        let ptr_copy_transfer =
            def_id.and_then(|did| super::intrinsics::ptr_copy_transfer(tcx, did));
        let pointer_intrinsic = ptr_copy_transfer.is_some()
            || intrinsic_name.as_ref().is_some_and(|name| {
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
        if let Some(transfer) = ptr_copy_transfer {
            let mut propagate_copy = |src_idx: usize, dst_idx: usize| {
                let (Some(src), Some(dst)) = (args.get(src_idx), args.get(dst_idx)) else {
                    return;
                };
                let src_origin = flow_operand_origin_deref(
                    tcx,
                    env,
                    body,
                    &src.node,
                    &analysis.current_guard_fields,
                    state,
                );
                let src_guard = flow_operand_has_guard(
                    tcx,
                    env,
                    instance,
                    body,
                    &src.node,
                    &analysis.current_guard_fields,
                    summaries,
                    state,
                    &DropReleaseCache::new(&analysis.drop_release_cache),
                ) || src.node.place().is_some_and(|place| {
                    let targets = state.mut_ref_targets[place.local].clone();
                    let mut found = false;
                    targets.for_each(|target| found |= state.guard_owned.contains(target));
                    found
                });
                let dst_origin = flow_operand_origin_deref(
                    tcx,
                    env,
                    body,
                    &dst.node,
                    &analysis.current_guard_fields,
                    state,
                );
                let src_mask = operand_arg_dep_mask(&src.node, state);
                let dst_mask = operand_arg_dep_mask(&dst.node, state);
                record_arg_to_arg(
                    tcx,
                    env,
                    body,
                    &mut analysis.arg_to_arg_matrix,
                    dst_mask,
                    src_mask,
                );
                if let Some(place) = dst.node.place() {
                    if state.arg_dep_masks[place.local] | src_mask
                        != state.arg_dep_masks[place.local]
                    {
                        state.arg_dep_masks[place.local] |= src_mask;
                        changed = true;
                    }
                    let targets = state.mut_ref_targets[place.local].clone();
                    targets.for_each(|target| {
                        if state.arg_dep_masks[target] | src_mask != state.arg_dep_masks[target] {
                            state.arg_dep_masks[target] |= src_mask;
                            changed = true;
                        }
                    });
                    for &upvar in &state.closure_upvars[place.local] {
                        if state.arg_dep_masks[upvar] | src_mask != state.arg_dep_masks[upvar] {
                            state.arg_dep_masks[upvar] |= src_mask;
                            changed = true;
                        }
                    }
                }
                if (src_origin == PointerOrigin::Tls || src_guard)
                    && let Some(place) = dst.node.place()
                {
                    let mut targets = SmallVec::<[Local; 4]>::new();
                    targets.push(place.local);
                    state.mut_ref_targets[place.local]
                        .for_each(|target| targets.push(target));
                    for target in targets {
                        set_origin(
                            &mut state.ptr_origin,
                            &mut analysis.dirty_origins,
                            &mut analysis.tls_origins,
                            target,
                            src_origin,
                        );
                        set_guard_fields(
                            &mut analysis.current_guard_fields,
                            &mut analysis.dirty_fields,
                            target,
                            ALL_FIELDS,
                        );
                        if src_guard {
                            state.taint_target_with_guard(target);
                        }
                        if target.index() >= 1
                            && target.index() <= body.arg_count
                            && ty_is_mut_outparam_carrier(tcx, body.local_decls[target].ty)
                        {
                            let arg_index = target.index() - 1;
                            if arg_index < 64 {
                                if src_origin == PointerOrigin::Tls {
                                    analysis.tls_args_mask |= 1u64 << arg_index;
                                }
                                if src_guard {
                                    analysis.guard_args_mask |= 1u64 << arg_index;
                                }
                            }
                        }
                    }
                }
                if src_origin >= PointerOrigin::UnknownRaw
                    || dst_origin >= PointerOrigin::UnknownRaw
                {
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
                }
            };
            match transfer {
                super::intrinsics::PtrCopyTransfer::SrcToDst { src, dst } => {
                    propagate_copy(src, dst);
                }
                super::intrinsics::PtrCopyTransfer::Bidirectional { a, b } => {
                    propagate_copy(a, b);
                    propagate_copy(b, a);
                }
            }
        }
        let safe_pointer_op = pointer_intrinsic
            && args.iter().all(|arg| {
                flow_operand_origin(tcx, env, body, &arg.node, &analysis.current_guard_fields, state)
                    == PointerOrigin::SafePrivate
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
        }
    } else if !matches!(func_ty.kind(), ty::FnDef(..)) {
        if !diverges && !noinline {
            analysis.has_loop_or_opaque_call = true;
        }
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
        } else if flow_operand_origin(tcx, env, body, func, &analysis.current_guard_fields, state)
            >= PointerOrigin::UnknownRaw
        {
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
        if !diverges && !noinline {
            analysis.has_loop_or_opaque_call = true;
        }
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
    let reads_tls_indexed_non_send_ref = !state.tls_value_locals.is_empty()
        && args.iter().any(|arg| {
            arg.node
                .place()
                .is_some_and(|place| state.tls_value_locals.contains(place.local))
        })
        && ty_contains_non_send_shared_ref(tcx, env, destination_ty);
    if reads_tls_indexed_non_send_ref {
        set_origin(
            &mut state.ptr_origin,
            &mut analysis.dirty_origins,
            &mut analysis.tls_origins,
            destination.local,
            PointerOrigin::Tls,
        );
        dest_got_obligation = true;
        analysis.has_tls_value_read = true;
    }
    if destination.projection.is_empty() {
        set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, destination.local, if dest_got_obligation { ALL_FIELDS } else { 0 });
    } else if let Some(field) = top_level_field(body, destination) {
        if dest_got_obligation {
            let mask = if field >= 63 {
                ALL_FIELDS
            } else {
                analysis.current_guard_fields[destination.local] | (1u64 << field)
            };
            set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, destination.local, mask);
        } else if exact_top_level_field(body, destination).is_some() && field < 63 {
            clear_guard_field(
                tcx,
                env,
                instance,
                body,
                destination.local,
                field,
                summaries,
                &mut analysis.current_guard_fields,
                &mut analysis.dirty_fields,
                &mut state.guard_owned,
                &mut state.ptr_origin,
                &mut analysis.dirty_origins,
                &mut analysis.tls_origins,
                DropReleaseCache::new(&analysis.drop_release_cache),
            );
        }
    } else if dest_got_obligation {
        set_guard_fields(&mut analysis.current_guard_fields, &mut analysis.dirty_fields, destination.local, ALL_FIELDS);
    }

    changed
}

pub(super) fn propagate_arg_to_return<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
    mask: u64,
    args: &[Spanned<Operand<'tcx>>],
    destination: Place<'tcx>,
    destination_ty: Ty<'tcx>,
    state: &mut AbstractState,
    fields: &IndexVec<Local, u64>,
    dirty_origins: &mut DenseBitSet<Local>,
    tls_origins: &mut DenseBitSet<Local>,
    drop_release_cache: &DropReleaseCache<'_, 'tcx>,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    locally_acquired_guards: &mut DenseBitSet<Local>,
) -> (bool, bool) {
    let destination_is_guard_free =
        place_is_preempt_guard_free(tcx, env, body, destination, state);
    let destination_is_preempt_value =
        place_is_preempt_value(tcx, env, body, destination, state);
    let can_carry = matches!(destination_ty.kind(), ty::Ref(..) | ty::RawPtr(..))
        || ptr_like_pointee(tcx, destination_ty, 0).is_some()
        || ty_contains_fn_ptr(tcx, destination_ty)
        || !destination_is_preempt_value
        || !destination_is_guard_free;
    let mut changed = false;
    let mut dest_got_obligation = false;
    for index in 0..args.len().min(64) {
        if mask & (1 << index) == 0 {
            continue;
        }
        if let Some(place) = args[index].node.place() {
            if state.tls_value_locals.contains(place.local)
                && ty_is_tls_index_key(tcx, env, destination_ty)
                && state.tls_value_locals.insert(destination.local)
            {
                changed = true;
            }
            let src_ty = body.local_decls[place.local].ty;
            let is_pin_ty = |ty: Ty<'tcx>| {
                matches!(
                    ty.kind(),
                    ty::Adt(adt, _) if tcx.is_lang_item(adt.did(), rustc_attr_ir::LangItem::Pin)
                )
            };
            if (is_pin_ty(destination_ty) || is_pin_ty(src_ty))
                && ty_is_mut_outparam_carrier(tcx, destination_ty)
            {
                let targets = state.mut_ref_targets[place.local].clone();
                changed |= state.mut_ref_targets[destination.local]
                    .extend_from(&targets, body.local_decls.len());
                if ty_is_mut_outparam_carrier(tcx, src_ty) {
                    changed |= state.mut_ref_targets[destination.local]
                        .insert(place.local, body.local_decls.len());
                }
            }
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
                && (state.arg_raw_ptr.contains(place.local)
                    || (matches!(destination_ty.kind(), ty::RawPtr(..))
                        && state.arg_ref_locals.contains(place.local)))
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
            let origin = flow_operand_origin(tcx, env, body, &args[index].node, fields, state);
            if origin == PointerOrigin::Tls
                || (origin == PointerOrigin::UnknownRaw
                    && ty_can_carry_unknown_raw(tcx, env, destination_ty))
            {
                set_origin(
                    &mut state.ptr_origin,
                    dirty_origins,
                    tls_origins,
                    destination.local,
                    origin,
                );
                if origin == PointerOrigin::Tls {
                    dest_got_obligation = true;
                }
            }
            if !borrowed_guard_deref
                && flow_operand_has_guard(
                    tcx,
                    env,
                    instance,
                    body,
                    &args[index].node,
                    fields,
                    summaries,
                    state,
                    drop_release_cache,
                )
            {
                state.taint_target_with_guard(destination.local);
                dest_got_obligation = true;
                if args[index]
                    .node
                    .place()
                    .is_some_and(|place| locally_acquired_guards.contains(place.local))
                {
                    changed |= locally_acquired_guards.insert(destination.local);
                }
            }
        }
    }
    (changed, dest_got_obligation)
}
