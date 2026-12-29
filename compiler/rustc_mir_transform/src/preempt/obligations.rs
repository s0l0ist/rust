use rustc_attr_ir::InlineAttr;
use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_index::IndexVec;
use rustc_index::bit_set::DenseBitSet;
use rustc_middle::middle::preempt::{
    BodyEffect, DeferralCauseKind, PreemptSummary, PreemptTyProps, SummaryFlags,
    has_preempt_uninstrumented_attr, is_preempt_runtime_attr,
    preempt_root_kind,
};
use rustc_middle::mir::*;
use rustc_middle::ty::{self, Instance, Ty, TyCtxt, TypingEnv};

use super::analysis::{AnalysisState, args_instance, mark_deferred};
use super::domains::{
    SyncTargetSet, operand_sync_targets, place_sync_targets, transfer_block_liveness_backward,
};
use super::intrinsics::call_atomic_ordering_flags;
use super::provenance::propagate_body_fixed_point;
use super::sync_locks::{
    SyncTarget, SyncTargetBase, acquire_reaches_without_release,
    ty_is_excluded_refcount_wrapper,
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

pub(super) fn is_refcount_alloc_method<'tcx>(
    tcx: TyCtxt<'tcx>,
    _env: TypingEnv<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
) -> bool {
    let def_id = instance.def_id();
    if tcx.crate_name(def_id.krate) == rustc_span::sym::alloc {
        let path = tcx.def_path(def_id);
        let mut modules = path.data.iter().filter_map(|elem| match elem.data {
            rustc_hir::definitions::DefPathData::TypeNs(s) => Some(s),
            _ => None,
        });
        if modules.next().is_some_and(|s| s.as_str() == "rcs")
            && modules.next().is_some_and(|s| matches!(s.as_str(), "arc" | "rc"))
        {
            return true;
        }
        if let Some(first_arg) = body.args_iter().next() {
            let self_ty = body.local_decls[first_arg].ty.peel_refs();
            if self_ty.preempt_ty_props(tcx).contains(PreemptTyProps::IS_REFCOUNT_WRAPPER) {
                return true;
            }
        }
    }
    false
}

pub(super) fn record_locally_acquired_guard(
    body: &Body<'_>,
    local: Local,
    locally_acquired_guards: &mut DenseBitSet<Local>,
    unacquired_candidate_releases: &mut DenseBitSet<BasicBlock>,
) {
    locally_acquired_guards.insert(local);
    for (bb, block) in body.basic_blocks.iter_enumerated() {
        if let TerminatorKind::Drop { place, .. } = &block.terminator.kind
            && place.local == local
        {
            unacquired_candidate_releases.remove(bb);
        }
    }
}

fn ty_is_coroutine_state_root<'tcx>(tcx: TyCtxt<'tcx>, mut ty: Ty<'tcx>) -> bool {
    loop {
        ty = ty.peel_refs();
        match ty.kind() {
            ty::Coroutine(..) => return true,
            ty::Adt(adt, args) if tcx.is_lang_item(adt.did(), rustc_attr_ir::LangItem::Pin) => {
                let Some(inner) = args.types().next() else {
                    return false;
                };
                ty = inner;
            }
            _ => return false,
        }
    }
}

pub(super) fn analyze_sync_targets_and_guards<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    analysis: &mut AnalysisState<'tcx>,
) -> Vec<(BasicBlock, BasicBlock)> {
    let local_count = body.local_decls.len();
    let mut local_targets = IndexVec::from_elem_n(SyncTargetSet::default(), local_count);
    for (local, decl) in body.local_decls.iter_enumerated() {
        if let ClearCrossCrate::Set(info) = &decl.local_info
            && let LocalInfo::StaticRef { def_id, is_thread_local: false } = **info
        {
            local_targets[local].insert(SyncTarget::new(SyncTargetBase::Static(def_id, 0)));
        }
    }
    for (idx, local) in body.args_iter().enumerate() {
        if idx < 64 {
            let base = SyncTargetBase::Arg(idx as u8);
            let target = if ty_is_coroutine_state_root(tcx, body.local_decls[local].ty) {
                SyncTarget::new_exact_root(base)
            } else {
                SyncTarget::new(base)
            };
            local_targets[local].insert(target);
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
    let mut local_only_releases = Vec::new();
    for rel_bb in analysis.unacquired_candidate_releases.iter() {
        let targets = rel_targets[rel_bb];
        if !targets.is_empty()
            && targets.iter().all(|target| matches!(target.base, SyncTargetBase::Local(_)))
        {
            local_only_releases.push(rel_bb);
        }
    }
    for rel_bb in local_only_releases {
        analysis.unacquired_candidate_releases.remove(rel_bb);
    }
    if analysis.sync_acquire_blocks.is_empty() {
        return Vec::new();
    }
    let call_def_info = |bb: BasicBlock| -> Option<(rustc_hir::def_id::DefId, bool)> {
        let TerminatorKind::Call { func, args, .. } = &body.basic_blocks[bb].terminator.kind else {
            return None;
        };
        let ty::FnDef(did, _) = func.ty(&body.local_decls, tcx).kind() else {
            return None;
        };
        let is_atomic = call_atomic_ordering_flags(tcx, body, did, args).is_some();
        Some((did, is_atomic))
    };
    let empty_blocks = DenseBitSet::new_empty(body.basic_blocks.len());
    let mut paired = Vec::new();
    for &(acq_bb, acq_targets) in &acq_entries {
        let acq_info = call_def_info(acq_bb);
        let acq_also_releases = analysis.sync_release_blocks.contains(acq_bb);
        for rel_bb in analysis.call_sync_release_blocks.iter() {
            if rel_bb == acq_bb || !acq_targets.matches_any(&rel_targets[rel_bb]) {
                continue;
            }
            let rel_info = call_def_info(rel_bb);
            if let (Some((acq_did, false)), Some((rel_did, false))) = (acq_info, rel_info) {
                if acq_did == rel_did {
                    continue;
                }
                if acq_also_releases && analysis.sync_acquire_blocks.contains(rel_bb) {
                    continue;
                }
            }
            if acquire_reaches_without_release(body, acq_bb, rel_bb, &empty_blocks) {
                paired.push((acq_bb, rel_bb));
            }
        }
    }

    let mut blocking_releases_by_acq = Vec::with_capacity(acq_entries.len());
    for &(acq_bb, acq_targets) in &acq_entries {
        let has_paired_releases = paired.iter().any(|(paired_acq, _)| *paired_acq == acq_bb);
        let mut blocking_releases = if has_paired_releases {
            DenseBitSet::new_empty(body.basic_blocks.len())
        } else {
            analysis.sync_release_blocks.clone()
        };
        if has_paired_releases {
            for &(paired_acq, rel_bb) in &paired {
                if paired_acq == acq_bb && !analysis.sync_acquire_blocks.contains(rel_bb) {
                    blocking_releases.insert(rel_bb);
                }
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
            let (dst, _) = &**assign;
            if !dst.projection.is_empty() {
                continue;
            }
            promoted_any |= promote_sync_guard_local(
                tcx,
                env,
                body,
                summaries,
                instance,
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
                instance,
                bb_ctor,
                destination.local,
                &local_targets,
                &blocking_releases_by_acq,
                analysis,
            );
        }
    }
    if promoted_any {
        propagate_body_fixed_point(tcx, env, instance, body, summaries, analysis);
    }
    // Pair an acquire block with `TerminatorKind::Drop` only when the dropped
    // local is a freshly promoted or owned guard (never a pre-existing handle
    // such as a channel `Sender` dropped at function or coroutine exit).
    for &(acq_bb, acq_targets) in &acq_entries {
        for rel_bb in analysis.drop_sync_release_blocks.iter() {
            if rel_bb == acq_bb || !acq_targets.matches_any(&rel_targets[rel_bb]) {
                continue;
            }
            let TerminatorKind::Drop { place, .. } = &body.basic_blocks[rel_bb].terminator.kind
            else {
                continue;
            };
            let is_promoted_guard = analysis.locally_acquired_guards.contains(place.local)
                || (place.local.index() > body.arg_count
                    && analysis.domains.guard_owned.contains(place.local));
            if is_promoted_guard
                && acquire_reaches_without_release(body, acq_bb, rel_bb, &empty_blocks)
            {
                paired.push((acq_bb, rel_bb));
            }
        }
    }
    paired
}

pub(super) fn promote_sync_guard_local<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
    instance: Instance<'tcx>,
    bb_ctor: BasicBlock,
    local: Local,
    local_targets: &IndexVec<Local, SyncTargetSet>,
    blocking_releases_by_acq: &[(BasicBlock, SyncTargetSet, DenseBitSet<BasicBlock>)],
    analysis: &mut AnalysisState<'tcx>,
) -> bool {
    let ty = body.local_decls[local].ty;
    if local.index() <= body.arg_count
        || analysis.domains.guard_owned.contains(local)
        || !analysis.domains.local_needs_drop(tcx, env, body, local)
        || ty_is_excluded_refcount_wrapper(tcx, env, ty)
    {
        return false;
    }
    let guard_targets = local_targets[local];
    if guard_targets.is_empty() {
        return false;
    }
    if !analysis.drop_ty_has_unacquired_release(tcx, env, ty, instance, summaries) {
        return false;
    }
    if !blocking_releases_by_acq.iter().any(|(acq_bb, acq_targets, blocking_releases)| {
        acq_targets.matches_any(&guard_targets)
            && acquire_reaches_without_release(body, *acq_bb, bb_ctor, blocking_releases)
    }) {
        return false;
    }

    analysis.domains.guard_owned.insert(local);
    if !analysis.promoted_guard_defs.contains(&(bb_ctor, local)) {
        analysis.promoted_guard_defs.push((bb_ctor, local));
    }
    record_locally_acquired_guard(
        body,
        local,
        &mut analysis.locally_acquired_guards,
        &mut analysis.unacquired_candidate_releases,
    );
    let targets = analysis.domains.mut_ref_targets[local].clone();
    targets.for_each(|target| {
        analysis.domains.guard_owned.insert(target);
        if !analysis.promoted_guard_defs.contains(&(bb_ctor, target)) {
            analysis.promoted_guard_defs.push((bb_ctor, target));
        }
    });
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
    if !tcx.sess.opts.unstable_opts.preempt_mode.emits_async_safepoints()
        || tcx.sess.opts.optimize == rustc_session::config::OptLevel::No
        || tcx.sess.opts.unstable_opts.preempt_emit_causes
        || matches!(
            instance.def,
            ty::InstanceKind::Shim(ty::ShimKind::Reify(
                _,
                Some(ty::ReifyReason::PreemptIndirect { .. })
            ))
        )
        || summary.body_effect != BodyEffect::SelfContainedDeferred
        || summary.has_any_return_obligation()
        || summary.is_runtime_internal()
        || summary.is_boundary()
        || summary.flags.contains(SummaryFlags::RETURNS_UNKNOWN_RAW)
        || summary.unknown_raw_args_mask != 0
        || summary.flags.contains(SummaryFlags::STORES_ARG_TO_UPVAR)
        || summary.flags.contains(SummaryFlags::HAS_UNRELEASED_ACQUIRE)
        || summary.flags.contains(SummaryFlags::HAS_UNACQUIRED_RELEASE)
    {
        return false;
    }

    let is_tls_root = preempt_root_kind(tcx, instance.def_id())
        == Some(rustc_middle::middle::preempt::PreemptRootKind::Tls);
    body_is_pure_tls_leaf(tcx, instance, body, is_tls_root, 0, &mut FxHashSet::default())
}

pub(super) fn body_is_pure_tls_leaf<'tcx>(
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

pub(super) fn body_is_pure_tls_leaf_inner<'tcx>(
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
                                || super::intrinsics::is_atomic_rmw(name.as_str())
                                || name.as_str() == "atomic_fence"
                                || name.as_str().starts_with("atomic_singlethreadfence")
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
                if matches!(
                    target_callee.def,
                    ty::InstanceKind::Virtual(..)
                        | ty::InstanceKind::Intrinsic(..)
                        | ty::InstanceKind::LlvmIntrinsic(..)
                )
                    || tcx.is_foreign_item(target_def_id)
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

pub(super) fn mark_live_obligations(body: &Body<'_>, analysis: &mut AnalysisState<'_>) {
    let Some(flow) = &analysis.flow else { return };
    if !flow.any_obligation {
        return;
    }
    let count = body.basic_blocks.len();
    let local_count = body.local_decls.len();
    let mut live_in = IndexVec::from_fn_n(|_| DenseBitSet::new_empty(local_count), count);
    let mut live_out = IndexVec::from_fn_n(|_| DenseBitSet::new_empty(local_count), count);
    let mut next_out = DenseBitSet::new_empty(local_count);
    let mut next_in = DenseBitSet::new_empty(local_count);
    let rpo: Vec<_> = body.basic_blocks.reverse_postorder().iter().copied().collect();

    for _ in 0..count.saturating_mul(local_count).saturating_add(1) {
        let mut changed = false;
        for &bb in rpo.iter().rev() {
            let block = &body.basic_blocks[bb];
            next_out.clear();
            for successor in block.terminator.successors() {
                if !block.is_cleanup && body.basic_blocks[successor].is_cleanup {
                    continue;
                }
                next_out.union(&live_in[successor]);
            }
            next_in.clone_from(&next_out);
            transfer_block_liveness_backward(block, &mut next_in);
            if live_out[bb] != next_out || live_in[bb] != next_in {
                live_out[bb].clone_from(&next_out);
                live_in[bb].clone_from(&next_in);
                changed = true;
            }
        }
        if !analysis.has_backedge {
            break;
        }
        if !changed {
            break;
        }
    }

    for bb in body.basic_blocks.indices() {
        if body.basic_blocks[bb].is_cleanup {
            continue;
        }
        let live_in_obligation = flow.block_obligation_in[bb]
            .iter()
            .any(|&local| live_in[bb].contains(local));
        let live_out_obligation = flow.block_obligation_out[bb]
            .iter()
            .any(|&local| live_out[bb].contains(local));
        if live_in_obligation || live_out_obligation || !flow.block_obligation_defined[bb].is_empty() {
            analysis.term_deferred[bb] = true;
            mark_local!(analysis, bb, DeferralCauseKind::UnsafeNonPriv, body.span);
        }
    }
}

pub(super) fn mark_thread_id_branches(body: &Body<'_>, analysis: &mut AnalysisState<'_>) {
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

pub(super) fn poison_reaches_return(body: &Body<'_>, poison: &DenseBitSet<BasicBlock>) -> bool {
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
        if matches!(
            block.terminator.kind,
            TerminatorKind::Return | TerminatorKind::TailCall { .. }
        ) {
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
