use rustc_data_structures::fingerprint::Fingerprint;
use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_data_structures::stable_hash::{StableHash, StableHasher};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{CrateNum, DefId, LOCAL_CRATE, LocalDefId};
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::middle::preempt::{
    BodyEffect, DeferralCauseKind, FnRole, PreemptSummary, PreemptTyProps, SummaryFlags,
    has_preempt_uninstrumented_attr, is_preempt_boundary_attr, is_preempt_runtime_attr,
    is_preempt_uninstrumented_trampoline, preempt_root_kind,
};
use rustc_middle::mir::*;
use rustc_middle::ty::{self, Instance, Ty, TyCtxt, TypeVisitableExt, TypingEnv};
use rustc_index::{IndexVec, bit_set::DenseBitSet};
use smallvec::SmallVec;
use std::ops::Deref;

use super::compose::{
    CallbackBoundaryKind, CallbackFlow, boundary_callback_arg_mask, compose_callback_into_boundary,
};
pub(crate) use super::intrinsics::{
    def_id_is_pure_intrinsic, is_pure_llvm_intrinsic, is_pure_register_intrinsic,
};
use super::intrinsics::{
    atomic_intrinsic_ordering_flags, is_atomic_rmw, rustc_intrinsic_requires_caller,
};
use super::domains::{
    SmallLocalSet, ptr_like_pointee, ty_can_carry_unknown_raw, ty_contains_fn_ptr,
    ty_contains_ptr_or_ref, ty_is_mut_outparam_carrier,
};

enum MaybeOwnedBody<'tcx> {
    Borrowed(&'tcx Body<'tcx>),
    Owned(Body<'tcx>),
}

impl<'tcx> Deref for MaybeOwnedBody<'tcx> {
    type Target = Body<'tcx>;

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Borrowed(body) => body,
            Self::Owned(body) => body,
        }
    }
}

#[inline]
fn instance_needs_mir_instantiation<'tcx>(instance: Instance<'tcx>) -> bool {
    instance.args.non_erasable_generics().next().is_some()
}

fn instance_body<'tcx>(tcx: TyCtxt<'tcx>, instance: Instance<'tcx>) -> MaybeOwnedBody<'tcx> {
    if !instance_needs_mir_instantiation(instance) {
        MaybeOwnedBody::Borrowed(tcx.instance_mir(instance.def))
    } else {
        MaybeOwnedBody::Owned(fully_monomorphized_body(tcx, instance))
    }
}

fn leaf_summary<'tcx>(tcx: TyCtxt<'tcx>, instance: Instance<'tcx>) -> Option<PreemptSummary> {
    if let Some(summary) = special_summary(tcx, instance) {
        if !summary.is_boundary()
            && preempt_root_kind(tcx, instance.def_id())
                != Some(rustc_middle::middle::preempt::PreemptRootKind::Tls)
        {
            return Some(summary);
        }
        return None;
    }
    let def_id = instance.def_id();
    if !matches!(instance.def, ty::InstanceKind::Shim(_)) && !tcx.is_mir_available(def_id) {
        let mut summary = if def_id.is_local() {
            PreemptSummary::requires_caller(DeferralCauseKind::MissingCrateMetadata)
        } else {
            tcx.preempt_export_summary(def_id)
        };
        summary.flags.insert(SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL);
        return Some(summary);
    }
    None
}

fn callback_boundary_kind<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    base: PreemptSummary,
) -> Option<CallbackBoundaryKind> {
    if base.is_boundary() {
        Some(CallbackBoundaryKind::Trampoline)
    } else if preempt_root_kind(tcx, instance.def_id())
        == Some(rustc_middle::middle::preempt::PreemptRootKind::Tls)
    {
        Some(CallbackBoundaryKind::TlsRoot)
    } else {
        None
    }
}

fn compose_callback_node<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    base: PreemptSummary,
    current: PreemptSummary,
    kind: CallbackBoundaryKind,
    callees: &[Instance<'tcx>],
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
) -> PreemptSummary {
    let mut next = current;
    if kind == CallbackBoundaryKind::TlsRoot {
        next.role = FnRole::Normal;
        for &callee in callees {
            if let Some(callee_summary) = summaries.get(&callee).copied() {
                if callee_summary.flags.contains(SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL)
                    || callee_summary.body_effect == BodyEffect::RequiresCallerDeferral
                {
                    next.flags.insert(SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL);
                }
                let arg_mask = boundary_callback_arg_mask(tcx, instance, callee);
                next = compose_callback_into_boundary(
                    base,
                    next,
                    kind,
                    callee_summary,
                    CallbackFlow::uniform(arg_mask, true),
                );
            }
        }
    } else {
        let edges = trampoline_call_edges(tcx, instance);
        let mut any_edge_returns_guard = false;
        let mut any_edge_returns_tls = false;
        let mut stores_upvar_arg_mask = 0u64;
        for edge in edges {
            if let Some(callee_summary) = summaries.get(&edge.callee).copied() {
                if callee_summary.flags.contains(SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL)
                    || callee_summary.body_effect == BodyEffect::RequiresCallerDeferral
                {
                    next.flags.insert(SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL);
                }
                if callee_summary.flags.contains(SummaryFlags::RETURNS_GUARD) {
                    any_edge_returns_guard = true;
                }
                if callee_summary.flags.contains(SummaryFlags::RETURNS_TLS_ORIGIN) {
                    any_edge_returns_tls = true;
                }
                if callee_summary.flags.contains(SummaryFlags::STORES_ARG_TO_UPVAR) {
                    let mask = match &edge.arg_param_masks {
                        Some(masks) => masks.first().copied().unwrap_or(0) | edge.fallback_arg_mask,
                        None => edge.fallback_arg_mask,
                    };
                    stores_upvar_arg_mask |= mask;
                }
                let flow = match &edge.arg_param_masks {
                    Some(masks) => CallbackFlow::mapped(
                        callee_summary,
                        masks,
                        edge.arg_reaches_return_mask,
                        edge.fallback_arg_mask,
                        edge.reaches_return,
                    ),
                    None => CallbackFlow::uniform(edge.fallback_arg_mask, edge.reaches_return),
                };
                next = compose_callback_into_boundary(base, next, kind, callee_summary, flow);
            }
        }
        if stores_upvar_arg_mask != 0 {
            if any_edge_returns_guard {
                next.guard_args_mask |= stores_upvar_arg_mask;
            }
            if any_edge_returns_tls {
                next.tls_args_mask |= stores_upvar_arg_mask;
            }
        }
    }
    if tcx.is_mir_available(instance.def_id()) {
        let body = instance_body(tcx, instance);
        if super::analysis::cfg_has_backedge(&body)
            || body.basic_blocks.iter().any(|block| {
                matches!(block.terminator.kind, TerminatorKind::InlineAsm { .. })
                    || matches!(block.terminator.kind, TerminatorKind::Call { ref func, .. }
                        if !matches!(func.ty(&body.local_decls, tcx).kind(), ty::FnDef(..)))
            })
        {
            next.flags.insert(SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL);
        }
    }
    next
}

fn finalize_tls_root_leaf<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    mut summary: PreemptSummary,
) -> PreemptSummary {
    if summary.role == FnRole::Normal
        && summary.body_effect == BodyEffect::SelfContainedDeferred
        && !summary.has_any_return_obligation()
        && tcx.is_mir_available(instance.def_id())
    {
        let body = instance_body(tcx, instance);
        if super::analysis::is_section_protected_tls_leaf(tcx, instance, &body, summary) {
            summary.role = FnRole::SectionLeaf;
        }
    }
    summary
}

fn discover_root_scc<'tcx>(
    tcx: TyCtxt<'tcx>,
    root: Instance<'tcx>,
    root_callees: &[Instance<'tcx>],
) -> Option<Vec<Instance<'tcx>>> {
    let anchor = deepest_crate_in_instance(tcx, root);
    let can_expand = |instance: Instance<'tcx>| -> bool {
        if matches!(
            instance.def,
            ty::InstanceKind::Shim(ty::ShimKind::Reify(
                _,
                Some(ty::ReifyReason::PreemptIndirect { .. }),
            ))
        ) {
            return false;
        }
        leaf_summary(tcx, instance).is_none() && instance_can_reach_crate(tcx, instance, anchor)
    };

    if !root_callees.iter().any(|&callee| callee == root || can_expand(callee)) {
        return None;
    }

    let mut visited = FxHashSet::default();
    let mut seen = FxHashSet::default();
    let mut stack = Vec::new();
    let mut root_in_cycle = false;
    for &callee in root_callees {
        if callee == root {
            root_in_cycle = true;
        } else if seen.insert(callee) && can_expand(callee) {
            visited.insert(callee);
            stack.push(callee);
        }
    }
    while let Some(node) = stack.pop() {
        for &callee in tcx.preempt_direct_callees(node) {
            if callee == root {
                root_in_cycle = true;
            } else if seen.insert(callee) && can_expand(callee) {
                visited.insert(callee);
                stack.push(callee);
            }
        }
    }
    if !root_in_cycle {
        return None;
    }

    // `root` lies on a cycle; run Tarjan SCC on the lightweight visited set
    // to isolate only the strongly connected component containing `root`.
    visited.insert(root);
    let mut index = FxHashMap::default();
    let mut low = FxHashMap::default();
    let mut tarjan_stack = Vec::new();
    let mut on_stack = FxHashSet::default();
    let mut root_scc = None;
    let mut next_idx = 0usize;

    fn strong_connect<'tcx>(
        tcx: TyCtxt<'tcx>,
        instance: Instance<'tcx>,
        root: Instance<'tcx>,
        visited: &FxHashSet<Instance<'tcx>>,
        next_idx: &mut usize,
        index: &mut FxHashMap<Instance<'tcx>, usize>,
        low: &mut FxHashMap<Instance<'tcx>, usize>,
        stack: &mut Vec<Instance<'tcx>>,
        on_stack: &mut FxHashSet<Instance<'tcx>>,
        root_scc: &mut Option<Vec<Instance<'tcx>>>,
    ) {
        let current = *next_idx;
        *next_idx += 1;
        index.insert(instance, current);
        low.insert(instance, current);
        stack.push(instance);
        on_stack.insert(instance);
        for &callee in tcx.preempt_direct_callees(instance) {
            if !visited.contains(&callee) {
                continue;
            }
            if !index.contains_key(&callee) {
                strong_connect(
                    tcx, callee, root, visited, next_idx, index, low, stack, on_stack, root_scc,
                );
                let value = low[&instance].min(low[&callee]);
                low.insert(instance, value);
            } else if on_stack.contains(&callee) {
                let value = low[&instance].min(index[&callee]);
                low.insert(instance, value);
            }
        }
        if low[&instance] == index[&instance] {
            let mut component = Vec::new();
            let mut contains_root = false;
            loop {
                let member = stack.pop().unwrap();
                on_stack.remove(&member);
                if member == root {
                    contains_root = true;
                }
                component.push(member);
                if member == instance {
                    break;
                }
            }
            if contains_root {
                *root_scc = Some(component);
            }
        }
    }

    strong_connect(
        tcx,
        root,
        root,
        &visited,
        &mut next_idx,
        &mut index,
        &mut low,
        &mut tarjan_stack,
        &mut on_stack,
        &mut root_scc,
    );
    root_scc
}

pub(crate) fn is_naked_fn(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn)
        && tcx.codegen_fn_attrs(def_id).flags.contains(CodegenFnAttrFlags::NAKED)
}

pub(crate) fn compute_preempt_mono_summary<'tcx>(
    tcx: TyCtxt<'tcx>,
    root: Instance<'tcx>,
) -> PreemptSummary {
    let summary = compute_preempt_mono_summary_inner(tcx, root);
    strip_refcount_drop_release(tcx, root, summary)
}

fn compute_preempt_mono_summary_inner<'tcx>(
    tcx: TyCtxt<'tcx>,
    root: Instance<'tcx>,
) -> PreemptSummary {
    if !tcx.sess.opts.unstable_opts.preempt_mode.is_enabled() {
        return PreemptSummary::preemptible();
    }
    if let Some(summary) = leaf_summary(tcx, root) {
        return summary;
    }
    let root_callees = tcx.preempt_direct_callees(root);
    if root_callees.is_empty() {
        if let Some(base) = special_summary(tcx, root) {
            if callback_boundary_kind(tcx, root, base) == Some(CallbackBoundaryKind::TlsRoot) {
                return finalize_tls_root_leaf(tcx, root, base);
            }
            return base;
        }
        let body = instance_body(tcx, root);
        return super::analysis::analyze_summary(tcx, root, &body, &FxHashMap::default());
    }

    let Some(component) = discover_root_scc(tcx, root, root_callees) else {
        // Acyclic singleton SCC: delegate every direct callee to the cached
        // `preempt_mono_summary` query and analyze `root` once.
        let mut summaries =
            FxHashMap::with_capacity_and_hasher(root_callees.len(), Default::default());
        for &callee in root_callees {
            summaries.insert(callee, tcx.preempt_mono_summary(callee));
        }
        if let Some(base) = special_summary(tcx, root)
            && let Some(kind) = callback_boundary_kind(tcx, root, base)
        {
            let mut summary =
                compose_callback_node(tcx, root, base, base, kind, root_callees, &summaries);
            if kind == CallbackBoundaryKind::TlsRoot {
                summary = finalize_tls_root_leaf(tcx, root, summary);
            }
            return summary;
        }
        let body = instance_body(tcx, root);
        return super::analysis::analyze_summary(tcx, root, &body, &summaries);
    };

    if component.len() > 1 {
        let canonical_rep = component
            .iter()
            .copied()
            .min_by_key(|&member| instance_sort_key(tcx, member))
            .unwrap_or(root);
        let scc_summaries = tcx.preempt_scc_summaries(canonical_rep);
        if let Some(&(_, summary)) = scc_summaries.iter().find(|&&(member, _)| member == root) {
            return summary;
        }
    }

    solve_scc_component(tcx, component)
        .into_iter()
        .find_map(|(member, summary)| (member == root).then_some(summary))
        .unwrap_or_else(|| PreemptSummary::requires_caller(DeferralCauseKind::MissingCrateMetadata))
}

pub(crate) fn compute_preempt_scc_summaries<'tcx>(
    tcx: TyCtxt<'tcx>,
    canonical_rep: Instance<'tcx>,
) -> &'tcx [(Instance<'tcx>, PreemptSummary)] {
    if !tcx.sess.opts.unstable_opts.preempt_mode.is_enabled() {
        return &[];
    }
    let rep_callees = tcx.preempt_direct_callees(canonical_rep);
    let Some(component) = discover_root_scc(tcx, canonical_rep, rep_callees) else {
        return &[];
    };
    let solved = solve_scc_component(tcx, component);
    tcx.arena.alloc_from_iter(solved)
}

fn solve_scc_component<'tcx>(
    tcx: TyCtxt<'tcx>,
    mut component: Vec<Instance<'tcx>>,
) -> Vec<(Instance<'tcx>, PreemptSummary)> {
    // Cyclic SCC: resolve all callees outside the SCC via the cached query
    // and iterate only over the SCC members once.
    component.sort_by_cached_key(|&instance| instance_sort_key(tcx, instance));
    let in_scc: FxHashSet<_> = component.iter().copied().collect();
    let mut summaries = FxHashMap::default();
    let mut member_data = Vec::with_capacity(component.len());
    for &member in &component {
        let callees = tcx.preempt_direct_callees(member);
        for &callee in callees {
            if !in_scc.contains(&callee) {
                summaries.entry(callee).or_insert_with(|| tcx.preempt_mono_summary(callee));
            }
        }
        if let Some(base) = special_summary(tcx, member) {
            summaries.insert(member, base);
            let kind = callback_boundary_kind(tcx, member, base);
            member_data.push((member, callees, None, Some((base, kind))));
        } else {
            summaries.insert(member, PreemptSummary::preemptible());
            member_data.push((member, callees, Some(instance_body(tcx, member)), None));
        }
    }

    let mut changed = true;
    for _ in 0..12 {
        if !changed {
            break;
        }
        changed = false;
        for (member, callees, body, boundary) in &member_data {
            let next = if let Some(body) = body {
                super::analysis::analyze_summary(tcx, *member, body, &summaries)
            } else if let Some((base, Some(kind))) = *boundary {
                compose_callback_node(
                    tcx,
                    *member,
                    base,
                    summaries[member],
                    kind,
                    callees,
                    &summaries,
                )
            } else {
                summaries[member]
            };
            let next = strip_refcount_drop_release(tcx, *member, next);
            if summaries.get(member).copied() != Some(next) {
                summaries.insert(*member, next);
                changed = true;
            }
        }
    }
    if changed {
        for &member in &component {
            let mut summary =
                PreemptSummary::requires_caller(DeferralCauseKind::OpaqueIndirectCall);
            summary.flags.insert(SummaryFlags::CALLER_MUST_POISON);
            summary.flags.insert(SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL);
            summaries.insert(member, strip_refcount_drop_release(tcx, member, summary));
        }
    } else {
        for (member, _, _, boundary) in &member_data {
            if let Some((_, Some(CallbackBoundaryKind::TlsRoot))) = *boundary {
                let finalized = finalize_tls_root_leaf(tcx, *member, summaries[member]);
                summaries.insert(*member, finalized);
            }
        }
    }
    component
        .into_iter()
        .map(|member| {
            let summary = summaries
                .get(&member)
                .copied()
                .unwrap_or_else(|| {
                    PreemptSummary::requires_caller(DeferralCauseKind::MissingCrateMetadata)
                });
            (member, strip_refcount_drop_release(tcx, member, summary))
        })
        .collect()
}

pub(crate) fn compute_preempt_codegen_summaries<'tcx>(
    _tcx: TyCtxt<'tcx>,
    _key: (),
) -> &'tcx [(Fingerprint, Instance<'tcx>, PreemptSummary)] {
    &[]
}

pub(crate) fn compute_preempt_direct_callees<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
) -> &'tcx [Instance<'tcx>] {
    if !tcx.sess.opts.unstable_opts.preempt_mode.is_enabled() {
        return &[];
    }
    if let Some(summary) = special_summary(tcx, instance) {
        if matches!(
            instance.def,
            ty::InstanceKind::Shim(ty::ShimKind::Reify(
                _,
                Some(ty::ReifyReason::PreemptIndirect { .. }),
            ))
        ) {
            // Collect the wrapped target callee so lowering distinguishes
            // self-instrumented targets (post-call poison on Return) from
            // RequiresCallerDeferral targets.
        } else if summary.is_boundary() {
            let mut callees: Vec<_> = trampoline_call_edges(tcx, instance)
                .into_iter()
                .map(|edge| edge.callee)
                .collect();
            dedup_instances(&mut callees);
            if callees.len() > 1 {
                callees.sort_by_cached_key(|&callee| instance_sort_key(tcx, callee));
            }
            return tcx.arena.alloc_from_iter(callees);
        } else if preempt_root_kind(tcx, instance.def_id())
            == Some(rustc_middle::middle::preempt::PreemptRootKind::Tls)
        {
            let mut callees = callback_instances(tcx, instance);
            dedup_instances(&mut callees);
            if callees.len() > 1 {
                callees.sort_by_cached_key(|&callee| instance_sort_key(tcx, callee));
            }
            return tcx.arena.alloc_from_iter(callees);
        } else {
            return &[];
        }
    }
    if !matches!(instance.def, ty::InstanceKind::Shim(_))
        && !tcx.is_mir_available(instance.def_id())
    {
        return &[];
    }

    let env = TypingEnv::fully_monomorphized();
    let raw_body = tcx.instance_mir(instance.def);
    let needs_inst = instance_needs_mir_instantiation(instance);
    let mut callees = Vec::new();
    let mut seen_func_tys = FxHashSet::default();
    let mut seen_drop_tys = FxHashSet::default();
    for block in raw_body.basic_blocks.iter() {
        match &block.terminator.kind {
            TerminatorKind::Call { func, .. } | TerminatorKind::TailCall { func, .. } => {
                let raw_func_ty = func.ty(&raw_body.local_decls, tcx);
                if !seen_func_tys.insert(raw_func_ty) {
                    continue;
                }
                let mut func_ty = raw_func_ty;
                if needs_inst {
                    func_ty = instance.instantiate_mir_and_normalize_erasing_regions(
                        tcx,
                        env,
                        ty::EarlyBinder::bind(tcx, func_ty),
                    );
                }
                if let ty::FnDef(def_id, args) = func_ty.kind()
                    && let Some(args) = args.no_bound_vars()
                    && let Ok(Some(callee)) = Instance::try_resolve(tcx, env, def_id, args)
                {
                    callees.push(callee);
                }
            }
            TerminatorKind::Drop { place, .. } => {
                let raw_drop_ty = place.ty(raw_body, tcx).ty;
                if raw_drop_ty.is_primitive_ty()
                    || matches!(
                        raw_drop_ty.kind(),
                        ty::Ref(..) | ty::RawPtr(..) | ty::FnDef(..) | ty::FnPtr(..)
                    )
                    || !seen_drop_tys.insert(raw_drop_ty)
                {
                    continue;
                }
                let mut drop_ty = raw_drop_ty;
                if needs_inst {
                    drop_ty = instance.instantiate_mir_and_normalize_erasing_regions(
                        tcx,
                        env,
                        ty::EarlyBinder::bind(tcx, drop_ty),
                    );
                }
                if drop_ty.needs_drop(tcx, env) {
                    callees.push(Instance::resolve_drop_glue(tcx, drop_ty));
                }
            }
            _ => {}
        }
    }
    dedup_instances(&mut callees);
    if callees.len() > 1 {
        callees.sort_by_cached_key(|&callee| instance_sort_key(tcx, callee));
    }
    tcx.arena.alloc_from_iter(callees)
}

fn dedup_instances<'tcx>(instances: &mut Vec<Instance<'tcx>>) {
    if instances.len() <= 16 {
        let mut index = 0;
        while index < instances.len() {
            if instances[..index].contains(&instances[index]) {
                instances.remove(index);
            } else {
                index += 1;
            }
        }
    } else {
        let mut seen = FxHashSet::with_capacity_and_hasher(instances.len(), Default::default());
        instances.retain(|instance| seen.insert(*instance));
    }
}

pub(crate) fn compute_preempt_export_summary<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_def_id: LocalDefId,
) -> PreemptSummary {
    let def_id = local_def_id.to_def_id();
    if !tcx.sess.opts.unstable_opts.preempt_mode.is_enabled() {
        return PreemptSummary::preemptible();
    }
    if tcx.generics_of(def_id).requires_monomorphization(tcx) {
        let mut summary = PreemptSummary::requires_caller(DeferralCauseKind::MissingCrateMetadata);
        summary.flags.insert(SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL);
        return summary;
    }
    compute_preempt_mono_summary(tcx, Instance::mono(tcx, def_id))
}

pub(crate) fn fully_monomorphized_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
) -> Body<'tcx> {
    if !instance_needs_mir_instantiation(instance) {
        return tcx.instance_mir(instance.def).clone();
    }
    let env = TypingEnv::fully_monomorphized();
    let body = tcx.instance_mir(instance.def).clone();
    instance.instantiate_mir_and_normalize_erasing_regions(
        tcx,
        env,
        ty::EarlyBinder::bind(tcx, body),
    )
}

fn instance_sort_key<'tcx>(tcx: TyCtxt<'tcx>, instance: Instance<'tcx>) -> Fingerprint {
    tcx.with_stable_hashing_context(|mut hcx| {
        let mut hasher = StableHasher::new();
        instance.stable_hash(&mut hcx, &mut hasher);
        hasher.finish()
    })
}

pub(crate) fn compute_preempt_local_crate_deps<'tcx>(
    tcx: TyCtxt<'tcx>,
    _: rustc_middle::query::LocalCrate,
) -> &'tcx [CrateNum] {
    let mut crates = tcx.crates(()).to_vec();
    crates.sort_unstable();
    crates.dedup();
    tcx.arena.alloc_from_iter(crates)
}

fn crate_can_reach(tcx: TyCtxt<'_>, from: CrateNum, target: CrateNum) -> bool {
    from == target
        || from == LOCAL_CRATE
        || (target != LOCAL_CRATE && tcx.preempt_crate_deps(from).binary_search(&target).is_ok())
}

fn crate_dep_depth(tcx: TyCtxt<'_>, krate: CrateNum) -> usize {
    if krate == LOCAL_CRATE {
        usize::MAX
    } else {
        tcx.preempt_crate_deps(krate).len()
    }
}

fn consider_deepest_crate(
    tcx: TyCtxt<'_>,
    krate: CrateNum,
    deepest: &mut CrateNum,
    deepest_depth: &mut usize,
) -> bool {
    if krate == LOCAL_CRATE {
        return true;
    }
    let depth = crate_dep_depth(tcx, krate);
    if depth > *deepest_depth || (depth == *deepest_depth && krate > *deepest) {
        *deepest = krate;
        *deepest_depth = depth;
    }
    false
}

fn deepest_crate_in_instance<'tcx>(tcx: TyCtxt<'tcx>, instance: Instance<'tcx>) -> CrateNum {
    let mut deepest = instance.def_id().krate;
    let mut deepest_depth = crate_dep_depth(tcx, deepest);
    if deepest == LOCAL_CRATE {
        return LOCAL_CRATE;
    }
    for arg in instance.args.iter() {
        for inner in arg.walk() {
            if let ty::GenericArgKind::Type(ty) = inner.kind() {
                let found_local = match ty.kind() {
                    ty::Adt(adt, _) => consider_deepest_crate(
                        tcx, adt.did().krate, &mut deepest, &mut deepest_depth,
                    ),
                    ty::FnDef(did, _)
                    | ty::Closure(did, _)
                    | ty::CoroutineClosure(did, _)
                    | ty::Coroutine(did, _)
                    | ty::CoroutineWitness(did, _)
                    | ty::Foreign(did) => {
                        consider_deepest_crate(tcx, did.krate, &mut deepest, &mut deepest_depth)
                    }
                    ty::Dynamic(preds, _) => {
                        if let Some(did) = preds.principal_def_id()
                            && consider_deepest_crate(
                                tcx, did.krate, &mut deepest, &mut deepest_depth,
                            )
                        {
                            return LOCAL_CRATE;
                        }
                        for did in preds.auto_traits() {
                            if consider_deepest_crate(
                                tcx, did.krate, &mut deepest, &mut deepest_depth,
                            ) {
                                return LOCAL_CRATE;
                            }
                        }
                        false
                    }
                    _ => false,
                };
                if found_local {
                    return LOCAL_CRATE;
                }
            }
        }
    }
    deepest
}

fn instance_can_reach_crate<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    target: CrateNum,
) -> bool {
    if crate_can_reach(tcx, instance.def_id().krate, target) {
        return true;
    }
    for arg in instance.args.iter() {
        for inner in arg.walk() {
            match inner.kind() {
                ty::GenericArgKind::Type(ty) => match ty.kind() {
                    ty::Adt(adt, _) if crate_can_reach(tcx, adt.did().krate, target) => {
                        return true;
                    }
                    ty::FnDef(did, _)
                    | ty::Closure(did, _)
                    | ty::CoroutineClosure(did, _)
                    | ty::Coroutine(did, _)
                    | ty::CoroutineWitness(did, _)
                    | ty::Foreign(did)
                        if crate_can_reach(tcx, did.krate, target) =>
                    {
                        return true;
                    }
                    ty::Dynamic(preds, _) => {
                        if preds
                            .principal_def_id()
                            .is_some_and(|did| crate_can_reach(tcx, did.krate, target))
                            || preds
                                .auto_traits()
                                .any(|did| crate_can_reach(tcx, did.krate, target))
                        {
                            return true;
                        }
                    }
                    ty::Alias(..) | ty::Param(..) => return true,
                    _ => {}
                },
                ty::GenericArgKind::Const(constant)
                    if matches!(constant.kind(), ty::ConstKind::Alias(..)) =>
                {
                    return true;
                }
                _ => {}
            }
        }
    }
    false
}

fn special_summary<'tcx>(tcx: TyCtxt<'tcx>, instance: Instance<'tcx>) -> Option<PreemptSummary> {
    special_summary_inner(tcx, instance)
        .map(|summary| strip_refcount_drop_release(tcx, instance, summary))
}

fn special_summary_inner<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
) -> Option<PreemptSummary> {
    match instance.def {
        ty::InstanceKind::Virtual(..) => {
            let mut summary = PreemptSummary::preemptible();
            summary.flags.insert(SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL);
            return Some(summary);
        }
        ty::InstanceKind::Shim(ty::ShimKind::ClosureOnce { closure, .. })
            if is_preempt_runtime_attr(tcx, closure) =>
        {
            return Some(PreemptSummary::runtime_internal());
        }
        ty::InstanceKind::LlvmIntrinsic(def_id) => {
            return Some(if is_pure_llvm_intrinsic(tcx, def_id, instance) {
                PreemptSummary::preemptible()
            } else {
                PreemptSummary::requires_caller(DeferralCauseKind::UnsafeNonPriv)
            });
        }
        _ => {}
    }
    let def_id = instance.def_id();
    let cause = if tcx.is_compiler_builtins(def_id.krate) {
        Some(DeferralCauseKind::ForeignFunctionCall)
    } else if tcx.codegen_fn_attrs(def_id).flags.contains(CodegenFnAttrFlags::NAKED) {
        Some(DeferralCauseKind::InlineAssembly)
    } else {
        None
    };
    if let Some(cause) = cause {
        let mut summary = PreemptSummary::requires_caller(cause);
        summary.flags.insert(SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL);
        return Some(summary);
    }
    if is_preempt_runtime_attr(tcx, def_id) {
        return Some(PreemptSummary::runtime_internal());
    }
    if is_preempt_boundary_attr(tcx, def_id) {
        let env = TypingEnv::fully_monomorphized();
        let mut summary = PreemptSummary::boundary();
        if matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn) {
            let ret_ty = tcx
                .instantiate_bound_regions_with_erased(instance.ty(tcx, env).fn_sig(tcx))
                .output();
            if !ret_ty.is_preempt_guard_free(tcx, env) {
                summary.flags.insert(SummaryFlags::RETURNS_GUARD);
            }
        }
        return Some(summary);
    }
    if tcx.is_foreign_item(def_id) {
        let mut summary = PreemptSummary::requires_caller(DeferralCauseKind::ForeignFunctionCall);
        summary.flags.insert(SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL);
        let flags = tcx.codegen_fn_attrs(def_id).flags;
        let is_rust_allocator = flags.intersects(
            CodegenFnAttrFlags::ALLOCATOR
                | CodegenFnAttrFlags::ALLOCATOR_ZEROED
                | CodegenFnAttrFlags::REALLOCATOR,
        );
        if !is_rust_allocator && matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn) {
            let env = TypingEnv::fully_monomorphized();
            let ret_ty = tcx
                .instantiate_bound_regions_with_erased(instance.ty(tcx, env).fn_sig(tcx))
                .output();
            if (!ret_ty.is_preempt_value(tcx, env) && ty_can_carry_unknown_raw(tcx, env, ret_ty))
                || ty_contains_fn_ptr(tcx, ret_ty)
            {
                summary.flags.insert(SummaryFlags::RETURNS_UNKNOWN_RAW);
            }
        }
        return Some(summary);
    }
    if rustc_middle::middle::preempt::has_preempt_uninstrumented_attr(tcx, def_id)
        && !rustc_middle::middle::preempt::is_preempt_uninstrumented_trampoline(tcx, def_id)
    {
        let mut summary = PreemptSummary::requires_caller(DeferralCauseKind::OpaqueIndirectCall);
        summary.flags.insert(SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL);
        return Some(summary);
    }
    if let Some(root) = preempt_root_kind(tcx, def_id) {
        let mut summary = match root {
            rustc_middle::middle::preempt::PreemptRootKind::Tls => {
                PreemptSummary::self_contained(DeferralCauseKind::TlsRoot)
            }
            rustc_middle::middle::preempt::PreemptRootKind::ThreadId => {
                PreemptSummary::self_contained(DeferralCauseKind::ThreadIdentity)
            }
            rustc_middle::middle::preempt::PreemptRootKind::SyncWait => {
                let mut summary =
                    PreemptSummary::self_contained(DeferralCauseKind::SpinOrBlockingSync);
                summary.flags.insert(SummaryFlags::HAS_UNRELEASED_ACQUIRE);
                summary
            }
        };
        let env = TypingEnv::fully_monomorphized();
        let ret_ty = tcx
            .instantiate_bound_regions_with_erased(instance.ty(tcx, env).fn_sig(tcx))
            .output();
        let tls_key_is_freeze = matches!(root, rustc_middle::middle::preempt::PreemptRootKind::Tls)
            && ret_ty.is_preempt_value(tcx, env)
            && !is_unit_or_unit_result(tcx, ret_ty)
            && instance.args.types().next().is_some_and(|key_ty| {
                key_ty.is_freeze(tcx, env) && key_ty.is_preempt_value(tcx, env)
            });
        let contains_ptr_or_ref = ty_contains_ptr_or_ref(tcx, env, ret_ty);
        match root {
            rustc_middle::middle::preempt::PreemptRootKind::Tls => {
                if tls_key_is_freeze {
                    summary.flags.insert(SummaryFlags::RETURNS_THREAD_ID);
                }
                if !ret_ty.is_preempt_guard_free(tcx, env)
                    || (!ret_ty.is_preempt_value(tcx, env)
                        && !ret_ty.is_preempt_send(tcx, env)
                        && contains_ptr_or_ref)
                {
                    summary.flags.insert(SummaryFlags::RETURNS_TLS_ORIGIN);
                }
                if !summary.has_any_return_obligation() && !is_unit_or_unit_result(tcx, ret_ty) {
                    summary.flags.insert(SummaryFlags::RETURNS_TLS_VALUE);
                }
            }
            rustc_middle::middle::preempt::PreemptRootKind::ThreadId => {
                if !ret_ty.is_preempt_guard_free(tcx, env) {
                    summary.flags.insert(SummaryFlags::RETURNS_THREAD_ID);
                }
                if !summary.has_any_return_obligation() && !is_unit_or_unit_result(tcx, ret_ty) {
                    summary.flags.insert(SummaryFlags::RETURNS_TLS_VALUE);
                }
            }
            rustc_middle::middle::preempt::PreemptRootKind::SyncWait => {
                if !ret_ty.is_preempt_guard_free(tcx, env)
                    || (!ret_ty.is_preempt_value(tcx, env) && ret_ty.needs_drop(tcx, env))
                {
                    summary.flags.insert(SummaryFlags::RETURNS_GUARD);
                }
            }
        }
        return Some(summary);
    }
    if let Some(intrinsic) = tcx.intrinsic(def_id) {
        let ty::Intrinsic::Rustc(name) = intrinsic.name else {
            let mut summary = PreemptSummary::requires_caller(DeferralCauseKind::UnsafeNonPriv);
            summary.flags.insert(SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL);
            return Some(summary);
        };
        let text = name.as_str();
        if is_atomic_rmw(text) || text == "atomic_fence" {
            let mut summary = PreemptSummary::preemptible();
            let flags = atomic_intrinsic_ordering_flags(tcx, instance.args);
            if flags.acquire {
                summary.flags.insert(SummaryFlags::HAS_UNRELEASED_ACQUIRE);
            }
            if flags.release {
                summary.flags.insert(SummaryFlags::HAS_UNACQUIRED_RELEASE);
            }
            return Some(summary);
        }
        if text == "catch_unwind"
            || text.starts_with("atomic_load")
            || text.starts_with("atomic_singlethreadfence")
        {
            return Some(PreemptSummary::preemptible());
        }
        if text.starts_with("atomic_store") {
            let mut summary = PreemptSummary::preemptible();
            let flags = atomic_intrinsic_ordering_flags(tcx, instance.args);
            if flags.release {
                summary.flags.insert(SummaryFlags::HAS_UNACQUIRED_RELEASE);
            }
            return Some(summary);
        }
        if matches!(text, "transmute" | "transmute_unchecked") {
            let mut types = instance.args.types();
            let Some(src) = types.next() else {
                return Some(PreemptSummary::requires_caller(DeferralCauseKind::UnsafeNonPriv));
            };
            let Some(dst) = types.next() else {
                return Some(PreemptSummary::requires_caller(DeferralCauseKind::UnsafeNonPriv));
            };
            let env = TypingEnv::fully_monomorphized();
            let pointer_transmute = ptr_like_pointee(tcx, src, 0).is_some()
                && ptr_like_pointee(tcx, dst, 0).is_some();
            return Some(if (src.is_preempt_value(tcx, env) && dst.is_preempt_value(tcx, env))
                || pointer_transmute
            {
                PreemptSummary::preemptible()
            } else {
                PreemptSummary::requires_caller(DeferralCauseKind::UnsafeNonPriv)
            });
        }
        if rustc_intrinsic_requires_caller(text) {
            return Some(PreemptSummary::requires_caller(DeferralCauseKind::UnsafeNonPriv));
        }
        return Some(PreemptSummary::preemptible());
    }
    if matches!(instance.def, ty::InstanceKind::Intrinsic(..)) {
        return Some(PreemptSummary::requires_caller(DeferralCauseKind::UnsafeNonPriv));
    }
    if let ty::InstanceKind::Shim(ty::ShimKind::Reify(
        _, Some(ty::ReifyReason::PreemptIndirect { .. }),
    )) = instance.def
    {
        let mut summary = PreemptSummary::self_contained(DeferralCauseKind::OpaqueIndirectCall);
        summary.flags.insert(SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL);
        return Some(summary);
    }
    if let ty::InstanceKind::Shim(ty::ShimKind::DropGlue(_, Some(dropped_ty))) = instance.def {
        if dropped_ty
            .ty_adt_def()
            .is_some_and(|adt| is_preempt_runtime_attr(tcx, adt.did()))
        {
            return Some(PreemptSummary::runtime_internal());
        }
        if !dropped_ty.needs_drop(tcx, TypingEnv::fully_monomorphized()) {
            return Some(PreemptSummary::preemptible());
        }
    }
    if !matches!(instance.def, ty::InstanceKind::Shim(_))
        && !def_id.is_local()
        && !tcx.is_mir_available(def_id)
    {
        return Some(tcx.preempt_export_summary(def_id));
    }
    None
}

fn strip_refcount_drop_release<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    mut summary: PreemptSummary,
) -> PreemptSummary {
    if let ty::InstanceKind::Shim(ty::ShimKind::DropGlue(_, Some(dropped_ty))) = instance.def
        && dropped_ty
            .preempt_ty_props(tcx)
            .contains(PreemptTyProps::IS_REFCOUNT_WRAPPER)
    {
        summary.flags.remove(SummaryFlags::HAS_UNACQUIRED_RELEASE);
        summary.flags.remove(SummaryFlags::HAS_UNRELEASED_ACQUIRE);
    }
    summary
}

pub(crate) fn lookup_drop_glue_has_unacquired_release<'tcx>(
    tcx: TyCtxt<'tcx>,
    drop_inst: Instance<'tcx>,
    current_root: Instance<'tcx>,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
) -> bool {
    if let Some(summary) = summaries.get(&drop_inst) {
        return summary.flags.contains(SummaryFlags::HAS_UNACQUIRED_RELEASE);
    }

    let anchor = deepest_crate_in_instance(tcx, current_root);
    if !instance_can_reach_crate(tcx, drop_inst, anchor) {
        return tcx
            .preempt_mono_summary(drop_inst)
            .flags
            .contains(SummaryFlags::HAS_UNACQUIRED_RELEASE);
    }
    let can_expand = |instance: Instance<'tcx>| {
        if matches!(
            instance.def,
            ty::InstanceKind::Shim(ty::ShimKind::Reify(
                _,
                Some(ty::ReifyReason::PreemptIndirect { .. }),
            ))
        ) {
            return false;
        }
        leaf_summary(tcx, instance).is_none() && instance_can_reach_crate(tcx, instance, anchor)
    };

    let mut pending = vec![(drop_inst, 0usize)];
    let mut visited = FxHashSet::default();
    visited.insert(drop_inst);
    while let Some((instance, depth)) = pending.pop() {
        if instance == current_root {
            return false;
        }
        if visited.len() > 128 || depth >= 12 {
            return false;
        }
        for &callee in tcx.preempt_direct_callees(instance) {
            if callee == current_root {
                return false;
            }
            if visited.insert(callee) && can_expand(callee) {
                pending.push((callee, depth + 1));
            }
        }
    }

    tcx.preempt_mono_summary(drop_inst)
        .flags
        .contains(SummaryFlags::HAS_UNACQUIRED_RELEASE)
}

pub(crate) fn drop_ty_has_unacquired_release<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
    current_instance: Instance<'tcx>,
    summaries: &FxHashMap<Instance<'tcx>, PreemptSummary>,
) -> bool {
    if ty.is_trivially_preempt_guard_free()
        || !ty.needs_drop(tcx, env)
        || ty.preempt_ty_props(tcx).contains(PreemptTyProps::IS_REFCOUNT_WRAPPER)
    {
        return false;
    }
    let drop_inst = Instance::resolve_drop_glue(tcx, ty);
    if drop_inst == current_instance {
        return false;
    }
    lookup_drop_glue_has_unacquired_release(tcx, drop_inst, current_instance, summaries)
}

fn callback_instances<'tcx>(tcx: TyCtxt<'tcx>, instance: Instance<'tcx>) -> Vec<Instance<'tcx>> {
    let env = TypingEnv::fully_monomorphized();
    instance
        .args
        .types()
        .filter_map(|ty| match ty.kind() {
            ty::Closure(def_id, args) => Some(Instance::new_raw(def_id, args)),
            ty::FnDef(def_id, args) => args
                .no_bound_vars()
                .and_then(|args| Instance::try_resolve(tcx, env, def_id, args).ok().flatten()),
            _ => None,
        })
        .collect()
}

pub(crate) fn is_unit_or_unit_result<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    match ty.kind() {
        ty::Never => true,
        ty::Tuple(elems) => elems.is_empty(),
        ty::Adt(adt, args) if tcx.is_diagnostic_item(rustc_span::sym::Result, adt.did()) => {
            args.types().next().is_some_and(|ok_ty| {
                matches!(ok_ty.kind(), ty::Tuple(elems) if elems.is_empty())
            })
        }
        _ => false,
    }
}
struct TrampolineCallEdge<'tcx> {
    callee: Instance<'tcx>,
    arg_param_masks: Option<SmallVec<[u64; 4]>>,
    arg_reaches_return_mask: u64,
    fallback_arg_mask: u64,
    reaches_return: bool,
}

fn visit_place_locals(place: Place<'_>, mut f: impl FnMut(Local)) {
    f(place.local);
    for elem in place.projection {
        if let ProjectionElem::Index(index_local) = elem {
            f(index_local);
        }
    }
}

fn visit_operand_locals(operand: &Operand<'_>, mut f: impl FnMut(Local)) {
    if let Some(place) = operand.place() {
        visit_place_locals(place, &mut f);
    }
}

fn visit_rvalue_locals(rvalue: &Rvalue<'_>, mut f: impl FnMut(Local)) {
    match rvalue {
        Rvalue::Use(op, _)
        | Rvalue::Repeat(op, _)
        | Rvalue::Cast(_, op, _)
        | Rvalue::UnaryOp(_, op)
        | Rvalue::WrapUnsafeBinder(op, _) => visit_operand_locals(op, &mut f),
        Rvalue::BinaryOp(_, ops) => {
            visit_operand_locals(&ops.0, &mut f);
            visit_operand_locals(&ops.1, &mut f);
        }
        Rvalue::Ref(_, _, place)
        | Rvalue::Reborrow(_, _, place)
        | Rvalue::RawPtr(_, place)
        | Rvalue::Discriminant(place)
        | Rvalue::CopyForDeref(place) => visit_place_locals(*place, &mut f),
        Rvalue::Aggregate(_, operands) => {
            for op in operands {
                visit_operand_locals(op, &mut f);
            }
        }
        Rvalue::ThreadLocalRef(_) => {}
    }
}

fn trampoline_outparam_mask<'tcx>(tcx: TyCtxt<'tcx>, instance: Instance<'tcx>) -> u64 {
    let env = TypingEnv::fully_monomorphized();
    let boundary_ty = instance.ty(tcx, env);
    if !matches!(boundary_ty.kind(), ty::FnDef(..) | ty::FnPtr(..)) {
        return u64::MAX;
    }
    let sig = tcx.instantiate_bound_regions_with_erased(boundary_ty.fn_sig(tcx));
    let mut mask = 0u64;
    for (idx, &input_ty) in sig.inputs().iter().enumerate().take(u64::BITS as usize) {
        if ty_is_mut_outparam_carrier(tcx, input_ty) {
            mask |= 1u64 << idx;
        }
    }
    mask
}

fn unwrap_closure_once_shim<'tcx>(callee: Instance<'tcx>) -> Instance<'tcx> {
    if let ty::InstanceKind::Shim(ty::ShimKind::ClosureOnce { closure, .. }) = callee.def
        && let Some(self_ty) = callee.args.types().next()
        && let ty::Closure(did, closure_args) = self_ty.kind()
        && did == closure
    {
        return Instance::new_raw(did, closure_args);
    }
    callee
}

fn trampoline_call_edges<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
) -> Vec<TrampolineCallEdge<'tcx>> {
    let outparam_mask = trampoline_outparam_mask(tcx, instance);
    let env = TypingEnv::fully_monomorphized();
    if !tcx.is_mir_available(instance.def_id()) {
        return callback_instances(tcx, instance)
            .into_iter()
            .map(|cb| {
                let mask = boundary_callback_arg_mask(tcx, instance, cb) & outparam_mask;
                TrampolineCallEdge {
                    callee: cb,
                    arg_param_masks: None,
                    arg_reaches_return_mask: 0,
                    fallback_arg_mask: mask,
                    reaches_return: true,
                }
            })
            .collect();
    }

    let raw_body = tcx.instance_mir(instance.def);
    let local_count = raw_body.local_decls.len();
    let mut param_deps: IndexVec<Local, u64> = IndexVec::from_elem_n(0u64, local_count);
    for idx in 0..raw_body.arg_count.min(u64::BITS as usize) {
        param_deps[Local::from_usize(idx + 1)] = 1u64 << idx;
    }

    let mut ref_targets: IndexVec<Local, SmallLocalSet> =
        IndexVec::from_elem_n(SmallLocalSet::new(), local_count);
    // Track single-definition tuple aggregates so `FnOnce::call_once(f, (a, b))`
    // unpacks back to each closure parameter's individual argument dependency.
    #[derive(Clone)]
    enum TupleDef {
        Unset,
        Single(SmallVec<[SmallVec<[Local; 2]>; 4]>),
        Multiple,
    }
    let mut tuple_defs: IndexVec<Local, TupleDef> =
        IndexVec::from_elem_n(TupleDef::Unset, local_count);

    for block in raw_body.basic_blocks.iter() {
        for stmt in &block.statements {
            let StatementKind::Assign(assign) = &stmt.kind else {
                continue;
            };
            let (dst, rvalue) = &**assign;
            if dst.projection.is_empty() {
                match rvalue {
                    Rvalue::Ref(_, _, place)
                    | Rvalue::Reborrow(_, _, place)
                    | Rvalue::RawPtr(_, place)
                        if place.projection.is_empty() =>
                    {
                        ref_targets[dst.local].insert(place.local, local_count);
                    }
                    Rvalue::Aggregate(kind, operands)
                        if matches!(**kind, AggregateKind::Tuple) =>
                    {
                        match &tuple_defs[dst.local] {
                            TupleDef::Unset => {
                                let mut elems = SmallVec::new();
                                for op in operands {
                                    let mut locals = SmallVec::new();
                                    visit_operand_locals(op, |local| locals.push(local));
                                    elems.push(locals);
                                }
                                tuple_defs[dst.local] = TupleDef::Single(elems);
                            }
                            TupleDef::Single(_) | TupleDef::Multiple => {
                                tuple_defs[dst.local] = TupleDef::Multiple;
                            }
                        }
                    }
                    _ => {
                        if matches!(tuple_defs[dst.local], TupleDef::Single(_)) {
                            tuple_defs[dst.local] = TupleDef::Multiple;
                        }
                    }
                }
            }
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        for block in raw_body.basic_blocks.iter() {
            for stmt in &block.statements {
                let StatementKind::Assign(assign) = &stmt.kind else {
                    continue;
                };
                let (dst, rvalue) = &**assign;
                if dst.projection.is_empty() {
                    match rvalue {
                        Rvalue::Ref(_, _, place)
                        | Rvalue::Reborrow(_, _, place)
                        | Rvalue::RawPtr(_, place)
                            if place.projection.len() == 1
                                && matches!(place.projection[0], ProjectionElem::Deref) =>
                        {
                            let targets = ref_targets[place.local].clone();
                            changed |= ref_targets[dst.local].extend_from(&targets, local_count);
                        }
                        Rvalue::Use(op, _) | Rvalue::Cast(_, op, _) => {
                            if let Some(place) = op.place()
                                && place.projection.is_empty()
                                && dst.local != place.local
                            {
                                let targets = ref_targets[place.local].clone();
                                changed |=
                                    ref_targets[dst.local].extend_from(&targets, local_count);
                            }
                        }
                        _ => {}
                    }
                }
                let mut rhs_mask = 0u64;
                visit_rvalue_locals(rvalue, |local| rhs_mask |= param_deps[local]);
                if rhs_mask != 0 {
                    let prev = param_deps[dst.local];
                    if (prev | rhs_mask) != prev {
                        param_deps[dst.local] = prev | rhs_mask;
                        changed = true;
                    }
                    if dst.projection.iter().any(|p| matches!(p, ProjectionElem::Deref)) {
                        let targets = ref_targets[dst.local].clone();
                        targets.for_each(|target| {
                            let tprev = param_deps[target];
                            if (tprev | rhs_mask) != tprev {
                                param_deps[target] = tprev | rhs_mask;
                                changed = true;
                            }
                        });
                    }
                }
            }
            if let TerminatorKind::Call { args, destination, .. } = &block.terminator.kind {
                let mut args_mask = 0u64;
                for arg in args {
                    visit_operand_locals(&arg.node, |local| args_mask |= param_deps[local]);
                }
                if args_mask != 0 {
                    let prev = param_deps[destination.local];
                    if (prev | args_mask) != prev {
                        param_deps[destination.local] = prev | args_mask;
                        changed = true;
                    }
                }
            }
        }
    }

    let mut reaches_return = DenseBitSet::new_empty(local_count);
    reaches_return.insert(RETURN_PLACE);
    let mut back_changed = true;
    while back_changed {
        back_changed = false;
        for block in raw_body.basic_blocks.iter() {
            for stmt in &block.statements {
                let StatementKind::Assign(assign) = &stmt.kind else {
                    continue;
                };
                let (dst, rvalue) = &**assign;
                let mut dst_reaches = reaches_return.contains(dst.local);
                if !dst_reaches
                    && dst.projection.iter().any(|p| matches!(p, ProjectionElem::Deref))
                {
                    ref_targets[dst.local].for_each(|target| {
                        if reaches_return.contains(target) {
                            dst_reaches = true;
                        }
                    });
                }
                if dst_reaches {
                    visit_rvalue_locals(rvalue, |local| {
                        if reaches_return.insert(local) {
                            back_changed = true;
                        }
                    });
                }
            }
            if let TerminatorKind::Call { args, destination, .. } = &block.terminator.kind
                && reaches_return.contains(destination.local)
            {
                for arg in args {
                    visit_operand_locals(&arg.node, |local| {
                        if reaches_return.insert(local) {
                            back_changed = true;
                        }
                    });
                }
            }
        }
    }

    let local_reaches_return = |local: Local| -> bool {
        if reaches_return.contains(local) {
            return true;
        }
        let mut hit = false;
        ref_targets[local].for_each(|target| {
            if reaches_return.contains(target) {
                hit = true;
            }
        });
        hit
    };

    let needs_inst = instance_needs_mir_instantiation(instance);
    let mut edges = Vec::new();
    let mut covered_callees = FxHashSet::default();
    let mut covered_param_mask = 0u64;
    let mut skipped_uninstrumented_param_mask = 0u64;

    if !instance.args.is_empty() {
        for block in raw_body.basic_blocks.iter() {
            let (func, args, call_reaches_return) = match &block.terminator.kind {
                TerminatorKind::Call { func, args, destination, .. } => {
                    (func, &**args, reaches_return.contains(destination.local))
                }
                TerminatorKind::TailCall { func, args, .. } => (func, &**args, true),
                _ => continue,
            };
            let raw_func_ty = func.ty(&raw_body.local_decls, tcx);
            if !raw_func_ty.has_param() {
                continue;
            }
            let mut func_ty = raw_func_ty;
            if needs_inst {
                func_ty = instance.instantiate_mir_and_normalize_erasing_regions(
                    tcx,
                    env,
                    ty::EarlyBinder::bind(tcx, func_ty),
                );
            }
            let ty::FnDef(def_id, fn_args) = func_ty.kind() else {
                continue;
            };
            let Some(fn_args) = fn_args.no_bound_vars() else {
                continue;
            };
            let Ok(Some(resolved)) = Instance::try_resolve(tcx, env, def_id, fn_args) else {
                continue;
            };
            let callee = unwrap_closure_once_shim(resolved);
            let callee_def_id = callee.def_id();
            if callee == instance
                || is_preempt_runtime_attr(tcx, callee_def_id)
                || preempt_root_kind(tcx, callee_def_id).is_some()
                || tcx.is_foreign_item(callee_def_id)
                || tcx.intrinsic(callee_def_id).is_some()
            {
                continue;
            }

            let mut raw_all_args_mask = 0u64;
            for arg in args {
                visit_operand_locals(&arg.node, |local| raw_all_args_mask |= param_deps[local]);
            }

            if has_preempt_uninstrumented_attr(tcx, callee_def_id)
                && !is_preempt_uninstrumented_trampoline(tcx, callee_def_id)
            {
                skipped_uninstrumented_param_mask |= raw_all_args_mask;
                continue;
            }

            if !call_reaches_return && raw_all_args_mask == 0 {
                continue;
            }

            let mut arg_param_masks: SmallVec<[u64; 4]> = SmallVec::new();
            let mut arg_reaches_return_mask = 0u64;
            let mut fallback_arg_mask = 0u64;

            let is_closure_call =
                matches!(callee.def, ty::InstanceKind::Item(did) if tcx.def_kind(did) == DefKind::Closure);
            if is_closure_call && args.len() == 2 {
                let mut self_mask = 0u64;
                let mut self_reaches = false;
                visit_operand_locals(&args[0].node, |local| {
                    self_mask |= param_deps[local];
                    self_reaches |= local_reaches_return(local);
                });
                arg_param_masks.push(self_mask & outparam_mask);
                if self_reaches {
                    arg_reaches_return_mask |= 1u64;
                }

                if let Some(tuple_place) = args[1].node.place()
                    && tuple_place.projection.is_empty()
                    && let TupleDef::Single(elems) = &tuple_defs[tuple_place.local]
                {
                    for (elem_idx, locals) in elems.iter().enumerate() {
                        let mut elem_mask = 0u64;
                        let mut elem_reaches = false;
                        for &local in locals {
                            elem_mask |= param_deps[local];
                            elem_reaches |= local_reaches_return(local);
                        }
                        arg_param_masks.push(elem_mask & outparam_mask);
                        let bit = elem_idx + 1;
                        if elem_reaches && bit < u64::BITS as usize {
                            arg_reaches_return_mask |= 1u64 << bit;
                        }
                    }
                } else {
                    let mut tuple_mask = 0u64;
                    visit_operand_locals(&args[1].node, |local| {
                        tuple_mask |= param_deps[local];
                    });
                    fallback_arg_mask = tuple_mask & outparam_mask;
                }
            } else {
                for (arg_idx, arg) in args.iter().enumerate() {
                    let mut mask = 0u64;
                    let mut reaches = false;
                    visit_operand_locals(&arg.node, |local| {
                        mask |= param_deps[local];
                        reaches |= local_reaches_return(local);
                    });
                    arg_param_masks.push(mask & outparam_mask);
                    if reaches && arg_idx < u64::BITS as usize {
                        arg_reaches_return_mask |= 1u64 << arg_idx;
                    }
                }
            }

            covered_callees.insert(callee);
            covered_param_mask |= raw_all_args_mask;
            edges.push(TrampolineCallEdge {
                callee,
                arg_param_masks: Some(arg_param_masks),
                arg_reaches_return_mask,
                fallback_arg_mask,
                reaches_return: call_reaches_return,
            });
        }
    }

    for cb in callback_instances(tcx, instance) {
        let cb_arg_mask = boundary_callback_arg_mask(tcx, instance, cb);
        let covered = covered_callees.contains(&cb)
            || ((cb_arg_mask & covered_param_mask) != 0
                && (cb_arg_mask & skipped_uninstrumented_param_mask) == 0);
        if covered {
            continue;
        }
        let cb_returns_unit = match cb.ty(tcx, env).kind() {
            ty::Closure(_, args) => {
                let out = tcx.instantiate_bound_regions_with_erased(args.as_closure().sig()).output();
                is_unit_or_unit_result(tcx, out)
            }
            ty::FnDef(..) => {
                let out = tcx.instantiate_bound_regions_with_erased(cb.ty(tcx, env).fn_sig(tcx)).output();
                is_unit_or_unit_result(tcx, out)
            }
            _ => false,
        };
        if matches!(cb.def, ty::InstanceKind::Item(did) if tcx.def_kind(did) == DefKind::Closure) {
            // Bit 0 (`self`) maps to the callback closure parameter; higher bits
            // map to any mutable out-parameters passed to skipped uninstrumented
            // helpers (such as `slot: &mut T` in `try_scope_ref_cell`), staying 0
            // when state is moved by value.
            let mut masks = SmallVec::new();
            masks.push(cb_arg_mask & outparam_mask);
            let other_outparams = (skipped_uninstrumented_param_mask & !cb_arg_mask) & outparam_mask;
            edges.push(TrampolineCallEdge {
                callee: cb,
                arg_param_masks: Some(masks),
                arg_reaches_return_mask: 0,
                fallback_arg_mask: other_outparams,
                reaches_return: !cb_returns_unit,
            });
        } else {
            edges.push(TrampolineCallEdge {
                callee: cb,
                arg_param_masks: None,
                arg_reaches_return_mask: 0,
                fallback_arg_mask: cb_arg_mask & outparam_mask,
                reaches_return: !cb_returns_unit,
            });
        }
    }

    edges
}
