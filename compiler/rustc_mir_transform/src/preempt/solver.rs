use rustc_data_structures::fingerprint::Fingerprint;
use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_data_structures::stable_hash::{StableHash, StableHasher};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{CrateNum, DefId, LOCAL_CRATE, LocalDefId};
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::middle::preempt::{
    BodyEffect, DeferralCauseKind, PreemptSummary, ReturnObligation, is_preempt_boundary_attr,
    is_preempt_runtime_attr, preempt_root_kind,
};
use rustc_middle::mir::*;
use rustc_middle::ty::{self, Instance, Ty, TyCtxt, TypingEnv};
use std::ops::Deref;

use super::compose::{CallbackBoundaryKind, boundary_callback_arg_mask, compose_callback_into_boundary};
use super::domains::{
    ptr_like_pointee, ty_can_carry_unknown_raw, ty_contains_fn_ptr, ty_contains_ptr_or_ref,
    ty_is_send,
};
use super::sync_locks::{atomic_intrinsic_ordering_flags, is_atomic_rmw};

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

fn instance_body<'tcx>(tcx: TyCtxt<'tcx>, instance: Instance<'tcx>) -> MaybeOwnedBody<'tcx> {
    if instance.args.is_empty() {
        MaybeOwnedBody::Borrowed(tcx.instance_mir(instance.def))
    } else {
        MaybeOwnedBody::Owned(fully_monomorphized_body(tcx, instance))
    }
}

fn leaf_summary<'tcx>(tcx: TyCtxt<'tcx>, instance: Instance<'tcx>) -> Option<PreemptSummary> {
    if let Some(summary) = special_summary(tcx, instance) {
        if !summary.is_boundary
            && preempt_root_kind(tcx, instance.def_id())
                != Some(rustc_middle::middle::preempt::PreemptRootKind::Tls)
        {
            return Some(summary);
        }
        return None;
    }
    let def_id = instance.def_id();
    if !matches!(instance.def, ty::InstanceKind::Shim(_)) && !tcx.is_mir_available(def_id) {
        return Some(if def_id.is_local() {
            PreemptSummary::requires_caller(DeferralCauseKind::MissingCrateMetadata)
        } else {
            tcx.preempt_export_summary(def_id)
        });
    }
    None
}

fn callback_boundary_kind<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    base: PreemptSummary,
) -> Option<CallbackBoundaryKind> {
    if base.is_boundary {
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
        next.is_section_protected_leaf = false;
    }
    for &callee in callees {
        if let Some(callee_summary) = summaries.get(&callee).copied() {
            next = compose_callback_into_boundary(
                base,
                next,
                kind,
                callee_summary,
                boundary_callback_arg_mask(tcx, instance, callee),
            );
        }
    }
    next
}

fn finalize_tls_root_leaf<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    mut summary: PreemptSummary,
) -> PreemptSummary {
    if summary.body_effect == BodyEffect::SelfContainedDeferred
        && summary.return_obligation == ReturnObligation::None
        && tcx.is_mir_available(instance.def_id())
    {
        let body = instance_body(tcx, instance);
        summary.is_section_protected_leaf =
            super::analysis::is_section_protected_tls_leaf(tcx, instance, &body, summary);
    }
    summary
}

fn discover_root_scc<'tcx>(
    tcx: TyCtxt<'tcx>,
    root: Instance<'tcx>,
    root_callees: &[Instance<'tcx>],
) -> Option<Vec<Instance<'tcx>>> {
    let root_refs_local = instance_references_crate(root, LOCAL_CRATE);
    let root_only_stdlib = instance_only_references_stdlib(tcx, root);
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
        if root_refs_local && !instance_references_crate(instance, LOCAL_CRATE) {
            return false;
        }
        if !root_refs_local && !root_only_stdlib && instance_only_references_stdlib(tcx, instance) {
            return false;
        }
        true
    };

    let mut visited = FxHashSet::default();
    let mut stack = Vec::new();
    let mut root_in_cycle = false;
    for &callee in root_callees {
        if callee == root {
            root_in_cycle = true;
        } else if can_expand(callee) && visited.insert(callee) {
            stack.push(callee);
        }
    }
    while let Some(node) = stack.pop() {
        for &callee in tcx.preempt_direct_callees(node) {
            if callee == root {
                root_in_cycle = true;
            } else if can_expand(callee) && visited.insert(callee) {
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

    let Some(mut component) = discover_root_scc(tcx, root, root_callees) else {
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

    // Cyclic SCC containing `root`: resolve all callees outside the SCC via
    // the cached query and iterate only over the SCC members.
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
    for _ in 0..4 {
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
            if summaries.get(member).copied() != Some(next) {
                summaries.insert(*member, next);
                changed = true;
            }
        }
    }
    if changed {
        for &member in &component {
            summaries.insert(
                member,
                PreemptSummary::requires_caller(DeferralCauseKind::OpaqueIndirectCall),
            );
        }
    } else {
        for (member, _, _, boundary) in &member_data {
            if let Some((_, Some(CallbackBoundaryKind::TlsRoot))) = *boundary {
                let finalized = finalize_tls_root_leaf(tcx, *member, summaries[member]);
                summaries.insert(*member, finalized);
            }
        }
    }
    summaries
        .get(&root)
        .copied()
        .unwrap_or_else(|| PreemptSummary::requires_caller(DeferralCauseKind::MissingCrateMetadata))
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
        } else if summary.is_boundary
            || preempt_root_kind(tcx, instance.def_id())
                == Some(rustc_middle::middle::preempt::PreemptRootKind::Tls)
        {
            let mut callees = callback_instances(tcx, instance);
            callees.sort_by_cached_key(|&callee| instance_sort_key(tcx, callee));
            callees.dedup();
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
    let mut callees = Vec::new();
    for block in raw_body.basic_blocks.iter() {
        match &block.terminator.kind {
            TerminatorKind::Call { func, .. } | TerminatorKind::TailCall { func, .. } => {
                let mut func_ty = func.ty(&raw_body.local_decls, tcx);
                if !instance.args.is_empty() {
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
                let mut drop_ty = place.ty(raw_body, tcx).ty;
                if !instance.args.is_empty() {
                    drop_ty = instance.instantiate_mir_and_normalize_erasing_regions(
                        tcx,
                        env,
                        ty::EarlyBinder::bind(tcx, drop_ty),
                    );
                }
                callees.push(Instance::resolve_drop_glue(tcx, drop_ty));
            }
            _ => {}
        }
    }
    callees.sort_by_cached_key(|&callee| instance_sort_key(tcx, callee));
    callees.dedup();
    tcx.arena.alloc_from_iter(callees)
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
        return PreemptSummary::requires_caller(DeferralCauseKind::MissingCrateMetadata);
    }
    compute_preempt_mono_summary(tcx, Instance::mono(tcx, def_id))
}

pub(crate) fn fully_monomorphized_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
) -> Body<'tcx> {
    let env = TypingEnv::fully_monomorphized();
    let body = tcx.instance_mir(instance.def);
    instance.instantiate_mir_and_normalize_erasing_regions(
        tcx,
        env,
        ty::EarlyBinder::bind(tcx, body.clone()),
    )
}

fn instance_sort_key<'tcx>(tcx: TyCtxt<'tcx>, instance: Instance<'tcx>) -> Fingerprint {
    tcx.with_stable_hashing_context(|mut hcx| {
        let mut hasher = StableHasher::new();
        instance.stable_hash(&mut hcx, &mut hasher);
        hasher.finish()
    })
}

fn instance_references_crate<'tcx>(instance: Instance<'tcx>, krate: CrateNum) -> bool {
    if instance.def_id().krate == krate {
        return true;
    }
    for arg in instance.args.iter() {
        for inner in arg.walk() {
            match inner.kind() {
                ty::GenericArgKind::Type(ty) => match ty.kind() {
                    ty::Adt(adt, _) if adt.did().krate == krate => return true,
                    ty::FnDef(did, _)
                    | ty::Closure(did, _)
                    | ty::CoroutineClosure(did, _)
                    | ty::Coroutine(did, _)
                    | ty::CoroutineWitness(did, _)
                    | ty::Foreign(did)
                        if did.krate == krate =>
                    {
                        return true;
                    }
                    ty::Dynamic(preds, _) => {
                        if preds.principal_def_id().is_some_and(|did| did.krate == krate)
                            || preds.auto_traits().any(|did| did.krate == krate)
                        {
                            return true;
                        }
                    }
                    ty::Alias(..) | ty::Param(..) => return true,
                    _ => {}
                },
                ty::GenericArgKind::Const(constant) => {
                    if matches!(constant.kind(), ty::ConstKind::Alias(..)) {
                        return true;
                    }
                }
                ty::GenericArgKind::Lifetime(_) => {}
            }
        }
    }
    false
}

fn is_stdlib_crate(tcx: TyCtxt<'_>, krate: CrateNum) -> bool {
    matches!(
        tcx.crate_name(krate).as_str(),
        "core" | "alloc" | "std" | "compiler_builtins" | "panic_unwind" | "panic_abort" | "libc"
    )
}

fn instance_only_references_stdlib<'tcx>(tcx: TyCtxt<'tcx>, instance: Instance<'tcx>) -> bool {
    if !is_stdlib_crate(tcx, instance.def_id().krate) {
        return false;
    }
    for arg in instance.args.iter() {
        for inner in arg.walk() {
            match inner.kind() {
                ty::GenericArgKind::Type(ty) => match ty.kind() {
                    ty::Adt(adt, _) if !is_stdlib_crate(tcx, adt.did().krate) => return false,
                    ty::FnDef(did, _)
                    | ty::Closure(did, _)
                    | ty::CoroutineClosure(did, _)
                    | ty::Coroutine(did, _)
                    | ty::CoroutineWitness(did, _)
                    | ty::Foreign(did)
                        if !is_stdlib_crate(tcx, did.krate) =>
                    {
                        return false;
                    }
                    ty::Dynamic(preds, _) => {
                        if preds
                            .principal_def_id()
                            .is_some_and(|did| !is_stdlib_crate(tcx, did.krate))
                            || preds.auto_traits().any(|did| !is_stdlib_crate(tcx, did.krate))
                        {
                            return false;
                        }
                    }
                    ty::Alias(..) | ty::Param(..) => return false,
                    _ => {}
                },
                ty::GenericArgKind::Const(constant)
                    if matches!(constant.kind(), ty::ConstKind::Alias(..)) =>
                {
                    return false;
                }
                _ => {}
            }
        }
    }
    true
}

fn special_summary<'tcx>(tcx: TyCtxt<'tcx>, instance: Instance<'tcx>) -> Option<PreemptSummary> {
    match instance.def {
        ty::InstanceKind::Virtual(..) => return Some(PreemptSummary::preemptible()),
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
        return Some(PreemptSummary::requires_caller(cause));
    }
    if is_preempt_runtime_attr(tcx, def_id) {
        return Some(PreemptSummary::runtime_internal());
    }
    if is_preempt_boundary_attr(tcx, def_id) {
        let env = TypingEnv::fully_monomorphized();
        let mut summary = PreemptSummary::preemptible();
        summary.is_boundary = true;
        if matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn) {
            let ret_ty = tcx
                .instantiate_bound_regions_with_erased(instance.ty(tcx, env).fn_sig(tcx))
                .output();
            if !ret_ty.is_preempt_guard_free(tcx, env) {
                summary.return_obligation = ReturnObligation::TiedToReturn;
                summary.primary_cause = DeferralCauseKind::UnsafeNonPriv;
            }
        }
        return Some(summary);
    }
    if tcx.is_foreign_item(def_id) {
        let mut summary = PreemptSummary::requires_caller(DeferralCauseKind::ForeignFunctionCall);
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
                || ty_contains_fn_ptr(ret_ty)
            {
                summary.returns_unknown_raw = true;
            }
        }
        return Some(summary);
    }
    if rustc_middle::middle::preempt::has_preempt_uninstrumented_attr(tcx, def_id)
        && !rustc_middle::middle::preempt::is_preempt_uninstrumented_trampoline(tcx, def_id)
    {
        return Some(PreemptSummary::requires_caller(DeferralCauseKind::OpaqueIndirectCall));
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
                summary.has_sync_acquire = true;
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
        if matches!(root, rustc_middle::middle::preempt::PreemptRootKind::Tls)
            && (!ret_ty.is_preempt_guard_free(tcx, env)
                || (!ret_ty.is_preempt_value(tcx, env)
                    && !ty_is_send(tcx, env, ret_ty)
                    && ty_contains_ptr_or_ref(tcx, env, ret_ty))
                || tls_key_is_freeze)
            || matches!(root, rustc_middle::middle::preempt::PreemptRootKind::ThreadId)
                && !ret_ty.is_preempt_guard_free(tcx, env)
            || matches!(root, rustc_middle::middle::preempt::PreemptRootKind::SyncWait)
                && (!ret_ty.is_preempt_guard_free(tcx, env)
                    || (!ret_ty.is_preempt_value(tcx, env) && ret_ty.needs_drop(tcx, env)))
        {
            summary.return_obligation = ReturnObligation::TiedToReturn;
            if tls_key_is_freeze {
                summary.primary_cause = DeferralCauseKind::ThreadIdentity;
            }
        } else if matches!(
            root,
            rustc_middle::middle::preempt::PreemptRootKind::Tls
                | rustc_middle::middle::preempt::PreemptRootKind::ThreadId
        ) && !is_unit_or_unit_result(tcx, ret_ty)
        {
            summary.returns_tls_value = true;
        }
        return Some(summary);
    }
    if let Some(intrinsic) = tcx.intrinsic(def_id) {
        let ty::Intrinsic::Rustc(name) = intrinsic.name else {
            return Some(PreemptSummary::requires_caller(DeferralCauseKind::UnsafeNonPriv));
        };
        let text = name.as_str();
        if is_atomic_rmw(text) {
            let mut summary = PreemptSummary::preemptible();
            let flags = atomic_intrinsic_ordering_flags(tcx, instance.args);
            summary.has_sync_acquire = flags.acquire;
            summary.has_sync_release = flags.release;
            return Some(summary);
        }
        if text == "atomic_fence" {
            let mut summary = PreemptSummary::preemptible();
            let flags = atomic_intrinsic_ordering_flags(tcx, instance.args);
            summary.has_sync_acquire = flags.acquire;
            summary.has_sync_release = flags.release;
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
            summary.has_sync_release = flags.release;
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
        return Some(PreemptSummary::self_contained(DeferralCauseKind::OpaqueIndirectCall));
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

fn rustc_intrinsic_requires_caller(name: &str) -> bool {
    is_atomic_rmw(name)
        || name == "atomic_fence"
        || name.starts_with("atomic_load")
        || name.starts_with("atomic_store")
        || name.starts_with("atomic_singlethreadfence")
        || name == "catch_unwind"
        || name.starts_with("preempt_")
        || name.starts_with("volatile_")
        || name.starts_with("unaligned_volatile_")
        || name == "nontemporal_store"
        || matches!(
            name,
            "abort"
                | "abort_immediate"
                | "breakpoint"
                | "resumable_breakpoint"
                | "const_allocate"
                | "const_deallocate"
                | "const_make_global"
                | "abstract_allocator_child_alloc"
                | "abstract_allocator_child_dealloc"
                | "va_arg"
                | "va_copy"
                | "va_end"
                | "return_address"
                | "autodiff"
                | "offload"
                | "offload_get_num_devices"
                | "copy"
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
}

pub(crate) fn is_pure_llvm_intrinsic<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    instance: Instance<'tcx>,
) -> bool {
    let Some(link_name) = tcx.codegen_fn_attrs(def_id).symbol_name else { return false };
    let link_name = link_name.as_str();
    if !link_name.starts_with("llvm.") || llvm_intrinsic_has_effect(link_name) {
        return false;
    }
    let env = TypingEnv::fully_monomorphized();
    let sig = tcx.instantiate_bound_regions_with_erased(instance.ty(tcx, env).fn_sig(tcx));
    let output = sig.output();
    sig.inputs().iter().chain(std::iter::once(&output)).all(|ty| {
        !matches!(ty.kind(), ty::Ref(..) | ty::RawPtr(..)) && ty.is_preempt_value(tcx, env)
    })
}

pub(crate) fn def_id_is_pure_intrinsic(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    if let Some(intrinsic) = tcx.intrinsic(def_id) {
        if let ty::Intrinsic::Rustc(name) = intrinsic.name {
            return !rustc_intrinsic_requires_caller(name.as_str());
        }
    }
    if !tcx.is_foreign_item(def_id) {
        return false;
    }
    let Some(link_name) = tcx.codegen_fn_attrs(def_id).symbol_name else { return false };
    let link_name = link_name.as_str();
    if !link_name.starts_with("llvm.") || llvm_intrinsic_has_effect(link_name) {
        return false;
    }
    let sig = tcx.fn_sig(def_id).instantiate_identity().skip_norm_wip().skip_binder();
    let output = sig.output();
    sig.inputs()
        .iter()
        .chain(std::iter::once(&output))
        .all(|ty| !matches!(ty.kind(), ty::Ref(..) | ty::RawPtr(..)))
}

pub(crate) fn is_pure_register_intrinsic<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    instance: Instance<'tcx>,
) -> bool {
    match instance.def {
        ty::InstanceKind::LlvmIntrinsic(did) => is_pure_llvm_intrinsic(tcx, did, instance),
        ty::InstanceKind::Intrinsic(did) if did == def_id => {
            tcx.intrinsic(did).is_some_and(|intrinsic| {
                matches!(intrinsic.name, ty::Intrinsic::Rustc(name)
                    if name.as_str().starts_with("simd_")
                        && !rustc_intrinsic_requires_caller(name.as_str()))
            })
        }
        _ => false,
    }
}

fn llvm_intrinsic_has_effect(link_name: &str) -> bool {
    [
        "fence",
        "atomic",
        "ldxr",
        "stxr",
        "trap",
        "debugtrap",
        "eh.",
        "stacksave",
        "stackrestore",
        "coro.",
        "setcsr",
        "ldmxcsr",
        "stmxcsr",
        "pause",
        "yield",
        "wfe",
        "wfi",
        "sev",
        "hint",
        "prefetch",
        "clflush",
        "va_",
        "frameaddress",
        "returnaddress",
        "sponentry",
        "thread.pointer",
        "wasm.memory",
        "xsave",
        "xrstor",
        "readcyclecounter",
        ".ld",
        ".st",
        "load",
        "store",
        "gather",
        "scatter",
        "memcpy",
        "memmove",
        "memset",
        "assume",
        "lifetime",
    ]
    .iter()
    .any(|effect| link_name.contains(effect))
}
