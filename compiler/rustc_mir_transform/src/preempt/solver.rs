use rustc_data_structures::fingerprint::Fingerprint;
use rustc_data_structures::fx::{FxHashMap, FxHashSet, FxIndexMap};
use rustc_data_structures::stable_hash::{StableHash, StableHasher};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{CrateNum, DefId, LOCAL_CRATE, LocalDefId};
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::middle::preempt::{
    BodyEffect, DeferralCauseKind, PreemptSummary, ReturnObligation, is_preempt_boundary_attr,
    is_preempt_runtime_attr, preempt_root_kind,
};
use rustc_middle::mono::MonoItem;
use rustc_middle::mir::*;
use rustc_middle::ty::{self, Instance, Ty, TyCtxt, TypingEnv};
use std::ops::Deref;

use super::compose::{CallbackBoundaryKind, boundary_callback_arg_mask, compose_callback_into_boundary};
use super::domains::{
    ptr_like_pointee, ty_can_carry_unknown_raw, ty_contains_fn_ptr, ty_contains_ptr_or_ref,
    ty_is_send,
};
use super::sync_locks::{atomic_intrinsic_ordering_flags, is_atomic_rmw};

#[derive(Default)]
struct Node<'tcx> {
    callees: Vec<Instance<'tcx>>,
    body: Option<MaybeOwnedBody<'tcx>>,
    base_summary: Option<PreemptSummary>,
}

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

struct Solver<'tcx> {
    tcx: TyCtxt<'tcx>,
    nodes: FxIndexMap<Instance<'tcx>, Node<'tcx>>,
    summaries: FxHashMap<Instance<'tcx>, PreemptSummary>,
}

impl<'tcx> Solver<'tcx> {
    fn build(&mut self, root: Instance<'tcx>) -> Option<PreemptSummary> {
        if let Some(summary) = special_summary(self.tcx, root)
            && !summary.is_boundary
            && preempt_root_kind(self.tcx, root.def_id())
                != Some(rustc_middle::middle::preempt::PreemptRootKind::Tls)
        {
            self.summaries.insert(root, summary);
            self.nodes.insert(root, Node { base_summary: Some(summary), ..Node::default() });
            return Some(summary);
        }
        let root_refs_local = instance_references_crate(root, LOCAL_CRATE);
        let root_only_stdlib = instance_only_references_stdlib(self.tcx, root);
        let mut pending = vec![root];
        while let Some(instance) = pending.pop() {
            if self.nodes.contains_key(&instance) {
                continue;
            }
            if let Some(summary) = special_summary(self.tcx, instance) {
                self.summaries.insert(instance, summary);
                let callees = self.tcx.preempt_direct_callees(instance).to_vec();
                pending.extend(callees.iter().copied());
                self.nodes.insert(
                    instance,
                    Node { callees, base_summary: Some(summary), ..Node::default() },
                );
                continue;
            }
            let direct_callees = self.tcx.preempt_direct_callees(instance);
            if instance != root
                && ((root_refs_local && !instance_references_crate(instance, LOCAL_CRATE))
                    || (!root_refs_local
                        && !root_only_stdlib
                        && instance_only_references_stdlib(self.tcx, instance))
                    || (instance.def_id().krate != root.def_id().krate
                        && instance.def_id().krate != LOCAL_CRATE
                        && !self
                            .tcx
                            .generics_of(instance.def_id())
                            .requires_monomorphization(self.tcx))
                    || direct_callees.is_empty()
                    || (instance.def_id().krate != LOCAL_CRATE
                        && direct_callees.iter().all(|&sub| {
                            sub != root
                                && (self.tcx.preempt_direct_callees(sub).is_empty()
                                    || (root_refs_local
                                        && !instance_references_crate(sub, LOCAL_CRATE))
                                    || (!root_refs_local
                                        && !root_only_stdlib
                                        && instance_only_references_stdlib(self.tcx, sub)))
                        }))
                    )
            {
                let summary = self.tcx.preempt_mono_summary(instance);
                self.summaries.insert(instance, summary);
                self.nodes.insert(
                    instance,
                    Node { base_summary: Some(summary), ..Node::default() },
                );
                continue;
            }
            let def_id = instance.def_id();
            if !matches!(instance.def, ty::InstanceKind::Shim(_))
                && !self.tcx.is_mir_available(def_id)
            {
                let summary = if def_id.is_local() {
                    PreemptSummary::requires_caller(DeferralCauseKind::MissingCrateMetadata)
                } else {
                    self.tcx.preempt_export_summary(def_id)
                };
                self.summaries.insert(instance, summary);
                self.nodes.insert(
                    instance,
                    Node { base_summary: Some(summary), ..Node::default() },
                );
                continue;
            }
            let body = if instance.args.is_empty() {
                MaybeOwnedBody::Borrowed(self.tcx.instance_mir(instance.def))
            } else {
                MaybeOwnedBody::Owned(fully_monomorphized_body(self.tcx, instance))
            };
            let callees = direct_callees.to_vec();
            pending.extend(callees.iter().copied());
            self.nodes.insert(instance, Node { callees, body: Some(body), base_summary: None });
        }
        for instance in self.nodes.keys().copied().collect::<Vec<_>>() {
            self.summaries.entry(instance).or_insert_with(PreemptSummary::preemptible);
        }
        None
    }

    fn build_batch(&mut self, roots: Vec<Instance<'tcx>>) {
        let mut pending = roots;
        while let Some(instance) = pending.pop() {
            if self.nodes.contains_key(&instance) {
                continue;
            }
            if let Some(summary) = special_summary(self.tcx, instance) {
                self.summaries.insert(instance, summary);
                let callees = self.tcx.preempt_direct_callees(instance).to_vec();
                pending.extend(callees.iter().copied());
                self.nodes.insert(
                    instance,
                    Node { callees, base_summary: Some(summary), ..Node::default() },
                );
                continue;
            }
            let def_id = instance.def_id();
            if !matches!(instance.def, ty::InstanceKind::Shim(_))
                && !self.tcx.is_mir_available(def_id)
            {
                let summary = if def_id.is_local() {
                    PreemptSummary::requires_caller(DeferralCauseKind::MissingCrateMetadata)
                } else {
                    self.tcx.preempt_export_summary(def_id)
                };
                self.summaries.insert(instance, summary);
                self.nodes.insert(
                    instance,
                    Node { base_summary: Some(summary), ..Node::default() },
                );
                continue;
            }
            let body = if instance.args.is_empty() {
                MaybeOwnedBody::Borrowed(self.tcx.instance_mir(instance.def))
            } else {
                MaybeOwnedBody::Owned(fully_monomorphized_body(self.tcx, instance))
            };
            let callees = self.tcx.preempt_direct_callees(instance).to_vec();
            pending.extend(callees.iter().copied());
            self.nodes.insert(instance, Node { callees, body: Some(body), base_summary: None });
        }
        for instance in self.nodes.keys().copied().collect::<Vec<_>>() {
            self.summaries.entry(instance).or_insert_with(PreemptSummary::preemptible);
        }
    }

    fn solve_all(&mut self) {
        let mut index = FxHashMap::default();
        let mut low = FxHashMap::default();
        let mut stack = Vec::new();
        let mut on_stack = FxHashSet::default();
        let mut components = Vec::new();
        let mut next = 0usize;
        let mut ordered = self.nodes.keys().copied().collect::<Vec<_>>();
        let tcx = self.tcx;
        ordered.sort_by_cached_key(|&instance| instance_sort_key(tcx, instance));
        for instance in ordered {
            if !index.contains_key(&instance) {
                self.strong_connect(
                    instance,
                    &mut next,
                    &mut index,
                    &mut low,
                    &mut stack,
                    &mut on_stack,
                    &mut components,
                );
            }
        }
        for component in components {
            let is_singleton_acyclic = component.len() == 1
                && !self
                    .nodes
                    .get(&component[0])
                    .is_some_and(|node| node.callees.contains(&component[0]));
            let max_iters = if is_singleton_acyclic { 1 } else { 4 };
            let mut changed = true;
            for _ in 0..max_iters {
                if !changed {
                    break;
                }
                changed = false;
                for instance in &component {
                    let Some(body) = self.nodes.get(instance).and_then(|node| node.body.as_ref())
                    else {
                        if let Some(base) = self.nodes.get(instance).and_then(|node| node.base_summary)
                        {
                            let callees = &self.nodes[instance].callees;
                            let callback_kind = if base.is_boundary {
                                Some(CallbackBoundaryKind::Trampoline)
                            } else if preempt_root_kind(self.tcx, instance.def_id())
                                == Some(rustc_middle::middle::preempt::PreemptRootKind::Tls)
                            {
                                Some(CallbackBoundaryKind::TlsRoot)
                            } else {
                                None
                            };
                            let mut next_summary = self.summaries[instance];
                            if let Some(kind) = callback_kind {
                                if kind == CallbackBoundaryKind::TlsRoot {
                                    next_summary.is_section_protected_leaf = false;
                                }
                                for callee in callees {
                                    if let Some(callee_summary) = self.summaries.get(callee).copied()
                                    {
                                        next_summary = compose_callback_into_boundary(
                                            base,
                                            next_summary,
                                            kind,
                                            callee_summary,
                                            boundary_callback_arg_mask(
                                                self.tcx, *instance, *callee,
                                            ),
                                        );
                                    }
                                }
                                if kind == CallbackBoundaryKind::TlsRoot
                                    && next_summary.body_effect
                                        == BodyEffect::SelfContainedDeferred
                                    && next_summary.return_obligation == ReturnObligation::None
                                    && self.tcx.is_mir_available(instance.def_id())
                                {
                                    let body = fully_monomorphized_body(self.tcx, *instance);
                                    next_summary.is_section_protected_leaf =
                                        super::analysis::is_section_protected_tls_leaf(
                                            self.tcx,
                                            *instance,
                                            &body,
                                            next_summary,
                                        );
                                }
                            } else {
                                for callee in callees {
                                    if self.summaries.get(callee).is_some_and(|summary| {
                                        summary.return_obligation == ReturnObligation::Poison
                                            || summary.escapes_arg_to_global
                                    }) {
                                        next_summary.return_obligation = ReturnObligation::Poison;
                                        next_summary.primary_cause =
                                            DeferralCauseKind::IndefiniteEscalation;
                                    } else if self.summaries.get(callee).is_some_and(|summary| {
                                        summary.exposes_arg_addr
                                    }) && next_summary.return_obligation == ReturnObligation::None
                                    {
                                        next_summary.return_obligation =
                                            ReturnObligation::TiedToReturn;
                                        next_summary.primary_cause =
                                            DeferralCauseKind::ThreadIdentity;
                                    } else if self.summaries.get(callee).is_some_and(|summary| {
                                        summary.returns_arg_addr
                                    }) && next_summary.return_obligation == ReturnObligation::None
                                    {
                                        next_summary.return_obligation =
                                            ReturnObligation::TiedToReturn;
                                        next_summary.primary_cause = DeferralCauseKind::TlsRoot;
                                    } else if let Some(summary) = self.summaries.get(callee)
                                        && summary.return_obligation
                                            == ReturnObligation::TiedToReturn
                                        && next_summary.return_obligation
                                            == ReturnObligation::None
                                    {
                                        next_summary.return_obligation =
                                            ReturnObligation::TiedToReturn;
                                        next_summary.primary_cause = summary.primary_cause;
                                    } else if self.summaries.get(callee).is_some_and(|summary| {
                                        summary.body_effect == BodyEffect::RequiresCallerDeferral
                                            || summary.return_obligation
                                                != ReturnObligation::None
                                    }) && next_summary.return_obligation != ReturnObligation::Poison
                                    {
                                        next_summary.return_obligation =
                                            ReturnObligation::TiedToArgs(2);
                                    }
                                }
                            }
                            if self.summaries.get(instance).copied() != Some(next_summary) {
                                self.summaries.insert(*instance, next_summary);
                                changed = true;
                            }
                        }
                        continue;
                    };
                    let next = super::analysis::analyze_summary(
                        self.tcx,
                        *instance,
                        body,
                        &self.summaries,
                    );
                    if self.summaries.get(instance).copied() != Some(next) {
                        self.summaries.insert(*instance, next);
                        changed = true;
                    }
                }
            }
            if !is_singleton_acyclic && changed {
                for instance in component {
                    self.summaries.insert(
                        instance,
                        PreemptSummary::requires_caller(DeferralCauseKind::OpaqueIndirectCall),
                    );
                }
            }
        }
    }

    fn solve(&mut self, root: Instance<'tcx>) -> PreemptSummary {
        self.solve_all();
        self.summaries.get(&root).copied().unwrap_or_else(|| {
            PreemptSummary::requires_caller(DeferralCauseKind::MissingCrateMetadata)
        })
    }

    fn strong_connect(
        &self,
        instance: Instance<'tcx>,
        next: &mut usize,
        index: &mut FxHashMap<Instance<'tcx>, usize>,
        low: &mut FxHashMap<Instance<'tcx>, usize>,
        stack: &mut Vec<Instance<'tcx>>,
        on_stack: &mut FxHashSet<Instance<'tcx>>,
        components: &mut Vec<Vec<Instance<'tcx>>>,
    ) {
        let current = *next;
        *next += 1;
        index.insert(instance, current);
        low.insert(instance, current);
        stack.push(instance);
        on_stack.insert(instance);
        let callees = self.nodes.get(&instance).map_or_else(Vec::new, |node| node.callees.clone());
        for callee in callees {
            if !index.contains_key(&callee) {
                self.strong_connect(callee, next, index, low, stack, on_stack, components);
                let value = low[&instance].min(low[&callee]);
                low.insert(instance, value);
            } else if on_stack.contains(&callee) {
                let value = low[&instance].min(index[&callee]);
                low.insert(instance, value);
            }
        }
        if low[&instance] == index[&instance] {
            let mut component = Vec::new();
            loop {
                let member = stack.pop().unwrap();
                on_stack.remove(&member);
                component.push(member);
                if member == instance {
                    break;
                }
            }
            components.push(component);
        }
    }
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
    let mut solver = Solver { tcx, nodes: FxIndexMap::default(), summaries: FxHashMap::default() };
    if let Some(summary) = solver.build(root) {
        return summary;
    }
    solver.solve(root)
}

pub(crate) fn compute_preempt_codegen_summaries<'tcx>(
    tcx: TyCtxt<'tcx>,
    _key: (),
) -> &'tcx [(Fingerprint, Instance<'tcx>, PreemptSummary)] {
    if !tcx.sess.opts.unstable_opts.preempt_mode.is_enabled() {
        return &[];
    }
    let partitions = tcx.collect_and_partition_mono_items(());
    let mut roots = Vec::new();
    for cgu in partitions.codegen_units {
        for (mono_item, _) in cgu.items() {
            if let MonoItem::Fn(instance) = *mono_item {
                roots.push(instance);
            }
        }
    }
    roots.sort_by_cached_key(|&instance| instance_sort_key(tcx, instance));
    roots.dedup();
    let mut solver = Solver { tcx, nodes: FxIndexMap::default(), summaries: FxHashMap::default() };
    solver.build_batch(roots);
    solver.solve_all();
    let mut entries = solver
        .nodes
        .keys()
        .filter_map(|&instance| {
            solver
                .summaries
                .get(&instance)
                .copied()
                .map(|summary| (instance_sort_key(tcx, instance), instance, summary))
        })
        .collect::<Vec<_>>();
    entries.sort_by_key(|&(key, _, _)| key);
    tcx.arena.alloc_from_iter(entries)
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

fn is_unit_or_unit_result<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    match ty.kind() {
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
