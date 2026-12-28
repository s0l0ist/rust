use rustc_attr_ir::find_attr;
pub use rustc_attr_ir::PreemptRootKind;
use rustc_data_structures::fingerprint::Fingerprint;
use rustc_data_structures::stable_hash::{StableHash, StableHasher};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_macros::{Decodable, Encodable, StableHash};
use rustc_span::sym;

use crate::ty::{self, Ty, TyCtxt};

/// Incremented whenever `PreemptSummary` layout or preemption incremental
/// semantics change so local builds without a git commit hash cleanly
/// invalidate stale `dep-graph.bin` caches when `-Zpreempt-mode` is enabled.
pub const PREEMPT_SUMMARY_SCHEMA_VERSION: u32 = 10;

pub fn instance_stable_key<'tcx>(tcx: TyCtxt<'tcx>, instance: ty::Instance<'tcx>) -> Fingerprint {
    tcx.with_stable_hashing_context(|mut hcx| {
        let mut hasher = StableHasher::new();
        instance.stable_hash(&mut hcx, &mut hasher);
        hasher.finish()
    })
}

pub fn lookup_codegen_summary<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: ty::Instance<'tcx>,
) -> PreemptSummary {
    if !tcx.sess.opts.unstable_opts.preempt_mode.is_enabled() {
        return PreemptSummary::preemptible();
    }
    let summaries = tcx.preempt_codegen_summaries(());
    let key = instance_stable_key(tcx, instance);
    if let Ok(idx) = summaries.binary_search_by_key(&key, |&(k, _, _)| k) {
        let mut i = idx;
        while i > 0 && summaries[i - 1].0 == key {
            i -= 1;
        }
        while i < summaries.len() && summaries[i].0 == key {
            if summaries[i].1 == instance {
                return summaries[i].2;
            }
            i += 1;
        }
    }
    tcx.preempt_mono_summary(instance)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default, Decodable, Encodable, StableHash)]
#[repr(u8)]
pub enum BodyEffect {
    Preemptible = 0,
    SelfContainedDeferred = 1,
    #[default]
    RequiresCallerDeferral = 2,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default, Decodable, Encodable, StableHash)]
pub enum ReturnObligation {
    #[default]
    None,
    TiedToReturn,
    TiedToArgs(u64),
    Poison,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default, Decodable, Encodable, StableHash)]
#[repr(u32)]
pub enum DeferralCauseKind {
    #[default]
    Unknown = 0,
    TlsRoot = 1,
    ThreadIdentity = 2,
    UnsafeNonPriv = 3,
    UnresolvedRawPtr = 4,
    EscapingTlsHandle = 5,
    OpaqueIndirectCall = 6,
    ForeignFunctionCall = 7,
    InlineAssembly = 8,
    MissingCrateMetadata = 9,
    SpinOrBlockingSync = 10,
    IndefiniteEscalation = 11,
    UnwindCleanup = 12,
    EncapsulatedTlsMethod = 13,
}

impl DeferralCauseKind {
    #[inline]
    pub fn as_u32(self) -> u32 {
        self as u32
    }

    pub fn label(self) -> &'static str {
        match self {
            Self::Unknown => "unknown",
            Self::TlsRoot => "tls-root",
            Self::ThreadIdentity => "thread-identity",
            Self::UnsafeNonPriv => "unsafe-non-private",
            Self::UnresolvedRawPtr => "unresolved-raw-pointer",
            Self::EscapingTlsHandle => "escaping-tls-handle",
            Self::OpaqueIndirectCall => "opaque-indirect-call",
            Self::ForeignFunctionCall => "foreign-function-call",
            Self::InlineAssembly => "inline-assembly",
            Self::MissingCrateMetadata => "missing-crate-metadata",
            Self::SpinOrBlockingSync => "spin-or-blocking-sync",
            Self::IndefiniteEscalation => "indefinite-escalation",
            Self::UnwindCleanup => "unwind-cleanup",
            Self::EncapsulatedTlsMethod => "encapsulated-tls-method",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default, Decodable, Encodable, StableHash)]
pub struct PreemptSummary {
    pub body_effect: BodyEffect,
    pub return_obligation: ReturnObligation,
    pub primary_cause: DeferralCauseKind,
    pub is_runtime_internal: bool,
    pub is_boundary: bool,
    pub has_sync_acquire: bool,
    pub has_sync_release: bool,
    pub arg_to_ret_mask: u64,
    pub exposes_arg_addr: bool,
    pub returns_arg_addr: bool,
    pub escapes_arg_to_global: bool,
    pub returns_unknown_raw: bool,
    pub stores_arg_to_upvar: bool,
    pub unknown_raw_args_mask: u64,
    pub is_section_protected_leaf: bool,
}

impl PreemptSummary {
    #[inline]
    pub const fn preemptible() -> Self {
        Self {
            body_effect: BodyEffect::Preemptible,
            return_obligation: ReturnObligation::None,
            primary_cause: DeferralCauseKind::Unknown,
            is_runtime_internal: false,
            is_boundary: false,
            has_sync_acquire: false,
            has_sync_release: false,
            arg_to_ret_mask: 0,
            exposes_arg_addr: false,
            returns_arg_addr: false,
            escapes_arg_to_global: false,
            returns_unknown_raw: false,
            stores_arg_to_upvar: false,
            unknown_raw_args_mask: 0,
            is_section_protected_leaf: false,
        }
    }

    #[inline]
    pub const fn self_contained(cause: DeferralCauseKind) -> Self {
        Self {
            body_effect: BodyEffect::SelfContainedDeferred,
            primary_cause: cause,
            ..Self::preemptible()
        }
    }

    #[inline]
    pub const fn requires_caller(cause: DeferralCauseKind) -> Self {
        Self {
            body_effect: BodyEffect::RequiresCallerDeferral,
            primary_cause: cause,
            ..Self::preemptible()
        }
    }

    #[inline]
    pub const fn runtime_internal() -> Self {
        Self {
            is_runtime_internal: true,
            ..Self::requires_caller(DeferralCauseKind::Unknown)
        }
    }

    #[inline]
    pub const fn is_preemptible(self) -> bool {
        matches!(self.body_effect, BodyEffect::Preemptible)
            && matches!(self.return_obligation, ReturnObligation::None)
            && !self.is_runtime_internal
            && !self.is_boundary
    }

    /// Returns `true` when this summary only reports `ReturnObligation::Poison`
    /// and the target function is self-instrumented, meaning it already emits
    /// `preempt_defer_poison()` dynamically on its originating basic block.
    #[inline]
    pub fn self_emits_poison(self, tcx: TyCtxt<'_>, def_id: DefId) -> bool {
        self.return_obligation == ReturnObligation::Poison
            && self.body_effect != BodyEffect::RequiresCallerDeferral
            && !self.is_runtime_internal
            && !self.is_boundary
            && preempt_root_kind(tcx, def_id).is_none()
            && !tcx.is_foreign_item(def_id)
            && !has_preempt_uninstrumented_attr(tcx, def_id)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default, Decodable, Encodable, StableHash)]
pub struct PreemptIndirectSpec {
    pub cause: DeferralCauseKind,
    pub poison: bool,
}

fn can_have_preempt_attr(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    matches!(
        tcx.def_kind(def_id),
        DefKind::Mod
            | DefKind::Fn
            | DefKind::AssocFn
            | DefKind::Impl { .. }
            | DefKind::Closure
            | DefKind::SyntheticCoroutineBody
    )
}

const ATTR_UNINSTRUMENTED: usize = 1 << 0;
const ATTR_TRAMPOLINE: usize = 1 << 1;
const ATTR_RUNTIME: usize = 1 << 2;
const ATTR_BOUNDARY: usize = 1 << 3;
const ATTR_ROOT_SHIFT: u32 = 4;
const ATTR_ROOT_MASK: usize = 0b11 << ATTR_ROOT_SHIFT;

pub fn compute_preempt_def_attrs(tcx: TyCtxt<'_>, def_id: DefId) -> usize {
    if !tcx.sess.opts.unstable_opts.preempt_mode.is_enabled() {
        return 0;
    }
    let mut bits = 0usize;
    if matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn)
        && find_attr!(
            tcx,
            def_id,
            PreemptUninstrumented { trampoline: true, .. } => true
        )
        .unwrap_or(false)
    {
        bits |= ATTR_TRAMPOLINE;
    }
    if can_have_preempt_attr(tcx, def_id)
        && let Some(kind) = find_attr!(tcx, def_id, RustcPreemptRoot(kind, _) => Some(*kind)).flatten()
    {
        let encoded = match kind {
            PreemptRootKind::Tls => 1,
            PreemptRootKind::ThreadId => 2,
            PreemptRootKind::SyncWait => 3,
        };
        bits |= encoded << ATTR_ROOT_SHIFT;
    }
    {
        let mut current = def_id;
        loop {
            if can_have_preempt_attr(tcx, current)
                && find_attr!(tcx, current, PreemptUninstrumented { .. })
            {
                bits |= ATTR_UNINSTRUMENTED;
                break;
            }
            let Some(parent) = tcx.opt_parent(current) else {
                break;
            };
            current = parent;
        }
    }
    {
        let mut current = def_id;
        loop {
            let is_diagnostic_item = tcx.get_diagnostic_name(current).is_some_and(|name| {
                matches!(
                    name,
                    sym::preempt_internal_runtime
                        | sym::preempt_defer_enter
                        | sym::preempt_defer_exit
                        | sym::preempt_defer_poison
                        | sym::preempt_safepoint_poll
                        | sym::preempt_compiler_enter
                        | sym::preempt_compiler_enter_fast
                        | sym::preempt_compiler_exit
                        | sym::preempt_compiler_poison
                        | sym::preempt_compiler_poll_point
                )
            });
            if (can_have_preempt_attr(tcx, current)
                && find_attr!(tcx, current, RustcPreemptRuntime(..)))
                || is_diagnostic_item
            {
                bits |= ATTR_RUNTIME;
                break;
            }
            let Some(parent) = tcx.opt_parent(current) else {
                break;
            };
            current = parent;
        }
    }
    if can_have_preempt_attr(tcx, def_id) {
        let mut current = def_id;
        loop {
            let is_trampoline = matches!(tcx.def_kind(current), DefKind::Fn | DefKind::AssocFn)
                && find_attr!(
                    tcx,
                    current,
                    PreemptUninstrumented { trampoline: true, .. } => true
                )
                .unwrap_or(false);
            if can_have_preempt_attr(tcx, current)
                && (find_attr!(tcx, current, RustcPreemptBoundary(..)) || is_trampoline)
            {
                bits |= ATTR_BOUNDARY;
                break;
            }
            if !matches!(
                tcx.def_kind(current),
                DefKind::Closure | DefKind::SyntheticCoroutineBody
            ) {
                break;
            }
            let Some(parent) = tcx.opt_parent(current) else {
                break;
            };
            current = parent;
        }
    }
    bits
}

pub fn has_preempt_uninstrumented_attr(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    tcx.sess.opts.unstable_opts.preempt_mode.is_enabled()
        && (tcx.preempt_def_attrs(def_id) & ATTR_UNINSTRUMENTED) != 0
}

pub fn is_preempt_uninstrumented_trampoline(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    tcx.sess.opts.unstable_opts.preempt_mode.is_enabled()
        && (tcx.preempt_def_attrs(def_id) & ATTR_TRAMPOLINE) != 0
}

pub fn preempt_root_kind(tcx: TyCtxt<'_>, def_id: DefId) -> Option<PreemptRootKind> {
    if !tcx.sess.opts.unstable_opts.preempt_mode.is_enabled() {
        return None;
    }
    match (tcx.preempt_def_attrs(def_id) & ATTR_ROOT_MASK) >> ATTR_ROOT_SHIFT {
        1 => Some(PreemptRootKind::Tls),
        2 => Some(PreemptRootKind::ThreadId),
        3 => Some(PreemptRootKind::SyncWait),
        _ => None,
    }
}

pub fn is_preempt_runtime_attr(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    tcx.sess.opts.unstable_opts.preempt_mode.is_enabled()
        && (tcx.preempt_def_attrs(def_id) & ATTR_RUNTIME) != 0
}

pub fn is_preempt_boundary_attr(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    tcx.sess.opts.unstable_opts.preempt_mode.is_enabled()
        && (tcx.preempt_def_attrs(def_id) & ATTR_BOUNDARY) != 0
}

pub fn wrap_indirect_preempt_instance<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: ty::Instance<'tcx>,
) -> ty::Instance<'tcx> {
    if !tcx.sess.opts.unstable_opts.preempt_mode.is_enabled()
        || tcx.is_compiler_builtins(rustc_hir::def_id::LOCAL_CRATE)
    {
        return instance;
    }
    let make_reason = |target: ty::Instance<'tcx>| {
        let summary = tcx.preempt_mono_summary(target);
        let self_emitted_poison = summary.self_emits_poison(tcx, target.def_id());
        let required = summary.body_effect == BodyEffect::RequiresCallerDeferral
            || (summary.return_obligation != ReturnObligation::None && !self_emitted_poison)
            || summary.returns_unknown_raw;
        if !required || summary.is_runtime_internal || summary.is_boundary {
            return None;
        }
        let def_id = target.def_id();
        if tcx.is_foreign_item(def_id)
            || (matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn)
                && tcx
                    .codegen_fn_attrs(def_id)
                    .flags
                    .contains(crate::middle::codegen_fn_attrs::CodegenFnAttrFlags::NAKED))
        {
            return None;
        }
        let env = ty::TypingEnv::fully_monomorphized();
        let target_ty = target.ty(tcx, env);
        if matches!(target_ty.kind(), ty::FnDef(..) | ty::FnPtr(..))
            && !target_ty.fn_sig_abi(tcx).is_rustic_abi()
        {
            return None;
        }
        let output_ty = match target_ty.kind() {
            ty::FnDef(..) | ty::FnPtr(..) => {
                Some(tcx.instantiate_bound_regions_with_erased(target_ty.fn_sig(tcx)).output())
            }
            ty::Closure(_, args) => {
                Some(tcx.instantiate_bound_regions_with_erased(args.as_closure().sig()).output())
            }
            _ => None,
        };
        let ret_is_guard = output_ty.is_some_and(|ty| !ty.is_preempt_guard_free(tcx, env));
        let poison = (summary.return_obligation == ReturnObligation::Poison
            && !self_emitted_poison)
            || (summary.return_obligation == ReturnObligation::TiedToReturn && !ret_is_guard)
            || summary.returns_unknown_raw;
        Some(ty::ReifyReason::PreemptIndirect {
            poison,
            track_caller: target.def.requires_caller_location(tcx),
        })
    };
    match instance.def {
        ty::InstanceKind::Item(def_id)
            if matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn) =>
        {
            let Some(reason) = make_reason(instance) else { return instance };
            ty::Instance {
                def: ty::InstanceKind::Shim(ty::ShimKind::Reify(
                    def_id,
                    Some(reason),
                )),
                args: instance.args,
            }
        }
        ty::InstanceKind::Shim(ty::ShimKind::Reify(
            _,
            Some(ty::ReifyReason::PreemptIndirect { .. }),
        )) => instance,
        ty::InstanceKind::Shim(ty::ShimKind::Reify(def_id, _))
        | ty::InstanceKind::Shim(ty::ShimKind::VTable(def_id)) => {
            let env = ty::TypingEnv::fully_monomorphized();
            let Ok(Some(target)) = ty::Instance::try_resolve(tcx, env, def_id, instance.args) else {
                return instance;
            };
            let Some(reason) = make_reason(target) else { return instance };
            ty::Instance {
                def: ty::InstanceKind::Shim(ty::ShimKind::Reify(def_id, Some(reason))),
                args: instance.args,
            }
        }
        ty::InstanceKind::Shim(ty::ShimKind::ClosureOnce {
            call_once,
            closure,
            track_caller,
        }) => {
            let Some(ty::Closure(_, args)) = instance.args.types().next().map(Ty::kind) else {
                return instance;
            };
            let closure_instance = ty::Instance::new_raw(closure, args);
            let Some(mut reason) = make_reason(closure_instance) else { return instance };
            reason = ty::ReifyReason::PreemptIndirect { poison: matches!(reason, ty::ReifyReason::PreemptIndirect { poison: true, .. }), track_caller };
            ty::Instance {
                def: ty::InstanceKind::Shim(ty::ShimKind::Reify(call_once, Some(reason))),
                args: instance.args,
            }
        }
        ty::InstanceKind::Shim(ty::ShimKind::DropGlue(..)) => {
            let Some(reason) = make_reason(instance) else { return instance };
            ty::Instance {
                def: ty::InstanceKind::Shim(ty::ShimKind::Reify(instance.def_id(), Some(reason))),
                args: instance.args,
            }
        }
        _ => instance,
    }
}
