use rustc_attr_ir::find_attr;
use rustc_attr_ir::lang_items::LangItem;
pub use rustc_attr_ir::PreemptRootKind;
use rustc_data_structures::fingerprint::Fingerprint;
use rustc_data_structures::stable_hash::{StableHash, StableHasher};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_macros::{Decodable, Encodable, StableHash};
use rustc_span::{sym, DUMMY_SP};

use crate::ty::{self, Ty, TyCtxt};

/// Incremented whenever `PreemptSummary` layout or preemption incremental
/// semantics change so local builds without a git commit hash cleanly
/// invalidate stale `dep-graph.bin` caches when `-Zpreempt-mode` is enabled.
pub const PREEMPT_SUMMARY_SCHEMA_VERSION: u32 = 18;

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
    tcx.preempt_mono_summary(instance)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default, Decodable, Encodable, StableHash)]
pub struct PreemptTyProps(u8);

impl PreemptTyProps {
    pub const EMPTY: Self = Self(0);
    /// Type owns a `!Send` existential `dyn` trait object.
    pub const OWNS_DYN: Self = Self(1 << 0);
    /// Type contains a raw pointer, reference, `dyn`, `fn` pointer, or owning pointer container.
    pub const CONTAINS_PTR_OR_REF: Self = Self(1 << 1);
    /// Type contains a function pointer (`ty::FnPtr`), walking concrete ADT fields.
    pub const CONTAINS_FN_PTR: Self = Self(1 << 2);
    /// Bare `Arc`/`Rc`/`Weak`, or recursive `Option`/`Result`/`Poll` wrapping them with no
    /// non-refcount `needs_drop` sibling payload.
    pub const IS_REFCOUNT_WRAPPER: Self = Self(1 << 3);
    /// Type contains a shared reference `&T` that does not implement `Send`.
    pub const CONTAINS_NON_SEND_SHARED_REF: Self = Self(1 << 4);

    #[inline]
    pub const fn empty() -> Self {
        Self::EMPTY
    }

    #[inline]
    pub const fn from_bits_truncate(bits: u8) -> Self {
        Self(bits & 0x1f)
    }

    #[inline]
    pub const fn bits(self) -> u8 {
        self.0
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    #[inline]
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }

    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    #[inline]
    pub fn insert(&mut self, other: Self) {
        self.0 |= other.0;
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Decodable, Encodable, StableHash)]
#[repr(u8)]
pub enum FnRole {
    #[default]
    Normal = 0,
    SectionLeaf = 1,
    BoundaryTrampoline = 2,
    RuntimeInternal = 3,
}

impl FnRole {
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        if (self as u8) >= (other as u8) { self } else { other }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Decodable, Encodable, StableHash)]
#[repr(u8)]
pub enum BodyEffect {
    Preemptible = 0,
    SelfContainedDeferred = 1,
    #[default]
    RequiresCallerDeferral = 2,
}

impl BodyEffect {
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        if (self as u8) >= (other as u8) { self } else { other }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default, Decodable, Encodable, StableHash)]
pub struct SummaryFlags(u32);

impl SummaryFlags {
    pub const EMPTY: Self = Self(0);
    pub const RETURNS_GUARD: Self = Self(1 << 0);
    pub const RETURNS_TLS_ORIGIN: Self = Self(1 << 1);
    pub const RETURNS_THREAD_ID: Self = Self(1 << 2);
    pub const RETURNS_UNKNOWN_RAW: Self = Self(1 << 3);
    pub const RETURNS_TLS_VALUE: Self = Self(1 << 4);
    pub const SELF_EMITS_POISON: Self = Self(1 << 5);
    pub const CALLER_MUST_POISON: Self = Self(1 << 6);
    pub const HAS_UNRELEASED_ACQUIRE: Self = Self(1 << 7);
    pub const HAS_UNACQUIRED_RELEASE: Self = Self(1 << 8);
    pub const EXPOSES_ARG_ADDR: Self = Self(1 << 9);
    pub const RETURNS_ARG_ADDR: Self = Self(1 << 10);
    pub const ESCAPES_ARG_TO_GLOBAL: Self = Self(1 << 11);
    pub const STORES_ARG_TO_UPVAR: Self = Self(1 << 12);
    pub const HAS_LOOP_OR_OPAQUE_CALL: Self = Self(1 << 13);

    const ALL_BITS: u32 = (1 << 14) - 1;

    #[inline]
    pub const fn empty() -> Self {
        Self::EMPTY
    }

    #[inline]
    pub const fn from_bits_truncate(bits: u32) -> Self {
        Self(bits & Self::ALL_BITS)
    }

    #[inline]
    pub const fn bits(self) -> u32 {
        self.0
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    #[inline]
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }

    #[inline]
    pub const fn intersects(self, other: Self) -> bool {
        (self.0 & other.0) != 0
    }

    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    #[inline]
    pub fn insert(&mut self, other: Self) {
        self.0 |= other.0;
    }

    #[inline]
    pub fn remove(&mut self, other: Self) {
        self.0 &= !other.0;
    }

    pub fn flag_names(self) -> Vec<&'static str> {
        const ALL: &[(SummaryFlags, &str)] = &[
            (SummaryFlags::RETURNS_GUARD, "RETURNS_GUARD"),
            (SummaryFlags::RETURNS_TLS_ORIGIN, "RETURNS_TLS_ORIGIN"),
            (SummaryFlags::RETURNS_THREAD_ID, "RETURNS_THREAD_ID"),
            (SummaryFlags::RETURNS_UNKNOWN_RAW, "RETURNS_UNKNOWN_RAW"),
            (SummaryFlags::RETURNS_TLS_VALUE, "RETURNS_TLS_VALUE"),
            (SummaryFlags::SELF_EMITS_POISON, "SELF_EMITS_POISON"),
            (SummaryFlags::CALLER_MUST_POISON, "CALLER_MUST_POISON"),
            (SummaryFlags::HAS_UNRELEASED_ACQUIRE, "HAS_UNRELEASED_ACQUIRE"),
            (SummaryFlags::HAS_UNACQUIRED_RELEASE, "HAS_UNACQUIRED_RELEASE"),
            (SummaryFlags::EXPOSES_ARG_ADDR, "EXPOSES_ARG_ADDR"),
            (SummaryFlags::RETURNS_ARG_ADDR, "RETURNS_ARG_ADDR"),
            (SummaryFlags::ESCAPES_ARG_TO_GLOBAL, "ESCAPES_ARG_TO_GLOBAL"),
            (SummaryFlags::STORES_ARG_TO_UPVAR, "STORES_ARG_TO_UPVAR"),
            (SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL, "HAS_LOOP_OR_OPAQUE_CALL"),
        ];
        let mut names = Vec::new();
        for &(flag, name) in ALL {
            if self.contains(flag) {
                names.push(name);
            }
        }
        names
    }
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

/// Opaque diagnostic-only cause label attached to a `PreemptSummary`.
/// Exposes only formatting and numeric IDs so soundness logic cannot branch on it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default, Decodable, Encodable, StableHash)]
pub struct DiagnosticCause(DeferralCauseKind);

impl DiagnosticCause {
    #[inline]
    pub const fn new(kind: DeferralCauseKind) -> Self {
        Self(kind)
    }

    #[inline]
    pub const fn unknown() -> Self {
        Self(DeferralCauseKind::Unknown)
    }

    #[inline]
    pub const fn is_unknown(self) -> bool {
        (self.0 as u32) == (DeferralCauseKind::Unknown as u32)
    }

    #[inline]
    pub const fn as_u32(self) -> u32 {
        self.0 as u32
    }

    #[inline]
    pub fn label(self) -> &'static str {
        self.0.label()
    }

    /// Associative, commutative, idempotent diagnostic merge with `Unknown` as identity.
    #[inline]
    pub const fn merge(self, other: Self) -> Self {
        if self.is_unknown() {
            other
        } else if other.is_unknown() {
            self
        } else if self.as_u32() >= other.as_u32() {
            self
        } else {
            other
        }
    }
}

impl From<DeferralCauseKind> for DiagnosticCause {
    #[inline]
    fn from(kind: DeferralCauseKind) -> Self {
        Self(kind)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IndirectShimDecision {
    None,
    DeferOnly,
    Poison,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default, Decodable, Encodable, StableHash)]
pub struct PreemptSummary {
    pub role: FnRole,
    pub body_effect: BodyEffect,
    pub flags: SummaryFlags,
    pub guard_args_mask: u64,
    pub tls_args_mask: u64,
    pub unknown_raw_args_mask: u64,
    pub arg_to_ret_mask: u64,
    /// Bit `(dst_arg * 8 + src_arg)` means `src_arg` may be stored into mutable carrier `dst_arg`.
    pub arg_to_arg_matrix: u64,
    pub diagnostic_cause: DiagnosticCause,
}

impl PreemptSummary {
    #[inline]
    pub const fn preemptible() -> Self {
        Self {
            role: FnRole::Normal,
            body_effect: BodyEffect::Preemptible,
            flags: SummaryFlags::EMPTY,
            guard_args_mask: 0,
            tls_args_mask: 0,
            unknown_raw_args_mask: 0,
            arg_to_ret_mask: 0,
            arg_to_arg_matrix: 0,
            diagnostic_cause: DiagnosticCause::unknown(),
        }
    }

    #[inline]
    pub const fn arg_to_arg_bit(dst_arg: usize, src_arg: usize) -> u64 {
        if dst_arg < 8 && src_arg < 8 { 1u64 << (dst_arg * 8 + src_arg) } else { 0 }
    }

    #[inline]
    pub const fn arg_to_arg_sources(self, dst_arg: usize) -> u8 {
        if dst_arg < 8 { ((self.arg_to_arg_matrix >> (dst_arg * 8)) & 0xff) as u8 } else { 0 }
    }

    #[inline]
    pub const fn arg_flows_to_arg(self, src_arg: usize, dst_arg: usize) -> bool {
        dst_arg < 8
            && src_arg < 8
            && (self.arg_to_arg_matrix & Self::arg_to_arg_bit(dst_arg, src_arg)) != 0
    }

    #[inline]
    pub const fn self_contained(cause: DeferralCauseKind) -> Self {
        Self {
            body_effect: BodyEffect::SelfContainedDeferred,
            diagnostic_cause: DiagnosticCause::new(cause),
            ..Self::preemptible()
        }
    }

    #[inline]
    pub const fn requires_caller(cause: DeferralCauseKind) -> Self {
        Self {
            body_effect: BodyEffect::RequiresCallerDeferral,
            diagnostic_cause: DiagnosticCause::new(cause),
            ..Self::preemptible()
        }
    }

    #[inline]
    pub const fn runtime_internal() -> Self {
        Self {
            role: FnRole::RuntimeInternal,
            ..Self::requires_caller(DeferralCauseKind::Unknown)
        }
    }

    #[inline]
    pub const fn boundary() -> Self {
        Self {
            role: FnRole::BoundaryTrampoline,
            ..Self::preemptible()
        }
    }

    #[inline]
    pub const fn is_runtime_internal(self) -> bool {
        matches!(self.role, FnRole::RuntimeInternal)
    }

    #[inline]
    pub const fn is_boundary(self) -> bool {
        matches!(self.role, FnRole::BoundaryTrampoline)
    }

    #[inline]
    pub const fn is_section_protected_leaf(self) -> bool {
        matches!(self.role, FnRole::SectionLeaf)
    }

    #[inline]
    pub const fn has_any_return_obligation(self) -> bool {
        self.flags.intersects(SummaryFlags::from_bits_truncate(
            SummaryFlags::RETURNS_GUARD.bits()
                | SummaryFlags::RETURNS_TLS_ORIGIN.bits()
                | SummaryFlags::RETURNS_THREAD_ID.bits()
                | SummaryFlags::SELF_EMITS_POISON.bits()
                | SummaryFlags::CALLER_MUST_POISON.bits(),
        )) || self.guard_args_mask != 0
            || self.tls_args_mask != 0
    }

    #[inline]
    pub const fn is_preemptible(self) -> bool {
        matches!(self.role, FnRole::Normal)
            && matches!(self.body_effect, BodyEffect::Preemptible)
            && !self.has_any_return_obligation()
    }

    /// Pure associative, commutative, idempotent join on the product summary lattice.
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        Self {
            role: self.role.join(other.role),
            body_effect: self.body_effect.join(other.body_effect),
            flags: self.flags.union(other.flags),
            guard_args_mask: self.guard_args_mask | other.guard_args_mask,
            tls_args_mask: self.tls_args_mask | other.tls_args_mask,
            unknown_raw_args_mask: self.unknown_raw_args_mask | other.unknown_raw_args_mask,
            arg_to_ret_mask: self.arg_to_ret_mask | other.arg_to_ret_mask,
            arg_to_arg_matrix: self.arg_to_arg_matrix | other.arg_to_arg_matrix,
            diagnostic_cause: self.diagnostic_cause.merge(other.diagnostic_cause),
        }
    }

    /// Unified callee-side indirect shim decision derived strictly from orthogonal flags.
    /// `RETURNS_UNKNOWN_RAW` is handled by callers at indirect call sites, and
    /// `SELF_EMITS_POISON` alone never suppresses `RETURNS_GUARD`/`RETURNS_TLS_ORIGIN`/arg masks.
    #[inline]
    pub const fn indirect_shim_decision(self, output_is_guard_free: bool) -> IndirectShimDecision {
        if matches!(self.role, FnRole::RuntimeInternal | FnRole::BoundaryTrampoline) {
            return IndirectShimDecision::None;
        }
        let needs_poison = self.flags.contains(SummaryFlags::CALLER_MUST_POISON)
            || self.flags.contains(SummaryFlags::RETURNS_TLS_ORIGIN)
            || ((self.flags.contains(SummaryFlags::RETURNS_GUARD)
                || self.flags.contains(SummaryFlags::RETURNS_THREAD_ID))
                && output_is_guard_free)
            || self.guard_args_mask != 0
            || self.tls_args_mask != 0;
        if needs_poison {
            IndirectShimDecision::Poison
        } else if matches!(self.body_effect, BodyEffect::RequiresCallerDeferral) {
            IndirectShimDecision::DeferOnly
        } else {
            IndirectShimDecision::None
        }
    }

    /// Diagnostic/JSONL compatibility summary string for external tooling and audit tests.
    pub fn report_obligation_label(self) -> String {
        if self.flags.contains(SummaryFlags::CALLER_MUST_POISON)
            || self.flags.contains(SummaryFlags::SELF_EMITS_POISON)
        {
            "Poison".to_owned()
        } else if self.flags.contains(SummaryFlags::RETURNS_GUARD)
            || self.flags.contains(SummaryFlags::RETURNS_TLS_ORIGIN)
            || self.flags.contains(SummaryFlags::RETURNS_THREAD_ID)
        {
            "TiedToReturn".to_owned()
        } else if (self.guard_args_mask | self.tls_args_mask) != 0 {
            format!("TiedToArgs({})", self.guard_args_mask | self.tls_args_mask)
        } else {
            "None".to_owned()
        }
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
                        | sym::preempt_compiler_exit_with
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

pub fn matches_preempt_trace_filter(filter: &str, candidate: &str) -> bool {
    if filter == "all" || filter == "*" {
        return true;
    }
    filter
        .split(',')
        .map(str::trim)
        .filter(|part| !part.is_empty())
        .any(|part| part == "all" || part == "*" || candidate.contains(part))
}

pub fn indirect_shim_decision_for_instance<'tcx>(
    tcx: TyCtxt<'tcx>,
    target: ty::Instance<'tcx>,
    summary: PreemptSummary,
) -> (IndirectShimDecision, bool) {
    if summary.is_runtime_internal()
        || summary.is_boundary()
        || (summary.body_effect != BodyEffect::RequiresCallerDeferral
            && !summary.has_any_return_obligation())
    {
        return (IndirectShimDecision::None, true);
    }
    let def_id = target.def_id();
    if tcx.is_foreign_item(def_id)
        || (matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn)
            && tcx
                .codegen_fn_attrs(def_id)
                .flags
                .contains(crate::middle::codegen_fn_attrs::CodegenFnAttrFlags::NAKED))
    {
        return (IndirectShimDecision::None, true);
    }
    let env = ty::TypingEnv::fully_monomorphized();
    let target_ty = target.ty(tcx, env);
    if matches!(target_ty.kind(), ty::FnDef(..) | ty::FnPtr(..))
        && !target_ty.fn_sig_abi(tcx).is_rustic_abi()
    {
        return (IndirectShimDecision::None, true);
    }
    let output_ty = match target_ty.kind() {
        ty::FnDef(..) | ty::FnPtr(..) => {
            Some(tcx.instantiate_bound_regions_with_erased(target_ty.fn_sig(tcx)).output())
        }
        ty::Closure(_, args) => {
            Some(tcx.instantiate_bound_regions_with_erased(args.as_closure().sig()).output())
        }
        ty::Coroutine(_, args) => Some(args.as_coroutine().return_ty()),
        _ => None,
    };
    let output_is_guard_free = output_ty.is_none_or(|ty| ty.is_preempt_guard_free(tcx, env));
    (summary.indirect_shim_decision(output_is_guard_free), output_is_guard_free)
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
        let (decision, output_is_guard_free) =
            indirect_shim_decision_for_instance(tcx, target, summary);
        if let Some(filter) = tcx.sess.opts.unstable_opts.preempt_trace.as_deref() {
            let display = crate::ty::print::with_no_trimmed_paths!(target.to_string());
            let symbol = tcx.symbol_name(target).name;
            if matches_preempt_trace_filter(filter, &display)
                || matches_preempt_trace_filter(filter, symbol)
            {
                let flag_names = summary.flags.flag_names().join(", ");
                eprintln!(
                    "[preempt-trace][shim] {display} -> decision={decision:?} output_guard_free={output_is_guard_free} role={:?} effect={:?} flags=[{flag_names}] guard_args=0x{:x} tls_args=0x{:x} cause={}",
                    summary.role,
                    summary.body_effect,
                    summary.guard_args_mask,
                    summary.tls_args_mask,
                    summary.diagnostic_cause.label(),
                );
            }
        }
        match decision {
            IndirectShimDecision::None => None,
            IndirectShimDecision::DeferOnly => Some(ty::ReifyReason::PreemptIndirect {
                poison: false,
                track_caller: target.def.requires_caller_location(tcx),
            }),
            IndirectShimDecision::Poison => Some(ty::ReifyReason::PreemptIndirect {
                poison: true,
                track_caller: target.def.requires_caller_location(tcx),
            }),
        }
    };
    let env = ty::TypingEnv::fully_monomorphized();
    let reify_with_reason = |def_id, args, target, fallback, reason| {
        if !matches!(ty::Instance::try_resolve(tcx, env, def_id, args), Ok(Some(resolved)) if resolved == target)
        {
            return fallback;
        }
        ty::Instance {
            def: ty::InstanceKind::Shim(ty::ShimKind::Reify(def_id, Some(reason))),
            args,
        }
    };
    let reify_target = |def_id, args, target, fallback| {
        let Some(reason) = make_reason(target) else { return fallback };
        reify_with_reason(def_id, args, target, fallback, reason)
    };

    match instance.def {
        ty::InstanceKind::Item(def_id) => match tcx.def_kind(def_id) {
            DefKind::Fn | DefKind::AssocFn => {
                reify_target(def_id, instance.args, instance, instance)
            }
            DefKind::Closure if tcx.is_coroutine(def_id) => {
                let ty::Coroutine(coroutine_def_id, _) = instance.ty(tcx, env).kind() else {
                    return instance;
                };
                let trait_item = if tcx.coroutine_is_async(coroutine_def_id) {
                    LangItem::FuturePoll
                } else if tcx.coroutine_is_async_gen(coroutine_def_id) {
                    LangItem::AsyncIteratorPollNext
                } else if tcx.coroutine_is_gen(coroutine_def_id) {
                    LangItem::IteratorNext
                } else {
                    LangItem::CoroutineResume
                };
                let trait_method = tcx.require_lang_item(trait_item, DUMMY_SP);
                let coroutine_ty = instance.ty(tcx, env);
                let shim_args = tcx.mk_args(&[coroutine_ty.into()]);
                reify_target(trait_method, shim_args, instance, instance)
            }
            DefKind::SyntheticCoroutineBody => {
                let coroutine_ty = instance.ty(tcx, env);
                let ty::Coroutine(coroutine_def_id, _) = coroutine_ty.kind() else {
                    return instance;
                };
                let trait_item = if tcx.coroutine_is_async(coroutine_def_id) {
                    LangItem::FuturePoll
                } else if tcx.coroutine_is_async_gen(coroutine_def_id) {
                    LangItem::AsyncIteratorPollNext
                } else if tcx.coroutine_is_gen(coroutine_def_id) {
                    LangItem::IteratorNext
                } else {
                    LangItem::CoroutineResume
                };
                let trait_method = tcx.require_lang_item(trait_item, DUMMY_SP);
                let shim_args = tcx.mk_args(&[coroutine_ty.into()]);
                reify_target(trait_method, shim_args, instance, instance)
            }
            DefKind::Closure => {
                let ty::Closure(_, args) = instance.ty(tcx, env).kind() else {
                    // Coroutine closures use their own callable traits and are handled by their
                    // dedicated shims.
                    return instance;
                };
                let trait_item = match args.as_closure().kind() {
                    ty::ClosureKind::Fn => LangItem::Fn,
                    ty::ClosureKind::FnMut => LangItem::FnMut,
                    ty::ClosureKind::FnOnce => LangItem::FnOnce,
                };
                let trait_def = tcx.require_lang_item(trait_item, DUMMY_SP);
                let trait_method = tcx
                    .associated_items(trait_def)
                    .in_definition_order()
                    .find(|item| item.is_fn())
                    .unwrap()
                    .def_id;
                let closure_ty = Ty::new_closure(tcx, def_id, instance.args);
                let arg_tuple =
                    tcx.instantiate_bound_regions_with_erased(args.as_closure().sig()).inputs()[0];
                let shim_args = tcx.mk_args(&[closure_ty.into(), arg_tuple.into()]);
                reify_target(trait_method, shim_args, instance, instance)
            }
            _ => instance,
        },
        ty::InstanceKind::Intrinsic(..)
        | ty::InstanceKind::LlvmIntrinsic(..)
        | ty::InstanceKind::Virtual(..) => instance,
        ty::InstanceKind::Shim(shim) => match shim {
            ty::ShimKind::Reify(_, Some(ty::ReifyReason::PreemptIndirect { .. })) => instance,
            ty::ShimKind::Reify(def_id, _) | ty::ShimKind::VTable(def_id) => {
                let Ok(Some(target)) = ty::Instance::try_resolve(tcx, env, def_id, instance.args)
                else {
                    return instance;
                };
                reify_target(def_id, instance.args, target, instance)
            }
            ty::ShimKind::ClosureOnce { call_once, closure, track_caller, .. } => {
                let Some(ty::Closure(_, args)) = instance.args.types().next().map(Ty::kind) else {
                    return instance;
                };
                let closure_instance = ty::Instance::new_raw(closure, args);
                let Some(reason) = make_reason(closure_instance) else { return instance };
                let reason = ty::ReifyReason::PreemptIndirect {
                    poison: matches!(reason, ty::ReifyReason::PreemptIndirect { poison: true, .. }),
                    track_caller,
                };
                reify_with_reason(call_once, instance.args, instance, instance, reason)
            }
            ty::ShimKind::DropGlue(..) => {
                reify_target(instance.def_id(), instance.args, instance, instance)
            }
            ty::ShimKind::Clone(def_id, clone_ty) => {
                let shim_args = tcx.mk_args(&[clone_ty.into()]);
                reify_target(def_id, shim_args, instance, instance)
            }
            ty::ShimKind::FnPtr(def_id, fn_ty) => {
                let fn_sig = tcx.instantiate_bound_regions_with_erased(fn_ty.fn_sig(tcx));
                let arg_tuple = Ty::new_tup(tcx, fn_sig.inputs());
                let shim_args = tcx.mk_args(&[fn_ty.into(), arg_tuple.into()]);
                reify_target(def_id, shim_args, instance, instance)
            }
            ty::ShimKind::AsyncDropGlueCtor(def_id, _) => {
                reify_target(def_id, instance.args, instance, instance)
            }
            // These identify coroutine bodies, not function definitions accepted by Reify.
            ty::ShimKind::FutureDropPoll(..) | ty::ShimKind::AsyncDropGlue(..) => instance,
            // This shim only moves captures into the returned coroutine; its execution is deferred
            // until that coroutine is polled.
            ty::ShimKind::ConstructCoroutineInClosure { .. } => instance,
            // ThreadLocal's DefId is a static, so it has no function signature for Reify.
            ty::ShimKind::ThreadLocal(_) => instance,
            // These shims only materialize or convert function pointers and addresses.
            ty::ShimKind::FnAddrAsPtr(..)
            | ty::ShimKind::FnPtrFromPtr(..)
            | ty::ShimKind::FnStaticInstance(..)
            | ty::ShimKind::FnStaticAsPtr(..) => instance,
        },
    }
}
