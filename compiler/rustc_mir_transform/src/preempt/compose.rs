use rustc_middle::middle::preempt::{
    BodyEffect, DeferralCauseKind, DiagnosticCause, FnRole, PreemptSummary, SummaryFlags,
};
use rustc_middle::ty::{self, Instance, TyCtxt, TypingEnv};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CallbackBoundaryKind {
    Trampoline,
    TlsRoot,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CallbackFlow {
    pub(crate) guard_arg_mask: u64,
    pub(crate) tls_arg_mask: u64,
    pub(crate) unknown_raw_arg_mask: u64,
    pub(crate) reaches_return: bool,
    pub(crate) guard_arg_reaches_return: bool,
    pub(crate) tls_arg_reaches_return: bool,
    pub(crate) unknown_raw_arg_reaches_return: bool,
}

impl CallbackFlow {
    #[inline]
    pub(crate) const fn uniform(arg_mask: u64, reaches_return: bool) -> Self {
        Self {
            guard_arg_mask: arg_mask,
            tls_arg_mask: arg_mask,
            unknown_raw_arg_mask: arg_mask,
            reaches_return,
            guard_arg_reaches_return: false,
            tls_arg_reaches_return: false,
            unknown_raw_arg_reaches_return: false,
        }
    }

    pub(crate) fn mapped(
        callee_summary: PreemptSummary,
        arg_param_masks: &[u64],
        arg_reaches_return_mask: u64,
        fallback_arg_mask: u64,
        reaches_return: bool,
    ) -> Self {
        Self {
            guard_arg_mask: map_arg_mask(
                callee_summary.guard_args_mask,
                arg_param_masks,
                fallback_arg_mask,
            ),
            tls_arg_mask: map_arg_mask(
                callee_summary.tls_args_mask,
                arg_param_masks,
                fallback_arg_mask,
            ),
            unknown_raw_arg_mask: map_arg_mask(
                callee_summary.unknown_raw_args_mask,
                arg_param_masks,
                fallback_arg_mask,
            ),
            reaches_return,
            guard_arg_reaches_return: (callee_summary.guard_args_mask & arg_reaches_return_mask)
                != 0,
            tls_arg_reaches_return: (callee_summary.tls_args_mask & arg_reaches_return_mask) != 0,
            unknown_raw_arg_reaches_return: (callee_summary.unknown_raw_args_mask
                & arg_reaches_return_mask)
                != 0,
        }
    }
}

pub(crate) fn map_arg_mask(callee_mask: u64, arg_param_masks: &[u64], fallback: u64) -> u64 {
    if callee_mask == 0 {
        return 0;
    }
    let mut mapped = 0u64;
    let mut remaining = callee_mask;
    while remaining != 0 {
        let bit = remaining.trailing_zeros() as usize;
        remaining &= remaining - 1;
        if let Some(&param_mask) = arg_param_masks.get(bit) {
            mapped |= param_mask;
        } else {
            mapped |= fallback;
        }
    }
    mapped
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub(crate) struct DirectCallEffect {
    pub(crate) defer_terminator: bool,
    pub(crate) defer_cause: Option<DiagnosticCause>,
    pub(crate) emit_local_poison: bool,
    pub(crate) record_callee_poison: bool,
    pub(crate) dest_gets_tls_origin: bool,
    pub(crate) dest_gets_unknown_raw_origin: bool,
    pub(crate) dest_gets_guard_owned: bool,
    pub(crate) dest_gets_thread_id: bool,
    pub(crate) dest_gets_tls_value: bool,
    pub(crate) taint_guard_arg_mask: u64,
    pub(crate) taint_tls_arg_mask: u64,
    pub(crate) taint_unknown_raw_arg_mask: u64,
}

pub(crate) fn compose_direct_call(summary: PreemptSummary) -> DirectCallEffect {
    let mut effect = DirectCallEffect::default();
    if summary.is_runtime_internal() {
        return effect;
    }

    if summary.body_effect == BodyEffect::RequiresCallerDeferral {
        effect.defer_terminator = true;
        effect.defer_cause = Some(if summary.diagnostic_cause.is_unknown() {
            DiagnosticCause::new(DeferralCauseKind::UnsafeNonPriv)
        } else {
            summary.diagnostic_cause
        });
    }
    if summary.flags.contains(SummaryFlags::RETURNS_UNKNOWN_RAW) {
        effect.dest_gets_unknown_raw_origin = true;
    }
    effect.taint_unknown_raw_arg_mask = summary.unknown_raw_args_mask;

    if summary.flags.contains(SummaryFlags::RETURNS_TLS_VALUE) {
        effect.dest_gets_tls_value = true;
    }
    if summary.flags.contains(SummaryFlags::RETURNS_GUARD) {
        effect.defer_terminator = true;
        effect.defer_cause = Some(DiagnosticCause::new(DeferralCauseKind::SpinOrBlockingSync));
        effect.dest_gets_guard_owned = true;
    }
    if summary.flags.contains(SummaryFlags::RETURNS_TLS_ORIGIN) {
        effect.defer_terminator = true;
        effect.defer_cause = Some(DiagnosticCause::new(DeferralCauseKind::TlsRoot));
        effect.dest_gets_tls_origin = true;
    }
    if summary.flags.contains(SummaryFlags::RETURNS_THREAD_ID) {
        effect.defer_terminator = true;
        effect.defer_cause = Some(DiagnosticCause::new(DeferralCauseKind::ThreadIdentity));
        effect.dest_gets_thread_id = true;
        effect.dest_gets_guard_owned = true;
    }
    if summary.guard_args_mask != 0 {
        effect.defer_terminator = true;
        effect.defer_cause = Some(DiagnosticCause::new(DeferralCauseKind::SpinOrBlockingSync));
        effect.taint_guard_arg_mask = summary.guard_args_mask;
    }
    if summary.tls_args_mask != 0 {
        effect.defer_terminator = true;
        effect.defer_cause = Some(DiagnosticCause::new(DeferralCauseKind::EscapingTlsHandle));
        effect.taint_tls_arg_mask = summary.tls_args_mask;
    }
    if summary.flags.contains(SummaryFlags::SELF_EMITS_POISON) {
        effect.record_callee_poison = true;
    }
    if summary.flags.contains(SummaryFlags::CALLER_MUST_POISON) {
        effect.record_callee_poison = true;
        effect.emit_local_poison = true;
        effect.defer_terminator = true;
        effect.defer_cause = Some(DiagnosticCause::new(DeferralCauseKind::IndefiniteEscalation));
    }

    effect
}

pub(crate) fn compose_callback_into_boundary(
    base: PreemptSummary,
    current: PreemptSummary,
    kind: CallbackBoundaryKind,
    callee_summary: PreemptSummary,
    flow: CallbackFlow,
) -> PreemptSummary {
    let mut next = current;

    if base.role == FnRole::SectionLeaf && kind == CallbackBoundaryKind::TlsRoot {
        next.role = FnRole::Normal;
    } else {
        next.role = base.role;
    }
    next.body_effect = base.body_effect;

    for flag in [
        SummaryFlags::HAS_LOOP_OR_OPAQUE_CALL,
        SummaryFlags::STORES_ARG_TO_UPVAR,
    ] {
        if callee_summary.flags.contains(flag) {
            next.flags.insert(flag);
        }
    }
    if flow.reaches_return
        && callee_summary.flags.contains(SummaryFlags::RETURNS_UNKNOWN_RAW)
    {
        next.flags.insert(SummaryFlags::RETURNS_UNKNOWN_RAW);
    }
    if flow.reaches_return
        && callee_summary.flags.contains(SummaryFlags::RETURNS_TLS_VALUE)
        && !next.has_any_return_obligation()
    {
        next.flags.insert(SummaryFlags::RETURNS_TLS_VALUE);
    }

    match kind {
        CallbackBoundaryKind::Trampoline => {
            for flag in [
                SummaryFlags::SELF_EMITS_POISON,
                SummaryFlags::CALLER_MUST_POISON,
            ] {
                if callee_summary.flags.contains(flag) {
                    next.flags.insert(flag);
                }
            }
            if flow.reaches_return {
                for flag in [
                    SummaryFlags::RETURNS_GUARD,
                    SummaryFlags::RETURNS_TLS_ORIGIN,
                    SummaryFlags::RETURNS_THREAD_ID,
                ] {
                    if callee_summary.flags.contains(flag) {
                        next.flags.insert(flag);
                    }
                }
            }
            if flow.guard_arg_reaches_return {
                next.flags.insert(SummaryFlags::RETURNS_GUARD);
            }
            if flow.tls_arg_reaches_return {
                next.flags.insert(SummaryFlags::RETURNS_TLS_ORIGIN);
            }
            if flow.unknown_raw_arg_reaches_return {
                next.flags.insert(SummaryFlags::RETURNS_UNKNOWN_RAW);
            }
            if callee_summary.guard_args_mask != 0 {
                next.guard_args_mask |= flow.guard_arg_mask;
            }
            if callee_summary.tls_args_mask != 0 {
                next.tls_args_mask |= flow.tls_arg_mask;
            }
            if callee_summary.unknown_raw_args_mask != 0 {
                next.unknown_raw_args_mask |= flow.unknown_raw_arg_mask;
            }
        }
        CallbackBoundaryKind::TlsRoot => {
            if callee_summary.flags.contains(SummaryFlags::SELF_EMITS_POISON) {
                next.flags.insert(SummaryFlags::SELF_EMITS_POISON);
            }
            if callee_summary.flags.contains(SummaryFlags::CALLER_MUST_POISON)
                || callee_summary.flags.contains(SummaryFlags::ESCAPES_ARG_TO_GLOBAL)
            {
                next.flags.insert(SummaryFlags::CALLER_MUST_POISON);
            }
            if callee_summary.flags.contains(SummaryFlags::EXPOSES_ARG_ADDR) {
                next.flags.insert(SummaryFlags::RETURNS_THREAD_ID);
            }
            if callee_summary.flags.contains(SummaryFlags::RETURNS_ARG_ADDR) {
                next.flags.insert(SummaryFlags::RETURNS_TLS_ORIGIN);
            }
            for flag in [
                SummaryFlags::RETURNS_GUARD,
                SummaryFlags::RETURNS_TLS_ORIGIN,
                SummaryFlags::RETURNS_THREAD_ID,
            ] {
                if callee_summary.flags.contains(flag) {
                    next.flags.insert(flag);
                }
            }

            let callback_mask = if flow.guard_arg_mask != 0 { flow.guard_arg_mask } else { 2 };
            if callee_summary.flags.contains(SummaryFlags::STORES_ARG_TO_UPVAR)
                || callee_summary.tls_args_mask != 0
            {
                next.tls_args_mask |= callback_mask;
            }
            if callee_summary.guard_args_mask != 0
                || callee_summary.body_effect == BodyEffect::RequiresCallerDeferral
            {
                next.guard_args_mask |= callback_mask;
            }
            if callee_summary.unknown_raw_args_mask != 0 {
                next.unknown_raw_args_mask |= callback_mask;
            }
        }
    }

    next
}

pub(crate) fn boundary_callback_arg_mask<'tcx>(
    tcx: TyCtxt<'tcx>,
    boundary: Instance<'tcx>,
    callee: Instance<'tcx>,
) -> u64 {
    let env = TypingEnv::fully_monomorphized();
    let boundary_ty = boundary.ty(tcx, env);
    if !matches!(boundary_ty.kind(), ty::FnDef(..) | ty::FnPtr(..)) {
        return u64::MAX;
    }
    let sig = tcx.instantiate_bound_regions_with_erased(boundary_ty.fn_sig(tcx));
    let inputs = sig.inputs();
    let mut mask = 0u64;

    for (idx, input) in inputs.iter().enumerate() {
        if idx >= u64::BITS as usize {
            break;
        }
        for inner in input.walk() {
            let ty::GenericArgKind::Type(inner_ty) = inner.kind() else {
                continue;
            };
            let matches_callee = match inner_ty.kind() {
                ty::Closure(def_id, args) => Instance::new_raw(def_id, args) == callee,
                ty::FnDef(def_id, args) => args
                    .no_bound_vars()
                    .and_then(|args| Instance::try_resolve(tcx, env, def_id, args).ok().flatten())
                    == Some(callee),
                _ => false,
            };
            if matches_callee {
                mask |= 1u64 << idx;
                break;
            }
        }
    }

    if mask == 0 {
        if inputs.len() >= u64::BITS as usize {
            u64::MAX
        } else {
            (1u64 << inputs.len()) - 1
        }
    } else {
        mask
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustc_middle::middle::preempt::{DiagnosticCause, IndirectShimDecision};

    const CAUSES: [DeferralCauseKind; 14] = [
        DeferralCauseKind::Unknown,
        DeferralCauseKind::TlsRoot,
        DeferralCauseKind::ThreadIdentity,
        DeferralCauseKind::UnsafeNonPriv,
        DeferralCauseKind::UnresolvedRawPtr,
        DeferralCauseKind::EscapingTlsHandle,
        DeferralCauseKind::OpaqueIndirectCall,
        DeferralCauseKind::ForeignFunctionCall,
        DeferralCauseKind::InlineAssembly,
        DeferralCauseKind::MissingCrateMetadata,
        DeferralCauseKind::SpinOrBlockingSync,
        DeferralCauseKind::IndefiniteEscalation,
        DeferralCauseKind::UnwindCleanup,
        DeferralCauseKind::EncapsulatedTlsMethod,
    ];

    fn product_samples() -> Vec<PreemptSummary> {
        let roles = [
            FnRole::Normal,
            FnRole::SectionLeaf,
            FnRole::BoundaryTrampoline,
            FnRole::RuntimeInternal,
        ];
        let effects = [
            BodyEffect::Preemptible,
            BodyEffect::SelfContainedDeferred,
            BodyEffect::RequiresCallerDeferral,
        ];
        let masks = [0, 1, 2, 0b1010, u64::MAX];
        let mut summaries = Vec::new();
        for i in 0..56u32 {
            let bits = (i.wrapping_mul(0x2a5b) ^ (i << (i % 7))) & 0x3fff;
            summaries.push(PreemptSummary {
                role: roles[i as usize % roles.len()],
                body_effect: effects[(i as usize / 2) % effects.len()],
                flags: SummaryFlags::from_bits_truncate(bits),
                guard_args_mask: masks[i as usize % masks.len()],
                tls_args_mask: masks[(i as usize * 3 + 1) % masks.len()],
                unknown_raw_args_mask: masks[(i as usize * 2 + 2) % masks.len()],
                arg_to_ret_mask: masks[(i as usize * 4 + 3) % masks.len()],
                arg_to_arg_matrix: (i as u64).wrapping_mul(0x0101_0101_0101_0101),
                diagnostic_cause: DiagnosticCause::new(CAUSES[i as usize % CAUSES.len()]),
            });
        }
        summaries
    }

    fn without_self_poison(effect: DirectCallEffect) -> DirectCallEffect {
        DirectCallEffect { record_callee_poison: false, ..effect }
    }

    #[test]
    fn summary_join_is_associative_commutative_and_idempotent() {
        let summaries = product_samples();
        for &a in &summaries {
            assert_eq!(a.join(a), a);
            assert_eq!(a.join(a).arg_to_arg_matrix, a.arg_to_arg_matrix);
            for &b in &summaries {
                let joined = a.join(b);
                assert_eq!(joined, b.join(a));
                assert_eq!(joined.arg_to_arg_matrix, a.arg_to_arg_matrix | b.arg_to_arg_matrix);
                assert_eq!(a.arg_to_arg_matrix & !joined.arg_to_arg_matrix, 0);
                assert_eq!(b.arg_to_arg_matrix & !joined.arg_to_arg_matrix, 0);
                for &c in &summaries {
                    assert_eq!(a.join(b).join(c), a.join(b.join(c)));
                }
            }
        }
    }

    #[test]
    fn arg_to_arg_matrix_helpers_and_join() {
        let dst = 3;
        let src = 5;
        let bit = PreemptSummary::arg_to_arg_bit(dst, src);
        let summary = PreemptSummary { arg_to_arg_matrix: bit, ..PreemptSummary::default() };

        assert_eq!(bit, 1u64 << (dst * 8 + src));
        assert_eq!(PreemptSummary::arg_to_arg_bit(8, 0), 0);
        assert_eq!(PreemptSummary::arg_to_arg_bit(0, 8), 0);
        assert_eq!(summary.arg_to_arg_sources(dst), 1 << src);
        assert_eq!(summary.arg_to_arg_sources(8), 0);
        assert!(summary.arg_flows_to_arg(src, dst));
        assert!(!summary.arg_flows_to_arg(dst, src));
        assert!(!summary.arg_flows_to_arg(8, dst));
        assert!(!summary.arg_flows_to_arg(src, 8));

        let other_bit = PreemptSummary::arg_to_arg_bit(1, 2);
        let other = PreemptSummary { arg_to_arg_matrix: other_bit, ..PreemptSummary::default() };
        assert_eq!(summary.join(other).arg_to_arg_matrix, bit | other_bit);
    }

    #[test]
    fn diagnostic_cause_does_not_change_runtime_decisions() {
        let summary = PreemptSummary {
            body_effect: BodyEffect::RequiresCallerDeferral,
            flags: SummaryFlags::RETURNS_GUARD
                .union(SummaryFlags::RETURNS_TLS_ORIGIN)
                .union(SummaryFlags::RETURNS_THREAD_ID)
                .union(SummaryFlags::RETURNS_TLS_VALUE)
                .union(SummaryFlags::SELF_EMITS_POISON),
            guard_args_mask: 0b0101,
            tls_args_mask: 0b1010,
            unknown_raw_args_mask: 0b1000,
            arg_to_arg_matrix: 0x0000_0000_0000_8040,
            ..PreemptSummary::default()
        };
        let baseline = compose_direct_call(summary);
        let baseline_indirect = [
            summary.indirect_shim_decision(false),
            summary.indirect_shim_decision(true),
        ];
        for cause in CAUSES {
            let with_cause = PreemptSummary {
                diagnostic_cause: DiagnosticCause::new(cause),
                arg_to_arg_matrix: summary.arg_to_arg_matrix,
                ..summary
            };
            assert_eq!(
                DirectCallEffect { defer_cause: None, ..compose_direct_call(with_cause) },
                DirectCallEffect { defer_cause: None, ..baseline }
            );
            assert_eq!(
                [
                    with_cause.indirect_shim_decision(false),
                    with_cause.indirect_shim_decision(true),
                ],
                baseline_indirect
            );
        }
    }

    #[test]
    fn poison_flags_preserve_orthogonal_direct_and_boundary_effects() {
        let independent_flags = [
            SummaryFlags::RETURNS_GUARD,
            SummaryFlags::RETURNS_TLS_ORIGIN,
        ];
        for flag in independent_flags {
            let plain = PreemptSummary {
                flags: flag,
                arg_to_arg_matrix: 0x0000_0000_0000_0040,
                ..PreemptSummary::default()
            };
            let self_poison = PreemptSummary {
                flags: flag.union(SummaryFlags::SELF_EMITS_POISON),
                arg_to_arg_matrix: plain.arg_to_arg_matrix,
                ..plain
            };
            assert_eq!(
                without_self_poison(compose_direct_call(self_poison)),
                compose_direct_call(plain)
            );
            assert_eq!(
                plain.indirect_shim_decision(true),
                self_poison.indirect_shim_decision(true)
            );
            let base = PreemptSummary::boundary();
            let plain_boundary = compose_callback_into_boundary(
                base,
                base,
                CallbackBoundaryKind::Trampoline,
                plain,
                CallbackFlow::uniform(1, true),
            );
            let poison_boundary = compose_callback_into_boundary(
                base,
                base,
                CallbackBoundaryKind::Trampoline,
                self_poison,
                CallbackFlow::uniform(1, true),
            );
            assert_eq!(
                poison_boundary,
                PreemptSummary {
                    flags: plain_boundary.flags.union(SummaryFlags::SELF_EMITS_POISON),
                    arg_to_arg_matrix: plain_boundary.arg_to_arg_matrix,
                    ..plain_boundary
                }
            );
            assert_eq!(compose_direct_call(self_poison).record_callee_poison, true);
        }

        let guard_args = PreemptSummary {
            guard_args_mask: 0b101,
            arg_to_arg_matrix: 0x0000_0000_0000_0201,
            ..PreemptSummary::default()
        };
        let poison_guard_args = PreemptSummary {
            flags: SummaryFlags::SELF_EMITS_POISON,
            arg_to_arg_matrix: guard_args.arg_to_arg_matrix,
            ..guard_args
        };
        assert_eq!(
            without_self_poison(compose_direct_call(poison_guard_args)),
            compose_direct_call(guard_args)
        );
        assert_eq!(
            guard_args.indirect_shim_decision(true),
            poison_guard_args.indirect_shim_decision(true)
        );
        let base = PreemptSummary::boundary();
        let plain_boundary = compose_callback_into_boundary(
            base,
            base,
            CallbackBoundaryKind::Trampoline,
            guard_args,
            CallbackFlow::uniform(0b0100, true),
        );
        let poison_boundary = compose_callback_into_boundary(
            base,
            base,
            CallbackBoundaryKind::Trampoline,
            poison_guard_args,
            CallbackFlow::uniform(0b0100, true),
        );
        assert_eq!(
            poison_boundary,
            PreemptSummary {
                flags: plain_boundary.flags.union(SummaryFlags::SELF_EMITS_POISON),
                arg_to_arg_matrix: plain_boundary.arg_to_arg_matrix,
                ..plain_boundary
            }
        );

        let mixed = PreemptSummary {
            flags: SummaryFlags::RETURNS_GUARD,
            tls_args_mask: 0b1100,
            arg_to_arg_matrix: 0x0000_0000_0000_0102,
            ..PreemptSummary::default()
        };
        let effect = compose_direct_call(mixed);
        assert!(effect.defer_terminator);
        assert!(effect.dest_gets_guard_owned);
        assert_eq!(effect.taint_tls_arg_mask, 0b1100);
        assert_eq!(
            effect.defer_cause,
            Some(DiagnosticCause::new(DeferralCauseKind::EscapingTlsHandle))
        );
        assert_eq!(mixed.indirect_shim_decision(true), IndirectShimDecision::Poison);

        let base = PreemptSummary::boundary();
        let callback = compose_callback_into_boundary(
            base,
            base,
            CallbackBoundaryKind::Trampoline,
            mixed,
            CallbackFlow::uniform(0b0010, true),
        );
        assert!(callback.flags.contains(SummaryFlags::RETURNS_GUARD));
        assert_eq!(callback.tls_args_mask, 0b0010);
    }

    #[test]
    fn direct_and_indirect_decisions_correspond_for_product_combinations() {
        let flags = [
            SummaryFlags::EMPTY,
            SummaryFlags::RETURNS_UNKNOWN_RAW,
            SummaryFlags::SELF_EMITS_POISON,
            SummaryFlags::CALLER_MUST_POISON,
            SummaryFlags::RETURNS_GUARD,
            SummaryFlags::RETURNS_TLS_ORIGIN,
            SummaryFlags::RETURNS_THREAD_ID,
            SummaryFlags::RETURNS_UNKNOWN_RAW
                .union(SummaryFlags::SELF_EMITS_POISON)
                .union(SummaryFlags::CALLER_MUST_POISON)
                .union(SummaryFlags::RETURNS_GUARD)
                .union(SummaryFlags::RETURNS_TLS_ORIGIN)
                .union(SummaryFlags::RETURNS_THREAD_ID),
        ];
        let masks = [0, 1, 0b1010];
        let effects = [
            BodyEffect::Preemptible,
            BodyEffect::SelfContainedDeferred,
            BodyEffect::RequiresCallerDeferral,
        ];
        for body_effect in effects {
            for flags in flags {
                for guard_args_mask in masks {
                    for tls_args_mask in masks {
                        for output_is_guard_free in [false, true] {
                            let summary = PreemptSummary {
                                body_effect,
                                flags,
                                guard_args_mask,
                                tls_args_mask,
                                arg_to_arg_matrix: 0x0000_0000_0000_0001,
                                ..PreemptSummary::default()
                            };
                            let direct = compose_direct_call(summary);
                            let indirect = summary.indirect_shim_decision(output_is_guard_free);
                            let poison_required = flags.contains(SummaryFlags::CALLER_MUST_POISON)
                                || flags.contains(SummaryFlags::RETURNS_TLS_ORIGIN)
                                || guard_args_mask != 0
                                || tls_args_mask != 0
                                || (output_is_guard_free
                                    && (flags.contains(SummaryFlags::RETURNS_GUARD)
                                        || flags.contains(SummaryFlags::RETURNS_THREAD_ID)));
                            let expected = if poison_required {
                                IndirectShimDecision::Poison
                            } else if body_effect == BodyEffect::RequiresCallerDeferral {
                                IndirectShimDecision::DeferOnly
                            } else {
                                IndirectShimDecision::None
                            };
                            assert_eq!(indirect, expected);

                            if direct.taint_guard_arg_mask != 0
                                || direct.taint_tls_arg_mask != 0
                                || direct.emit_local_poison
                            {
                                assert_eq!(indirect, IndirectShimDecision::Poison);
                            }
                            if direct.dest_gets_unknown_raw_origin {
                                assert!(flags.contains(SummaryFlags::RETURNS_UNKNOWN_RAW));
                            }
                            if direct.defer_cause
                                == Some(DiagnosticCause::new(DeferralCauseKind::IndefiniteEscalation))
                            {
                                assert_eq!(indirect, IndirectShimDecision::Poison);
                            }
                            if direct.defer_terminator
                                && output_is_guard_free
                                && !flags.contains(SummaryFlags::RETURNS_UNKNOWN_RAW)
                            {
                                assert_ne!(indirect, IndirectShimDecision::None);
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn trampoline_scoped_callback_suppresses_non_returning_flags_but_keeps_side_effects() {
        let base = PreemptSummary::boundary();
        let enter_summary = PreemptSummary {
            flags: SummaryFlags::RETURNS_TLS_ORIGIN
                .union(SummaryFlags::RETURNS_GUARD)
                .union(SummaryFlags::RETURNS_UNKNOWN_RAW)
                .union(SummaryFlags::RETURNS_TLS_VALUE)
                .union(SummaryFlags::SELF_EMITS_POISON),
            tls_args_mask: 0b0001,
            arg_to_arg_matrix: 0x0000_0000_0000_0002,
            ..PreemptSummary::default()
        };
        let composed = compose_callback_into_boundary(
            base,
            base,
            CallbackBoundaryKind::Trampoline,
            enter_summary,
            CallbackFlow::mapped(enter_summary, &[0b0001], 0, 0, false),
        );
        assert!(!composed.flags.contains(SummaryFlags::RETURNS_TLS_ORIGIN));
        assert!(!composed.flags.contains(SummaryFlags::RETURNS_GUARD));
        assert!(!composed.flags.contains(SummaryFlags::RETURNS_UNKNOWN_RAW));
        assert!(!composed.flags.contains(SummaryFlags::RETURNS_TLS_VALUE));
        assert!(composed.flags.contains(SummaryFlags::SELF_EMITS_POISON));
        assert_eq!(composed.tls_args_mask, 0b0001);
    }

    #[test]
    fn trampoline_mapped_arg_masks_project_exact_parameter_bits() {
        let base = PreemptSummary::boundary();
        let current_matrix = PreemptSummary::arg_to_arg_bit(2, 1);
        let current = PreemptSummary { arg_to_arg_matrix: current_matrix, ..base };
        let poll_summary = PreemptSummary {
            guard_args_mask: 0b0001,
            tls_args_mask: 0b0010,
            arg_to_arg_matrix: 0x0000_0000_0000_0004,
            ..PreemptSummary::default()
        };
        let flow = CallbackFlow::mapped(poll_summary, &[0b0001, 0], 0b0010, 0, true);
        let composed = compose_callback_into_boundary(
            base,
            current,
            CallbackBoundaryKind::Trampoline,
            poll_summary,
            flow,
        );
        assert_eq!(composed.guard_args_mask, 0b0001);
        assert_eq!(composed.tls_args_mask, 0);
        assert_eq!(composed.arg_to_arg_matrix, current_matrix);
        assert!(composed.flags.contains(SummaryFlags::RETURNS_TLS_ORIGIN));
    }
}
