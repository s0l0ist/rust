use rustc_middle::middle::preempt::{
    BodyEffect, DeferralCauseKind, PreemptSummary, ReturnObligation,
};
use rustc_middle::ty::{self, Instance, TyCtxt, TypingEnv};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CallbackBoundaryKind {
    Trampoline,
    TlsRoot,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub(crate) struct DirectCallEffect {
    pub(crate) defer_terminator: bool,
    pub(crate) defer_cause: Option<DeferralCauseKind>,
    pub(crate) emit_local_poison: bool,
    pub(crate) record_callee_poison: bool,
    pub(crate) dest_gets_tls_origin: bool,
    pub(crate) dest_gets_unknown_raw_origin: bool,
    pub(crate) dest_gets_guard_owned: bool,
    pub(crate) dest_gets_thread_id: bool,
    pub(crate) taint_arg_mask: u64,
    pub(crate) taint_unknown_raw_arg_mask: u64,
}

pub(crate) fn merge_return_obligation(
    current: ReturnObligation,
    next: ReturnObligation,
) -> ReturnObligation {
    use ReturnObligation::{None, Poison, TiedToArgs, TiedToReturn};

    match (current, next) {
        (Poison, _) | (_, Poison) => Poison,
        (TiedToReturn, _) | (_, TiedToReturn) => TiedToReturn,
        (TiedToArgs(a), TiedToArgs(b)) => TiedToArgs(a | b),
        (None, obligation) | (obligation, None) => obligation,
    }
}

pub(crate) fn compose_direct_call(
    summary: PreemptSummary,
    callee_self_emits_poison: bool,
) -> DirectCallEffect {
    let mut effect = DirectCallEffect::default();

    if !summary.is_runtime_internal && summary.body_effect == BodyEffect::RequiresCallerDeferral {
        effect.defer_terminator = true;
        effect.defer_cause = Some(summary.primary_cause);
    }
    effect.dest_gets_unknown_raw_origin = summary.returns_unknown_raw;
    effect.taint_unknown_raw_arg_mask = summary.unknown_raw_args_mask;

    match summary.return_obligation {
        ReturnObligation::TiedToReturn => {
            effect.defer_terminator = true;
            effect.defer_cause = Some(summary.primary_cause);
            if summary.primary_cause == DeferralCauseKind::ThreadIdentity {
                effect.dest_gets_thread_id = true;
            }
            if matches!(
                summary.primary_cause,
                DeferralCauseKind::TlsRoot | DeferralCauseKind::EscapingTlsHandle
            ) {
                effect.dest_gets_tls_origin = true;
            } else {
                effect.dest_gets_guard_owned = true;
            }
        }
        ReturnObligation::TiedToArgs(mask) => {
            effect.defer_terminator = true;
            effect.defer_cause = Some(summary.primary_cause);
            effect.taint_arg_mask = mask;
        }
        ReturnObligation::Poison => {
            effect.record_callee_poison = true;
            if !callee_self_emits_poison {
                effect.emit_local_poison = true;
                effect.defer_terminator = true;
                effect.defer_cause = Some(DeferralCauseKind::IndefiniteEscalation);
            }
        }
        ReturnObligation::None => {}
    }

    effect
}

pub(crate) fn compose_callback_into_boundary(
    base: PreemptSummary,
    current: PreemptSummary,
    kind: CallbackBoundaryKind,
    callee_summary: PreemptSummary,
    callback_arg_mask: u64,
) -> PreemptSummary {
    let mut next = current;

    match kind {
        CallbackBoundaryKind::Trampoline => {
            next.stores_arg_to_upvar |= callee_summary.stores_arg_to_upvar;
            if callee_summary.unknown_raw_args_mask != 0 {
                next.unknown_raw_args_mask |= callback_arg_mask;
            }
            match callee_summary.return_obligation {
                ReturnObligation::Poison => {
                    next.return_obligation = ReturnObligation::Poison;
                    next.primary_cause = DeferralCauseKind::IndefiniteEscalation;
                }
                ReturnObligation::TiedToReturn => {
                    let update_cause = next.return_obligation == ReturnObligation::None
                        || next.primary_cause == DeferralCauseKind::Unknown;
                    next.return_obligation = merge_return_obligation(
                        next.return_obligation,
                        ReturnObligation::TiedToReturn,
                    );
                    if update_cause {
                        next.primary_cause = callee_summary.primary_cause;
                    }
                }
                ReturnObligation::TiedToArgs(_) => {
                    let update_cause = next.return_obligation == ReturnObligation::None
                        || next.primary_cause == DeferralCauseKind::Unknown;
                    next.return_obligation = merge_return_obligation(
                        next.return_obligation,
                        ReturnObligation::TiedToArgs(callback_arg_mask),
                    );
                    if update_cause {
                        next.primary_cause = callee_summary.primary_cause;
                    }
                }
                ReturnObligation::None => {}
            }
        }
        CallbackBoundaryKind::TlsRoot => {
            if callee_summary.return_obligation == ReturnObligation::Poison
                || callee_summary.escapes_arg_to_global
            {
                next.return_obligation = ReturnObligation::Poison;
                next.primary_cause = DeferralCauseKind::IndefiniteEscalation;
            } else if callee_summary.exposes_arg_addr
                && next.return_obligation == ReturnObligation::None
            {
                next.return_obligation = ReturnObligation::TiedToReturn;
                next.primary_cause = DeferralCauseKind::ThreadIdentity;
            } else if callee_summary.returns_arg_addr
                && next.return_obligation == ReturnObligation::None
            {
                next.return_obligation = ReturnObligation::TiedToReturn;
                next.primary_cause = DeferralCauseKind::TlsRoot;
            } else if callee_summary.return_obligation == ReturnObligation::TiedToReturn
                && next.return_obligation == ReturnObligation::None
            {
                next.return_obligation = ReturnObligation::TiedToReturn;
                next.primary_cause = callee_summary.primary_cause;
            } else if (callee_summary.body_effect == BodyEffect::RequiresCallerDeferral
                || callee_summary.return_obligation != ReturnObligation::None)
                && next.return_obligation != ReturnObligation::Poison
            {
                let callback_mask = if callback_arg_mask != 0 {
                    callback_arg_mask
                } else {
                    2
                };
                next.return_obligation = merge_return_obligation(
                    next.return_obligation,
                    ReturnObligation::TiedToArgs(callback_mask),
                );
            }
            if callee_summary.stores_arg_to_upvar
                && next.return_obligation != ReturnObligation::Poison
            {
                let callback_mask = if callback_arg_mask != 0 { callback_arg_mask } else { 2 };
                next.return_obligation = merge_return_obligation(
                    next.return_obligation,
                    ReturnObligation::TiedToArgs(callback_mask),
                );
                if next.return_obligation == ReturnObligation::TiedToArgs(callback_mask)
                    || next.primary_cause == DeferralCauseKind::Unknown
                {
                    next.primary_cause = DeferralCauseKind::EscapingTlsHandle;
                }
            }
            if callee_summary.unknown_raw_args_mask != 0 {
                next.unknown_raw_args_mask |= if callback_arg_mask != 0 {
                    callback_arg_mask
                } else {
                    2
                };
            }
        }
    }

    next.returns_unknown_raw |= callee_summary.returns_unknown_raw;
    if next.return_obligation == ReturnObligation::None {
        next.returns_tls_value |= callee_summary.returns_tls_value;
    } else {
        next.returns_tls_value = false;
    }
    next.body_effect = base.body_effect;
    next.is_boundary = base.is_boundary;
    next.is_runtime_internal = base.is_runtime_internal;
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

    fn summary_with_obligation(
        obligation: ReturnObligation,
        cause: DeferralCauseKind,
    ) -> PreemptSummary {
        PreemptSummary {
            body_effect: BodyEffect::SelfContainedDeferred,
            return_obligation: obligation,
            primary_cause: cause,
            ..PreemptSummary::preemptible()
        }
    }

    #[test]
    fn merge_return_obligation_is_associative_commutative_and_idempotent() {
        let obligations = [
            ReturnObligation::None,
            ReturnObligation::TiedToReturn,
            ReturnObligation::Poison,
            ReturnObligation::TiedToArgs(0),
            ReturnObligation::TiedToArgs(1),
            ReturnObligation::TiedToArgs(2),
            ReturnObligation::TiedToArgs(3),
            ReturnObligation::TiedToArgs(u64::MAX),
        ];

        for a in obligations {
            assert_eq!(merge_return_obligation(a, a), a);
            for b in obligations {
                assert_eq!(merge_return_obligation(a, b), merge_return_obligation(b, a));
                for c in obligations {
                    assert_eq!(
                        merge_return_obligation(merge_return_obligation(a, b), c),
                        merge_return_obligation(a, merge_return_obligation(b, c))
                    );
                }
            }
        }
    }

    #[test]
    fn merge_return_obligation_obeys_dominance_and_argument_union() {
        use ReturnObligation::{None, Poison, TiedToArgs, TiedToReturn};

        for obligation in [None, TiedToReturn, TiedToArgs(17), TiedToArgs(u64::MAX)] {
            assert_eq!(merge_return_obligation(Poison, obligation), Poison);
            assert_eq!(merge_return_obligation(obligation, Poison), Poison);
        }
        for obligation in [None, TiedToArgs(17), TiedToArgs(u64::MAX)] {
            assert_eq!(merge_return_obligation(TiedToReturn, obligation), TiedToReturn);
            assert_eq!(merge_return_obligation(obligation, TiedToReturn), TiedToReturn);
        }
        assert_eq!(merge_return_obligation(None, TiedToArgs(5)), TiedToArgs(5));
        assert_eq!(merge_return_obligation(TiedToArgs(5), TiedToArgs(10)), TiedToArgs(15));
    }

    #[test]
    fn compose_direct_call_handles_self_and_callee_poison() {
        let summary = summary_with_obligation(
            ReturnObligation::Poison,
            DeferralCauseKind::UnsafeNonPriv,
        );
        let uninstrumented = compose_direct_call(summary, false);
        assert!(uninstrumented.record_callee_poison);
        assert!(uninstrumented.emit_local_poison);
        assert!(uninstrumented.defer_terminator);
        assert_eq!(
            uninstrumented.defer_cause,
            Some(DeferralCauseKind::IndefiniteEscalation)
        );

        let self_instrumented = compose_direct_call(summary, true);
        assert!(self_instrumented.record_callee_poison);
        assert!(!self_instrumented.emit_local_poison);
        assert!(!self_instrumented.defer_terminator);
        assert_eq!(self_instrumented.defer_cause, None);
    }

    #[test]
    fn compose_direct_call_tracks_return_origins_and_arguments() {
        for (cause, tls, guard, thread_id) in [
            (DeferralCauseKind::TlsRoot, true, false, false),
            (DeferralCauseKind::EscapingTlsHandle, true, false, false),
            (DeferralCauseKind::UnsafeNonPriv, false, true, false),
            (DeferralCauseKind::ThreadIdentity, false, true, true),
        ] {
            let effect = compose_direct_call(
                summary_with_obligation(ReturnObligation::TiedToReturn, cause),
                false,
            );
            assert!(effect.defer_terminator);
            assert_eq!(effect.defer_cause, Some(cause));
            assert_eq!(effect.dest_gets_tls_origin, tls);
            assert_eq!(effect.dest_gets_guard_owned, guard);
            assert_eq!(effect.dest_gets_thread_id, thread_id);
        }

        let effect = compose_direct_call(
            summary_with_obligation(ReturnObligation::TiedToArgs(0b1010), DeferralCauseKind::TlsRoot),
            false,
        );
        assert!(effect.defer_terminator);
        assert_eq!(effect.defer_cause, Some(DeferralCauseKind::TlsRoot));
        assert_eq!(effect.taint_arg_mask, 0b1010);
        assert!(!effect.dest_gets_tls_origin);
        assert!(!effect.dest_gets_guard_owned);
        assert!(!effect.dest_gets_thread_id);
    }

    #[test]
    fn compose_direct_call_handles_caller_deferral_and_runtime_internal() {
        let summary = PreemptSummary::requires_caller(DeferralCauseKind::ForeignFunctionCall);
        let effect = compose_direct_call(summary, false);
        assert!(effect.defer_terminator);
        assert_eq!(effect.defer_cause, Some(DeferralCauseKind::ForeignFunctionCall));

        let runtime_internal = PreemptSummary { is_runtime_internal: true, ..summary };
        let effect = compose_direct_call(runtime_internal, false);
        assert!(!effect.defer_terminator);
        assert_eq!(effect.defer_cause, None);
    }

    #[test]
    fn compose_direct_call_propagates_unknown_raw_argument_mask_without_deferring() {
        let summary = PreemptSummary {
            unknown_raw_args_mask: 0b1010,
            ..PreemptSummary::preemptible()
        };
        let effect = compose_direct_call(summary, false);
        assert_eq!(effect.taint_unknown_raw_arg_mask, 0b1010);
        assert!(!effect.defer_terminator);
        assert_eq!(effect.taint_arg_mask, 0);
    }

    #[test]
    fn trampoline_callback_composition_merges_arguments_and_poison() {
        let base = PreemptSummary {
            body_effect: BodyEffect::SelfContainedDeferred,
            is_boundary: true,
            is_runtime_internal: true,
            ..PreemptSummary::default()
        };
        let current = PreemptSummary {
            return_obligation: ReturnObligation::TiedToArgs(0b0010),
            ..PreemptSummary::default()
        };
        let callback = summary_with_obligation(
            ReturnObligation::TiedToArgs(0b1000),
            DeferralCauseKind::OpaqueIndirectCall,
        );
        let merged = compose_callback_into_boundary(
            base,
            current,
            CallbackBoundaryKind::Trampoline,
            callback,
            0b0100,
        );
        assert_eq!(merged.return_obligation, ReturnObligation::TiedToArgs(0b0110));
        assert_eq!(merged.primary_cause, DeferralCauseKind::OpaqueIndirectCall);

        let poisoned = compose_callback_into_boundary(
            base,
            merged,
            CallbackBoundaryKind::Trampoline,
            summary_with_obligation(ReturnObligation::Poison, DeferralCauseKind::TlsRoot),
            1,
        );
        assert_eq!(poisoned.return_obligation, ReturnObligation::Poison);
        assert_eq!(poisoned.primary_cause, DeferralCauseKind::IndefiniteEscalation);
        assert_eq!(poisoned.body_effect, base.body_effect);
        assert_eq!(poisoned.is_boundary, base.is_boundary);
        assert_eq!(poisoned.is_runtime_internal, base.is_runtime_internal);
    }

    #[test]
    fn trampoline_callback_composition_propagates_return_ties() {
        let base = PreemptSummary::default();
        let callback = summary_with_obligation(
            ReturnObligation::TiedToReturn,
            DeferralCauseKind::ThreadIdentity,
        );
        let merged = compose_callback_into_boundary(
            base,
            base,
            CallbackBoundaryKind::Trampoline,
            callback,
            1,
        );
        assert_eq!(merged.return_obligation, ReturnObligation::TiedToReturn);
        assert_eq!(merged.primary_cause, DeferralCauseKind::ThreadIdentity);

        let already_poisoned = PreemptSummary {
            return_obligation: ReturnObligation::Poison,
            primary_cause: DeferralCauseKind::IndefiniteEscalation,
            ..PreemptSummary::default()
        };
        let preserved = compose_callback_into_boundary(
            base,
            already_poisoned,
            CallbackBoundaryKind::Trampoline,
            callback,
            1,
        );
        assert_eq!(preserved.return_obligation, ReturnObligation::Poison);
        assert_eq!(preserved.primary_cause, DeferralCauseKind::IndefiniteEscalation);
    }

    #[test]
    fn trampoline_callback_propagates_upvar_store_without_return_tie() {
        let base = PreemptSummary::default();
        let callback = PreemptSummary {
            stores_arg_to_upvar: true,
            ..PreemptSummary::default()
        };
        let merged = compose_callback_into_boundary(
            base,
            base,
            CallbackBoundaryKind::Trampoline,
            callback,
            0b0100,
        );
        assert!(merged.stores_arg_to_upvar);
        assert_eq!(merged.return_obligation, ReturnObligation::None);
    }

    #[test]
    fn tls_root_callback_composition_handles_escape_and_address_exposure() {
        let base = PreemptSummary::default();
        let poisoned_callback = summary_with_obligation(
            ReturnObligation::Poison,
            DeferralCauseKind::UnsafeNonPriv,
        );
        let poisoned = compose_callback_into_boundary(
            base,
            base,
            CallbackBoundaryKind::TlsRoot,
            poisoned_callback,
            0,
        );
        assert_eq!(poisoned.return_obligation, ReturnObligation::Poison);
        assert_eq!(poisoned.primary_cause, DeferralCauseKind::IndefiniteEscalation);

        let escaped = PreemptSummary { escapes_arg_to_global: true, ..PreemptSummary::default() };
        let poisoned = compose_callback_into_boundary(
            base,
            base,
            CallbackBoundaryKind::TlsRoot,
            escaped,
            0,
        );
        assert_eq!(poisoned.return_obligation, ReturnObligation::Poison);
        assert_eq!(poisoned.primary_cause, DeferralCauseKind::IndefiniteEscalation);

        let exposes = PreemptSummary { exposes_arg_addr: true, ..PreemptSummary::default() };
        let tied = compose_callback_into_boundary(
            base,
            base,
            CallbackBoundaryKind::TlsRoot,
            exposes,
            0,
        );
        assert_eq!(tied.return_obligation, ReturnObligation::TiedToReturn);
        assert_eq!(tied.primary_cause, DeferralCauseKind::ThreadIdentity);

        let returns = PreemptSummary { returns_arg_addr: true, ..PreemptSummary::default() };
        let tied = compose_callback_into_boundary(
            base,
            base,
            CallbackBoundaryKind::TlsRoot,
            returns,
            0,
        );
        assert_eq!(tied.return_obligation, ReturnObligation::TiedToReturn);
        assert_eq!(tied.primary_cause, DeferralCauseKind::TlsRoot);
    }

    #[test]
    fn tls_root_callback_composition_handles_ties_and_deferral() {
        let base = PreemptSummary::default();
        let callback = summary_with_obligation(
            ReturnObligation::TiedToReturn,
            DeferralCauseKind::EscapingTlsHandle,
        );
        let tied = compose_callback_into_boundary(
            base,
            base,
            CallbackBoundaryKind::TlsRoot,
            callback,
            0,
        );
        assert_eq!(tied.return_obligation, ReturnObligation::TiedToReturn);
        assert_eq!(tied.primary_cause, DeferralCauseKind::EscapingTlsHandle);

        let args_callback = summary_with_obligation(
            ReturnObligation::TiedToArgs(0b1000),
            DeferralCauseKind::OpaqueIndirectCall,
        );
        let args_tied = compose_callback_into_boundary(
            base,
            base,
            CallbackBoundaryKind::TlsRoot,
            args_callback,
            0b0010,
        );
        assert_eq!(args_tied.return_obligation, ReturnObligation::TiedToArgs(0b0010));
        assert_eq!(args_tied.primary_cause, DeferralCauseKind::Unknown);

        let default_mask = compose_callback_into_boundary(
            base,
            base,
            CallbackBoundaryKind::TlsRoot,
            args_callback,
            0,
        );
        assert_eq!(default_mask.return_obligation, ReturnObligation::TiedToArgs(2));

        let requires_caller = PreemptSummary::requires_caller(DeferralCauseKind::ForeignFunctionCall);
        let deferral_tie = compose_callback_into_boundary(
            base,
            base,
            CallbackBoundaryKind::TlsRoot,
            requires_caller,
            0b0100,
        );
        assert_eq!(deferral_tie.return_obligation, ReturnObligation::TiedToArgs(0b0100));

        let existing_args = PreemptSummary {
            return_obligation: ReturnObligation::TiedToArgs(1),
            ..PreemptSummary::default()
        };
        let merged_args = compose_callback_into_boundary(
            base,
            existing_args,
            CallbackBoundaryKind::TlsRoot,
            requires_caller,
            4,
        );
        assert_eq!(merged_args.return_obligation, ReturnObligation::TiedToArgs(5));

        let existing_poison = PreemptSummary {
            return_obligation: ReturnObligation::Poison,
            ..PreemptSummary::default()
        };
        let preserved = compose_callback_into_boundary(
            base,
            existing_poison,
            CallbackBoundaryKind::TlsRoot,
            requires_caller,
            4,
        );
        assert_eq!(preserved.return_obligation, ReturnObligation::Poison);
    }

    #[test]
    fn tls_root_callback_upvar_store_ties_arguments_to_escaping_tls_handle() {
        let base = PreemptSummary::default();
        let callback = PreemptSummary {
            stores_arg_to_upvar: true,
            ..PreemptSummary::default()
        };
        let tied = compose_callback_into_boundary(
            base,
            base,
            CallbackBoundaryKind::TlsRoot,
            callback,
            0b0100,
        );
        assert_eq!(tied.return_obligation, ReturnObligation::TiedToArgs(0b0100));
        assert_eq!(tied.primary_cause, DeferralCauseKind::EscapingTlsHandle);

        let poisoned = PreemptSummary {
            return_obligation: ReturnObligation::Poison,
            primary_cause: DeferralCauseKind::IndefiniteEscalation,
            ..PreemptSummary::default()
        };
        let preserved = compose_callback_into_boundary(
            base,
            poisoned,
            CallbackBoundaryKind::TlsRoot,
            callback,
            0b0100,
        );
        assert_eq!(preserved.return_obligation, ReturnObligation::Poison);
        assert_eq!(preserved.primary_cause, DeferralCauseKind::IndefiniteEscalation);

        let tied_to_return = PreemptSummary {
            return_obligation: ReturnObligation::TiedToReturn,
            primary_cause: DeferralCauseKind::TlsRoot,
            ..PreemptSummary::default()
        };
        let preserved = compose_callback_into_boundary(
            base,
            tied_to_return,
            CallbackBoundaryKind::TlsRoot,
            callback,
            0b0100,
        );
        assert_eq!(preserved.return_obligation, ReturnObligation::TiedToReturn);
    }
}
