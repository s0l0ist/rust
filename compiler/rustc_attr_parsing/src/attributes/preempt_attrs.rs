use rustc_attr_ir::PreemptRootKind;
use rustc_feature::AttributeStability;

use super::prelude::*;

pub(crate) struct RustcPreemptRootParser;

impl SingleAttributeParser for RustcPreemptRootParser {
    const PATH: &[Symbol] = &[sym::rustc_preempt_root];
    const ALLOWED_TARGETS: AllowedTargets<'_> = AllowedTargets::AllowList(&[
        Allow(Target::Fn),
        Allow(Target::ForeignFn),
        Allow(Target::Method(MethodKind::Inherent)),
        Allow(Target::Method(MethodKind::Trait { body: false })),
        Allow(Target::Method(MethodKind::Trait { body: true })),
        Allow(Target::Method(MethodKind::TraitImpl)),
    ]);
    const TEMPLATE: AttributeTemplate = template!(List: &[
        "tls",
        "thread_id",
        "sync_wait",
    ]);
    const STABILITY: AttributeStability = unstable!(rustc_attrs);

    fn convert(cx: &mut AcceptContext<'_, '_>, args: &ArgParser) -> Option<AttributeKind> {
        let list = cx.expect_list(args, cx.attr_span)?;
        if list.len() != 1 {
            if list.is_empty() {
                cx.adcx().expected_at_least_one_argument(list.span);
            } else {
                cx.adcx().expected_single_argument(list.span, list.len());
            }
            return None;
        }

        let arg = list.mixed().next().unwrap();
        let Some(meta) = arg.meta_item_no_args() else {
            cx.adcx().expected_identifier(arg.span());
            return None;
        };
        let Some(ident) = meta.ident() else {
            cx.adcx().expected_identifier(meta.path().span());
            return None;
        };
        let kind = match ident.name {
            sym::tls => PreemptRootKind::Tls,
            sym::thread_id => PreemptRootKind::ThreadId,
            sym::sync_wait => PreemptRootKind::SyncWait,
            _ => {
                cx.adcx().expected_specific_argument(
                    ident.span,
                    &[sym::tls, sym::thread_id, sym::sync_wait],
                );
                return None;
            }
        };
        Some(AttributeKind::RustcPreemptRoot(kind, arg.span()))
    }
}

pub(crate) struct RustcPreemptRuntimeParser;

impl NoArgsAttributeParser for RustcPreemptRuntimeParser {
    const PATH: &[Symbol] = &[sym::rustc_preempt_runtime];
    const ALLOWED_TARGETS: AllowedTargets<'_> = AllowedTargets::AllowList(&[
        Allow(Target::Crate),
        Allow(Target::Fn),
        Allow(Target::Closure),
        Allow(Target::Impl { of_trait: false }),
        Allow(Target::Impl { of_trait: true }),
        Allow(Target::Method(MethodKind::Inherent)),
        Allow(Target::Method(MethodKind::Trait { body: false })),
        Allow(Target::Method(MethodKind::Trait { body: true })),
        Allow(Target::Method(MethodKind::TraitImpl)),
        Allow(Target::Mod),
    ]);
    const STABILITY: AttributeStability = unstable!(rustc_attrs);
    const CREATE: fn(Span) -> AttributeKind = AttributeKind::RustcPreemptRuntime;
}

pub(crate) struct RustcPreemptBoundaryParser;

impl NoArgsAttributeParser for RustcPreemptBoundaryParser {
    const PATH: &[Symbol] = &[sym::rustc_preempt_boundary];
    const ALLOWED_TARGETS: AllowedTargets<'_> = AllowedTargets::AllowList(&[
        Allow(Target::Fn),
        Allow(Target::Method(MethodKind::Inherent)),
        Allow(Target::Method(MethodKind::Trait { body: true })),
        Allow(Target::Method(MethodKind::TraitImpl)),
    ]);
    const STABILITY: AttributeStability = unstable!(rustc_attrs);
    const CREATE: fn(Span) -> AttributeKind = AttributeKind::RustcPreemptBoundary;
}
