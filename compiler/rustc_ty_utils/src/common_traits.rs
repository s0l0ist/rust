//! Queries for checking whether a type implements one of a few common traits.

use rustc_attr_ir::lang_items::LangItem;
use rustc_data_structures::fx::FxHashSet;
use rustc_infer::infer::TyCtxtInferExt;
use rustc_middle::query::Providers;
use rustc_middle::middle::preempt::PreemptTyProps;
use rustc_middle::ty::{self, Ty, TyCtxt, TypingEnv};
use rustc_span::{sym, DUMMY_SP};
use rustc_trait_selection::traits;

fn is_copy_raw<'tcx>(tcx: TyCtxt<'tcx>, query: ty::PseudoCanonicalInput<'tcx, Ty<'tcx>>) -> bool {
    is_trait_raw(tcx, query, LangItem::Copy)
}

fn is_use_cloned_raw<'tcx>(
    tcx: TyCtxt<'tcx>,
    query: ty::PseudoCanonicalInput<'tcx, Ty<'tcx>>,
) -> bool {
    is_trait_raw(tcx, query, LangItem::UseCloned)
}

fn is_sized_raw<'tcx>(tcx: TyCtxt<'tcx>, query: ty::PseudoCanonicalInput<'tcx, Ty<'tcx>>) -> bool {
    is_trait_raw(tcx, query, LangItem::Sized)
}

fn is_freeze_raw<'tcx>(tcx: TyCtxt<'tcx>, query: ty::PseudoCanonicalInput<'tcx, Ty<'tcx>>) -> bool {
    is_trait_raw(tcx, query, LangItem::Freeze)
}

fn is_unsafe_unpin_raw<'tcx>(
    tcx: TyCtxt<'tcx>,
    query: ty::PseudoCanonicalInput<'tcx, Ty<'tcx>>,
) -> bool {
    is_trait_raw(tcx, query, LangItem::UnsafeUnpin)
}

fn is_preempt_guard_free_raw<'tcx>(
    tcx: TyCtxt<'tcx>,
    query: ty::PseudoCanonicalInput<'tcx, Ty<'tcx>>,
) -> bool {
    is_optional_trait_raw(tcx, query, LangItem::PreemptGuardFree)
}

fn is_preempt_value_raw<'tcx>(
    tcx: TyCtxt<'tcx>,
    query: ty::PseudoCanonicalInput<'tcx, Ty<'tcx>>,
) -> bool {
    is_optional_trait_raw(tcx, query, LangItem::PreemptValue)
}

fn is_send_raw<'tcx>(
    tcx: TyCtxt<'tcx>,
    query: ty::PseudoCanonicalInput<'tcx, Ty<'tcx>>,
) -> bool {
    is_optional_trait_raw(tcx, query, LangItem::Send)
}

fn preempt_ty_props<'tcx>(tcx: TyCtxt<'tcx>, root_ty: Ty<'tcx>) -> PreemptTyProps {
    let env = TypingEnv::fully_monomorphized();
    let mut props = PreemptTyProps::EMPTY;

    if preempt_ty_owns_dyn(tcx, env, root_ty) {
        props.insert(PreemptTyProps::OWNS_DYN);
    }
    if preempt_ty_contains_ptr_or_ref(tcx, env, root_ty) {
        props.insert(PreemptTyProps::CONTAINS_PTR_OR_REF);
    }
    if preempt_ty_contains_fn_ptr(tcx, env, root_ty) {
        props.insert(PreemptTyProps::CONTAINS_FN_PTR);
    }
    if preempt_ty_is_refcount_wrapper(tcx, env, root_ty, 0) {
        props.insert(PreemptTyProps::IS_REFCOUNT_WRAPPER);
    }
    if preempt_ty_contains_non_send_shared_ref(tcx, env, root_ty) {
        props.insert(PreemptTyProps::CONTAINS_NON_SEND_SHARED_REF);
    }

    props
}

const PREEMPT_TYPE_WALK_LIMIT: usize = 1024;

fn preempt_ty_owns_dyn<'tcx>(tcx: TyCtxt<'tcx>, env: TypingEnv<'tcx>, root_ty: Ty<'tcx>) -> bool {
    let mut pending = vec![root_ty];
    let mut seen: FxHashSet<Ty<'tcx>> = FxHashSet::default();
    while let Some(cur) = pending.pop() {
        if !seen.insert(cur) {
            continue;
        }
        if seen.len() > PREEMPT_TYPE_WALK_LIMIT {
            return true;
        }
        match cur.kind() {
            ty::Dynamic(..) => {
                if !cur.is_preempt_send(tcx, env) {
                    return true;
                }
            }
            ty::Ref(..) | ty::RawPtr(..) => {}
            ty::Array(inner, _) | ty::Slice(inner) | ty::Pat(inner, _) => pending.push(inner),
            ty::Tuple(elems) => pending.extend(elems.iter()),
            ty::Adt(adt, args) => {
                if adt.is_phantom_data() {
                    continue;
                }
                if adt.is_box()
                    || tcx.is_diagnostic_item(sym::Rc, adt.did())
                    || tcx.is_diagnostic_item(sym::Arc, adt.did())
                {
                    if let Some(elem) = args.types().next() {
                        pending.push(elem);
                    }
                    continue;
                }
                for field in adt.all_fields() {
                    let Ok(field_ty) = tcx.try_normalize_erasing_regions(env, field.ty(tcx, args))
                    else {
                        return true;
                    };
                    pending.push(field_ty);
                }
            }
            _ => {}
        }
    }
    false
}

fn preempt_ty_contains_ptr_or_ref<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    root_ty: Ty<'tcx>,
) -> bool {
    let mut pending = vec![root_ty];
    let mut seen: FxHashSet<Ty<'tcx>> = FxHashSet::default();
    while let Some(cur) = pending.pop() {
        if !seen.insert(cur) {
            continue;
        }
        if seen.len() > PREEMPT_TYPE_WALK_LIMIT {
            return true;
        }
        match cur.kind() {
            ty::RawPtr(..) | ty::Ref(..) | ty::Dynamic(..) | ty::FnPtr(..) => return true,
            ty::Array(inner, _) | ty::Slice(inner) | ty::Pat(inner, _) => pending.push(inner),
            ty::Tuple(elems) => pending.extend(elems.iter()),
            ty::Closure(_, args) | ty::Coroutine(_, args) | ty::CoroutineClosure(_, args) => {
                pending.extend(args.types());
            }
            ty::Adt(adt, args) => {
                if adt.is_phantom_data() {
                    continue;
                }
                if adt.is_box()
                    || tcx.is_diagnostic_item(sym::Rc, adt.did())
                    || tcx.is_diagnostic_item(sym::Arc, adt.did())
                    || tcx.is_diagnostic_item(sym::Vec, adt.did())
                    || tcx.is_lang_item(adt.did(), LangItem::NonNull)
                {
                    return true;
                }
                for field in adt.all_fields() {
                    let Ok(field_ty) = tcx.try_normalize_erasing_regions(env, field.ty(tcx, args))
                    else {
                        return true;
                    };
                    pending.push(field_ty);
                }
            }
            _ => {}
        }
    }
    false
}

fn preempt_ty_contains_fn_ptr<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    root_ty: Ty<'tcx>,
) -> bool {
    let mut pending = vec![root_ty];
    let mut seen: FxHashSet<Ty<'tcx>> = FxHashSet::default();
    while let Some(cur) = pending.pop() {
        if !seen.insert(cur) {
            continue;
        }
        if seen.len() > PREEMPT_TYPE_WALK_LIMIT {
            return true;
        }
        match cur.kind() {
            ty::FnPtr(..) => return true,
            ty::Ref(_, inner, _) => pending.push(inner),
            ty::RawPtr(..) => {}
            ty::Array(inner, _) | ty::Slice(inner) | ty::Pat(inner, _) => pending.push(inner),
            ty::Tuple(elems) => pending.extend(elems.iter()),
            ty::Closure(_, args) | ty::Coroutine(_, args) | ty::CoroutineClosure(_, args) => {
                pending.extend(args.types());
            }
            ty::Adt(adt, args) => {
                if adt.is_phantom_data()
                    || tcx.is_lang_item(adt.did(), LangItem::NonNull)
                    || (tcx.crate_name(adt.did().krate) == sym::core
                        && tcx
                            .opt_item_name(adt.did())
                            .is_some_and(|name| name.as_str() == "RawWakerVTable"))
                {
                    continue;
                }
                for field in adt.all_fields() {
                    let Ok(field_ty) = tcx.try_normalize_erasing_regions(env, field.ty(tcx, args))
                    else {
                        return true;
                    };
                    pending.push(field_ty);
                }
            }
            _ => {}
        }
    }
    false
}

fn preempt_ty_is_refcount_adt<'tcx>(tcx: TyCtxt<'tcx>, adt: ty::AdtDef<'tcx>) -> bool {
    tcx.is_diagnostic_item(sym::Arc, adt.did())
        || tcx.is_diagnostic_item(sym::Rc, adt.did())
        || (tcx.crate_name(adt.did().krate) == sym::alloc
            && tcx.opt_item_name(adt.did()).is_some_and(|name| name.as_str() == "Weak"))
}

fn preempt_ty_is_transparent_result(tcx: TyCtxt<'_>, def_id: rustc_hir::def_id::DefId) -> bool {
    tcx.is_diagnostic_item(sym::Option, def_id)
        || tcx.is_diagnostic_item(sym::Result, def_id)
        || tcx.is_lang_item(def_id, LangItem::Poll)
}

fn preempt_ty_is_refcount_wrapper<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    mut cur: Ty<'tcx>,
    depth: usize,
) -> bool {
    while let ty::Pat(inner, _) = cur.kind() {
        cur = inner;
    }
    let ty::Adt(adt, args) = cur.kind() else {
        return false;
    };
    if preempt_ty_is_refcount_adt(tcx, adt) {
        return true;
    }
    if depth >= 8 || !preempt_ty_is_transparent_result(tcx, adt.did()) {
        return false;
    }

    let mut found_refcount_wrapper = false;
    for payload in args.types() {
        if preempt_ty_is_refcount_wrapper(tcx, env, payload, depth + 1) {
            found_refcount_wrapper = true;
        } else if payload.needs_drop(tcx, env) {
            return false;
        }
    }
    found_refcount_wrapper
}

fn preempt_ty_contains_non_send_shared_ref<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    root_ty: Ty<'tcx>,
) -> bool {
    let mut pending = vec![root_ty];
    let mut seen: FxHashSet<Ty<'tcx>> = FxHashSet::default();
    while let Some(cur) = pending.pop() {
        if !seen.insert(cur) {
            continue;
        }
        if seen.len() > PREEMPT_TYPE_WALK_LIMIT {
            return true;
        }
        match cur.kind() {
            ty::Ref(_, _, ty::Mutability::Not) => {
                if !cur.is_preempt_send(tcx, env) {
                    return true;
                }
            }
            ty::Array(inner, _) | ty::Slice(inner) | ty::Pat(inner, _) => pending.push(inner),
            ty::Tuple(elems) => pending.extend(elems.iter()),
            ty::Adt(adt, args) => {
                if adt.is_phantom_data() || adt.is_union() {
                    continue;
                }
                for field in adt.all_fields() {
                    let Ok(field_ty) = tcx.try_normalize_erasing_regions(env, field.ty(tcx, args))
                    else {
                        return true;
                    };
                    pending.push(field_ty);
                }
            }
            _ => {}
        }
    }
    false
}

fn is_unpin_raw<'tcx>(tcx: TyCtxt<'tcx>, query: ty::PseudoCanonicalInput<'tcx, Ty<'tcx>>) -> bool {
    is_trait_raw(tcx, query, LangItem::Unpin)
}

fn is_async_drop_raw<'tcx>(
    tcx: TyCtxt<'tcx>,
    query: ty::PseudoCanonicalInput<'tcx, Ty<'tcx>>,
) -> bool {
    is_trait_raw(tcx, query, LangItem::AsyncDrop)
}

fn is_trait_raw<'tcx>(
    tcx: TyCtxt<'tcx>,
    query: ty::PseudoCanonicalInput<'tcx, Ty<'tcx>>,
    item: LangItem,
) -> bool {
    let (infcx, param_env) =
        tcx.infer_ctxt().ignoring_regions().build_with_typing_env(query.typing_env);
    let trait_def_id = tcx.require_lang_item(item, DUMMY_SP);
    traits::type_known_to_meet_bound_modulo_regions(&infcx, param_env, query.value, trait_def_id)
}

fn is_optional_trait_raw<'tcx>(
    tcx: TyCtxt<'tcx>,
    query: ty::PseudoCanonicalInput<'tcx, Ty<'tcx>>,
    item: LangItem,
) -> bool {
    let Some(trait_def_id) = tcx.lang_items().get(item) else {
        return false;
    };
    let (infcx, param_env) =
        tcx.infer_ctxt().ignoring_regions().build_with_typing_env(query.typing_env);
    traits::type_known_to_meet_bound_modulo_regions(&infcx, param_env, query.value, trait_def_id)
}

pub(crate) fn provide(providers: &mut Providers) {
    *providers = Providers {
        is_copy_raw,
        is_use_cloned_raw,
        is_sized_raw,
        is_freeze_raw,
        is_unsafe_unpin_raw,
        is_preempt_guard_free_raw,
        is_preempt_value_raw,
        is_send_raw,
        preempt_ty_props,
        is_unpin_raw,
        is_async_drop_raw,
        ..*providers
    };
}
