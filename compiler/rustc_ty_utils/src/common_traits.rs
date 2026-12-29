//! Queries for checking whether a type implements one of a few common traits.

use rustc_attr_ir::lang_items::LangItem;
use rustc_data_structures::fx::FxHashMap;
use rustc_infer::infer::TyCtxtInferExt;
use rustc_middle::query::Providers;
use rustc_middle::middle::preempt::PreemptTyProps;
use rustc_middle::ty::{self, EarlyBinder, Ty, TyCtxt, TypingEnv};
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
    match root_ty.kind() {
        ty::Bool
        | ty::Char
        | ty::Int(_)
        | ty::Uint(_)
        | ty::Float(_)
        | ty::Str
        | ty::Never
        | ty::FnDef(..)
        | ty::Foreign(..) => return PreemptTyProps::EMPTY,
        ty::RawPtr(..) => return PreemptTyProps::CONTAINS_PTR_OR_REF,
        ty::FnPtr(..) => {
            return PreemptTyProps::CONTAINS_PTR_OR_REF.union(PreemptTyProps::CONTAINS_FN_PTR);
        }
        ty::Dynamic(..) => {
            let mut props = PreemptTyProps::CONTAINS_PTR_OR_REF;
            if !root_ty.is_preempt_send(tcx, env) {
                props.insert(PreemptTyProps::OWNS_DYN);
            }
            return props;
        }
        ty::Ref(_, inner, mutbl) => {
            let mut props = PreemptTyProps::CONTAINS_PTR_OR_REF;
            if inner.preempt_ty_props(tcx).contains(PreemptTyProps::CONTAINS_FN_PTR) {
                props.insert(PreemptTyProps::CONTAINS_FN_PTR);
            }
            if mutbl == ty::Mutability::Not && !root_ty.is_preempt_send(tcx, env) {
                props.insert(PreemptTyProps::CONTAINS_NON_SEND_SHARED_REF);
            }
            return props;
        }
        ty::Pat(inner, _) => return inner.preempt_ty_props(tcx),
        ty::Array(inner, _) | ty::Slice(inner) => {
            let props = inner.preempt_ty_props(tcx);
            return PreemptTyProps::from_bits_truncate(
                props.bits() & !PreemptTyProps::IS_REFCOUNT_WRAPPER.bits(),
            );
        }
        ty::Tuple(elems) => {
            let mut props = PreemptTyProps::EMPTY;
            for elem in elems.iter() {
                props.insert(elem.preempt_ty_props(tcx));
            }
            return PreemptTyProps::from_bits_truncate(
                props.bits() & !PreemptTyProps::IS_REFCOUNT_WRAPPER.bits(),
            );
        }
        _ => {}
    }

    let mut props = PreemptTyProps::EMPTY;
    if preempt_ty_is_refcount_wrapper(tcx, env, root_ty, 0) {
        props.insert(PreemptTyProps::IS_REFCOUNT_WRAPPER);
    }
    props.insert(preempt_ty_walk_structural(tcx, env, root_ty));
    props
}

const PREEMPT_TYPE_WALK_LIMIT: usize = 1024;
const MODE_OWNS_DYN: u8 = 1 << 0;
const MODE_PTR_OR_REF: u8 = 1 << 1;
const MODE_FN_PTR: u8 = 1 << 2;
const MODE_NON_SEND_SHARED_REF: u8 = 1 << 3;
const MODE_ALL: u8 =
    MODE_OWNS_DYN | MODE_PTR_OR_REF | MODE_FN_PTR | MODE_NON_SEND_SHARED_REF;

fn push_coroutine_witness_types<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: rustc_hir::def_id::DefId,
    args: ty::GenericArgs<'tcx>,
    todo: u8,
    pending: &mut Vec<(Ty<'tcx>, u8)>,
) {
    if let Some(witness) = tcx.mir_coroutine_witnesses(def_id) {
        for field_ty in &witness.field_tys {
            pending.push((
                EarlyBinder::bind(tcx, field_ty.ty).instantiate(tcx, args).skip_norm_wip(),
                todo,
            ));
        }
    }
}

fn set_mode_props(props: &mut PreemptTyProps, remaining: &mut u8, mask: u8) {
    if mask & MODE_OWNS_DYN != 0 {
        props.insert(PreemptTyProps::OWNS_DYN);
    }
    if mask & MODE_PTR_OR_REF != 0 {
        props.insert(PreemptTyProps::CONTAINS_PTR_OR_REF);
    }
    if mask & MODE_FN_PTR != 0 {
        props.insert(PreemptTyProps::CONTAINS_FN_PTR);
    }
    if mask & MODE_NON_SEND_SHARED_REF != 0 {
        props.insert(PreemptTyProps::CONTAINS_NON_SEND_SHARED_REF);
    }
    *remaining &= !mask;
}

fn preempt_ty_walk_structural<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    root_ty: Ty<'tcx>,
) -> PreemptTyProps {
    let mut props = PreemptTyProps::EMPTY;
    let mut remaining = MODE_ALL;
    let mut pending = vec![(root_ty, MODE_ALL)];
    let mut seen: FxHashMap<Ty<'tcx>, u8> = FxHashMap::default();

    while let Some((cur, mode)) = pending.pop() {
        let want = mode & remaining;
        if want == 0 {
            continue;
        }
        let entry = seen.entry(cur).or_insert(0);
        let todo = want & !*entry;
        if todo == 0 {
            continue;
        }
        *entry |= todo;
        if seen.len() > PREEMPT_TYPE_WALK_LIMIT {
            let rest = remaining;
            set_mode_props(&mut props, &mut remaining, rest);
            break;
        }

        match cur.kind() {
            ty::Bool
            | ty::Char
            | ty::Int(_)
            | ty::Uint(_)
            | ty::Float(_)
            | ty::Str
            | ty::Never
            | ty::FnDef(..)
            | ty::Foreign(..) => {}
            ty::Dynamic(..) => {
                if todo & MODE_PTR_OR_REF != 0 {
                    set_mode_props(&mut props, &mut remaining, MODE_PTR_OR_REF);
                }
                if todo & MODE_OWNS_DYN != 0 && !cur.is_preempt_send(tcx, env) {
                    set_mode_props(&mut props, &mut remaining, MODE_OWNS_DYN);
                }
            }
            ty::FnPtr(..) => {
                set_mode_props(&mut props, &mut remaining, todo & (MODE_PTR_OR_REF | MODE_FN_PTR));
            }
            ty::RawPtr(..) => {
                if todo & MODE_PTR_OR_REF != 0 {
                    set_mode_props(&mut props, &mut remaining, MODE_PTR_OR_REF);
                }
            }
            ty::Ref(_, inner, mutbl) => {
                if todo & MODE_PTR_OR_REF != 0 {
                    set_mode_props(&mut props, &mut remaining, MODE_PTR_OR_REF);
                }
                if todo & MODE_NON_SEND_SHARED_REF != 0
                    && mutbl == ty::Mutability::Not
                    && !cur.is_preempt_send(tcx, env)
                {
                    set_mode_props(&mut props, &mut remaining, MODE_NON_SEND_SHARED_REF);
                }
                if todo & MODE_FN_PTR != 0 && remaining & MODE_FN_PTR != 0 {
                    pending.push((inner, MODE_FN_PTR));
                }
            }
            ty::Array(inner, _) | ty::Slice(inner) | ty::Pat(inner, _) => {
                pending.push((inner, todo));
            }
            ty::Tuple(elems) => {
                for elem in elems.iter() {
                    pending.push((elem, todo));
                }
            }
            ty::Closure(_, args) => {
                pending.push((args.as_closure().tupled_upvars_ty(), todo));
            }
            ty::CoroutineClosure(_, args) => {
                pending.push((args.as_coroutine_closure().tupled_upvars_ty(), todo));
            }
            ty::Coroutine(def_id, args) => {
                pending.push((args.as_coroutine().tupled_upvars_ty(), todo));
                push_coroutine_witness_types(tcx, def_id, args, todo, &mut pending);
            }
            ty::CoroutineWitness(def_id, args) => {
                push_coroutine_witness_types(tcx, def_id, args, todo, &mut pending);
            }
            ty::UnsafeBinder(inner) => {
                pending.push((tcx.instantiate_bound_regions_with_erased(inner.into()), todo));
            }
            ty::Adt(adt, args) => {
                if adt.is_phantom_data() {
                    continue;
                }
                let did = adt.did();
                let is_box_rc_arc = adt.is_box()
                    || tcx.is_diagnostic_item(sym::Rc, did)
                    || tcx.is_diagnostic_item(sym::Arc, did);
                let is_vec = tcx.is_diagnostic_item(sym::Vec, did);
                let is_non_null = tcx.is_lang_item(did, LangItem::NonNull);
                let is_raw_waker_vtable = tcx.crate_name(did.krate) == sym::core
                    && tcx
                        .opt_item_name(did)
                        .is_some_and(|name| name.as_str() == "RawWakerVTable");
                let mut field_mode = todo;
                if field_mode & MODE_PTR_OR_REF != 0 && (is_box_rc_arc || is_vec || is_non_null) {
                    set_mode_props(&mut props, &mut remaining, MODE_PTR_OR_REF);
                    field_mode &= !MODE_PTR_OR_REF;
                }
                if field_mode & MODE_OWNS_DYN != 0 && is_box_rc_arc {
                    if let Some(elem) = args.types().next() {
                        pending.push((elem, MODE_OWNS_DYN));
                    }
                    field_mode &= !MODE_OWNS_DYN;
                }
                if is_non_null || is_raw_waker_vtable {
                    field_mode &= !MODE_FN_PTR;
                }
                field_mode &= remaining;
                if field_mode != 0 {
                    for field in adt.all_fields() {
                        let Ok(field_ty) =
                            tcx.try_normalize_erasing_regions(env, field.ty(tcx, args))
                        else {
                            set_mode_props(&mut props, &mut remaining, field_mode);
                            break;
                        };
                        if !field_ty.is_primitive_ty() {
                            pending.push((field_ty, field_mode));
                        }
                    }
                }
            }
            ty::View(adt, args, _) => pending.push((Ty::new_adt(tcx, adt, args), todo)),
            ty::Alias(..) => match tcx.try_normalize_erasing_regions(env, ty::Unnormalized::new_wip(cur)) {
                Ok(normalized) if normalized != cur => pending.push((normalized, todo)),
                _ => set_mode_props(&mut props, &mut remaining, todo),
            },
            ty::Param(..)
            | ty::Bound(..)
            | ty::Placeholder(..)
            | ty::Infer(..)
            | ty::Error(..) => set_mode_props(&mut props, &mut remaining, todo),
        }
        if remaining == 0 {
            break;
        }
    }

    props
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
