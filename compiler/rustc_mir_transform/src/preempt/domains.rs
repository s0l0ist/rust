use std::cell::Cell;

use rustc_data_structures::fx::FxHashSet;
use rustc_index::IndexVec;
use rustc_index::bit_set::DenseBitSet;
use rustc_middle::mir::visit::{PlaceContext, Visitor};
use rustc_middle::mir::*;
use rustc_middle::ty::{self, Instance, Ty, TyCtxt, TypingEnv};
use rustc_trait_selection::infer::TyCtxtInferExt as _;
use rustc_trait_selection::traits;
use rustc_span::{Spanned, sym};
use super::sync_locks::{SyncTarget, SyncTargetBase};

const FLAG_GUARD_FREE_KNOWN: u8 = 1 << 0;
const FLAG_GUARD_FREE_VAL: u8 = 1 << 1;
const FLAG_PREEMPT_VALUE_KNOWN: u8 = 1 << 2;
const FLAG_PREEMPT_VALUE_VAL: u8 = 1 << 3;
const FLAG_NEEDS_DROP_KNOWN: u8 = 1 << 4;
const FLAG_NEEDS_DROP_VAL: u8 = 1 << 5;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum PointerOrigin {
    SafePrivate,
    UnknownRaw,
    Tls,
}

pub(crate) struct AbstractState {
    pub(crate) ptr_origin: IndexVec<Local, PointerOrigin>,
    local_ty_flags: IndexVec<Local, Cell<u8>>,
    pub(crate) guard_owned: DenseBitSet<Local>,
    pub(crate) thread_id: DenseBitSet<Local>,
    pub(crate) exposed_arg_addr: DenseBitSet<Local>,
    pub(crate) arg_raw_ptr: DenseBitSet<Local>,
    pub(crate) arg_ref_locals: DenseBitSet<Local>,
    pub(crate) arg_derived: DenseBitSet<Local>,
    pub(crate) arg_dep_masks: IndexVec<Local, u64>,
    pub(crate) global_static_locals: DenseBitSet<Local>,
    pub(crate) global_mut_static_locals: DenseBitSet<Local>,
    pub(crate) mut_ref_target: IndexVec<Local, Option<Local>>,
    pub(crate) closure_upvars: IndexVec<Local, Vec<Local>>,
}

impl AbstractState {
    pub(crate) fn new<'tcx>(
        tcx: TyCtxt<'tcx>,
        env: TypingEnv<'tcx>,
        instance: Instance<'tcx>,
        body: &Body<'tcx>,
    ) -> Self {
        let local_count = body.local_decls.len();
        let instance_ty = instance.ty(tcx, env);
        let is_rustic_abi = match instance_ty.kind() {
            ty::FnDef(..) | ty::FnPtr(..) => instance_ty.fn_sig_abi(tcx).is_rustic_abi(),
            _ => true,
        };
        let mut state = Self {
            ptr_origin: IndexVec::from_elem_n(PointerOrigin::SafePrivate, local_count),
            local_ty_flags: IndexVec::from_elem_n(Cell::new(0u8), local_count),
            guard_owned: DenseBitSet::new_empty(local_count),
            thread_id: DenseBitSet::new_empty(local_count),
            exposed_arg_addr: DenseBitSet::new_empty(local_count),
            arg_raw_ptr: DenseBitSet::new_empty(local_count),
            arg_ref_locals: DenseBitSet::new_empty(local_count),
            arg_derived: DenseBitSet::new_empty(local_count),
            arg_dep_masks: IndexVec::from_elem_n(0u64, local_count),
            global_static_locals: DenseBitSet::new_empty(local_count),
            global_mut_static_locals: DenseBitSet::new_empty(local_count),
            mut_ref_target: IndexVec::from_elem_n(None, local_count),
            closure_upvars: IndexVec::from_elem_n(Vec::new(), local_count),
        };

        for (local, decl) in body.local_decls.iter_enumerated() {
            if let ClearCrossCrate::Set(info) = &decl.local_info
                && let LocalInfo::StaticRef { def_id, is_thread_local } = **info
            {
                if is_thread_local {
                    state.ptr_origin[local] = PointerOrigin::Tls;
                } else {
                    state.global_static_locals.insert(local);
                    if tcx.is_mutable_static(def_id) {
                        state.global_mut_static_locals.insert(local);
                        state.ptr_origin[local] = PointerOrigin::UnknownRaw;
                    }
                }
            }
        }

        for (idx, local) in body.args_iter().enumerate() {
            let ty = body.local_decls[local].ty;
            state.ptr_origin[local] = if !is_rustic_abi && matches!(ty.kind(), ty::RawPtr(..)) {
                PointerOrigin::UnknownRaw
            } else {
                PointerOrigin::SafePrivate
            };
            state.arg_derived.insert(local);
            if !matches!(ty.kind(), ty::Ref(..)) && !state.local_is_guard_free(tcx, env, body, local) {
                state.guard_owned.insert(local);
            }
            if ty_is_std_thread_id(tcx, ty) {
                state.thread_id.insert(local);
            }
            if matches!(ty.kind(), ty::Ref(..) | ty::RawPtr(..)) {
                state.arg_ref_locals.insert(local);
            }
            if idx < 64 {
                state.arg_dep_masks[local] = 1u64 << idx;
            }
        }
        state
    }

    #[inline]
    pub(crate) fn local_is_guard_free<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        env: TypingEnv<'tcx>,
        body: &Body<'tcx>,
        local: Local,
    ) -> bool {
        let flags = self.local_ty_flags[local].get();
        if flags & FLAG_GUARD_FREE_KNOWN != 0 {
            return flags & FLAG_GUARD_FREE_VAL != 0;
        }
        let val = body.local_decls[local].ty.is_preempt_guard_free(tcx, env);
        self.local_ty_flags[local]
            .set(flags | FLAG_GUARD_FREE_KNOWN | if val { FLAG_GUARD_FREE_VAL } else { 0 });
        val
    }

    #[inline]
    pub(crate) fn local_is_preempt_value<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        env: TypingEnv<'tcx>,
        body: &Body<'tcx>,
        local: Local,
    ) -> bool {
        let flags = self.local_ty_flags[local].get();
        if flags & FLAG_PREEMPT_VALUE_KNOWN != 0 {
            return flags & FLAG_PREEMPT_VALUE_VAL != 0;
        }
        let val = body.local_decls[local].ty.is_preempt_value(tcx, env);
        self.local_ty_flags[local]
            .set(flags | FLAG_PREEMPT_VALUE_KNOWN | if val { FLAG_PREEMPT_VALUE_VAL } else { 0 });
        val
    }

    #[inline]
    pub(crate) fn local_needs_drop<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        env: TypingEnv<'tcx>,
        body: &Body<'tcx>,
        local: Local,
    ) -> bool {
        let flags = self.local_ty_flags[local].get();
        if flags & FLAG_NEEDS_DROP_KNOWN != 0 {
            return flags & FLAG_NEEDS_DROP_VAL != 0;
        }
        let val = body.local_decls[local].ty.needs_drop(tcx, env);
        self.local_ty_flags[local]
            .set(flags | FLAG_NEEDS_DROP_KNOWN | if val { FLAG_NEEDS_DROP_VAL } else { 0 });
        val
    }

    pub(crate) fn place_has_guard<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        env: TypingEnv<'tcx>,
        body: &Body<'tcx>,
        place: Place<'tcx>,
    ) -> bool {
        if !self.guard_owned.contains(place.local) {
            return false;
        }
        if !place.projection.is_empty() {
            let projected_ty = place.ty(body, tcx).ty;
            if projected_ty.is_preempt_guard_free(tcx, env) {
                let has_deref = place.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref));
                let is_guard_arg = place.local.index() >= 1
                    && place.local.index() <= body.arg_count
                    && !self.local_is_guard_free(tcx, env, body, place.local);
                if has_deref || is_guard_arg {
                    return false;
                }
            }
        }
        true
    }

    pub(crate) fn operand_has_guard<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        env: TypingEnv<'tcx>,
        body: &Body<'tcx>,
        op: &Operand<'tcx>,
    ) -> bool {
        match op {
            Operand::Copy(place) | Operand::Move(place) => {
                self.place_has_guard(tcx, env, body, *place)
            }
            Operand::Constant(_) => {
                let ty = op.ty(&body.local_decls, tcx);
                !ty.is_preempt_guard_free(tcx, env) && ty.needs_drop(tcx, env)
            }
            Operand::RuntimeChecks(_) => false,
        }
    }

    pub(crate) fn place_origin(&self, place: Place<'_>) -> PointerOrigin {
        self.ptr_origin[place.local]
    }

    pub(crate) fn operand_origin<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        env: TypingEnv<'tcx>,
        op: &Operand<'tcx>,
    ) -> PointerOrigin {
        if let Operand::Constant(constant) = op {
            if constant_is_mutable_global_static(tcx, env, constant) {
                return PointerOrigin::UnknownRaw;
            }
            if constant_is_thread_local_static(tcx, env, constant) {
                return PointerOrigin::Tls;
            }
        }
        op.place().map_or(PointerOrigin::SafePrivate, |place| self.place_origin(place))
    }

    pub(crate) fn operand_origin_deref(&self, op: &Operand<'_>) -> PointerOrigin {
        let Some(place) = op.place() else {
            return PointerOrigin::SafePrivate;
        };
        let base = self.ptr_origin[place.local];
        self.mut_ref_target[place.local]
            .map_or(base, |target| base.max(self.ptr_origin[target]))
    }

    pub(crate) fn local_holds_obligation(&self, local: Local) -> bool {
        self.guard_owned.contains(local) || self.ptr_origin[local] == PointerOrigin::Tls
    }

    pub(crate) fn operand_holds_obligation<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        env: TypingEnv<'tcx>,
        body: &Body<'tcx>,
        op: &Operand<'tcx>,
    ) -> bool {
        self.operand_origin(tcx, env, op) == PointerOrigin::Tls
            || self.operand_has_guard(tcx, env, body, op)
    }

    pub(crate) fn rvalue_origin<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        env: TypingEnv<'tcx>,
        body: &Body<'tcx>,
        value: &Rvalue<'tcx>,
    ) -> PointerOrigin {
        match value {
            Rvalue::Use(operand, _) => self.operand_origin(tcx, env, operand),
            Rvalue::Cast(kind, operand, dst) => match kind {
                CastKind::PointerCoercion(..)
                | CastKind::PtrToPtr
                | CastKind::PointerExposeProvenance
                | CastKind::FnPtrToPtr
                | CastKind::BoxDerefTransmute => self.operand_origin(tcx, env, operand),
                CastKind::Transmute => {
                    let origin = self.operand_origin(tcx, env, operand);
                    let src = operand.ty(&body.local_decls, tcx);
                    let src_is_pointer_like = ptr_like_pointee(tcx, src, 0).is_some()
                        || matches!(src.kind(), ty::FnPtr(..));
                    if ty_contains_fn_ptr(*dst) && !src_is_pointer_like {
                        origin.max(PointerOrigin::UnknownRaw)
                    } else {
                        origin
                    }
                }
                CastKind::PointerWithExposedProvenance => {
                    let small_integer = matches!(
                        operand,
                        Operand::Constant(constant)
                            if matches!(
                                constant.const_,
                                Const::Val(
                                    ConstValue::Scalar(interpret::Scalar::Int(int)),
                                    _
                                ) if int.to_bits_unchecked() <= 4096
                            )
                    );
                    if small_integer && !ty_contains_fn_ptr(*dst) {
                        self.operand_origin(tcx, env, operand)
                    } else {
                        self.operand_origin(tcx, env, operand).max(PointerOrigin::UnknownRaw)
                    }
                }
                _ => PointerOrigin::SafePrivate,
            },
            Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place) => {
                let base = self.place_origin(*place);
                if base >= PointerOrigin::UnknownRaw {
                    return base;
                }
                if matches!(value, Rvalue::RawPtr(..))
                    && self.global_static_locals.contains(place.local)
                    && !place.ty(body, tcx).ty.peel_refs().is_freeze(tcx, env)
                {
                    PointerOrigin::UnknownRaw
                } else {
                    PointerOrigin::SafePrivate
                }
            }
            Rvalue::Reborrow(_, _, place) | Rvalue::CopyForDeref(place) => {
                self.place_origin(*place)
            }
            Rvalue::ThreadLocalRef(_) => PointerOrigin::Tls,
            Rvalue::Repeat(operand, _) | Rvalue::WrapUnsafeBinder(operand, _) => {
                self.operand_origin(tcx, env, operand)
            }
            Rvalue::Aggregate(_, operands) => operands.iter().fold(
                PointerOrigin::SafePrivate,
                |origin, operand| origin.max(self.operand_origin(tcx, env, operand)),
            ),
            Rvalue::BinaryOp(_, operands) => self
                .operand_origin(tcx, env, &operands.0)
                .max(self.operand_origin(tcx, env, &operands.1)),
            _ => PointerOrigin::SafePrivate,
        }
    }

    pub(crate) fn rvalue_transfers_guard<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        env: TypingEnv<'tcx>,
        body: &Body<'tcx>,
        value: &Rvalue<'tcx>,
    ) -> bool {
        let operand_transfers = |operand: &Operand<'tcx>| {
            self.operand_has_guard(tcx, env, body, operand)
        };
        match value {
            Rvalue::Use(operand, _)
            | Rvalue::Cast(_, operand, _)
            | Rvalue::Repeat(operand, _)
            | Rvalue::WrapUnsafeBinder(operand, _) => operand_transfers(operand),
            Rvalue::Aggregate(_, operands) => operands.iter().any(operand_transfers),
            Rvalue::Ref(_, _, place)
            | Rvalue::RawPtr(_, place)
            | Rvalue::Reborrow(_, _, place)
            | Rvalue::CopyForDeref(place) => self.place_has_guard(tcx, env, body, *place),
            _ => false,
        }
    }

    pub(crate) fn place_has_raw_deref<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        body: &Body<'tcx>,
        place: Place<'tcx>,
    ) -> bool {
        place.projection.iter().enumerate().any(|(index, elem)| {
            matches!(elem, ProjectionElem::Deref)
                && matches!(
                    Place::ty_from(place.local, &place.projection[..index], &body.local_decls, tcx)
                        .ty.kind(),
                    ty::RawPtr(..)
                )
        })
    }

    pub(crate) fn rvalue_has_raw_deref<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        body: &Body<'tcx>,
        value: &Rvalue<'tcx>,
    ) -> bool {
        struct DerefScan<'a, 'tcx> {
            tcx: TyCtxt<'tcx>,
            body: &'a Body<'tcx>,
            skip_last_deref: bool,
            raw_deref: bool,
        }
        impl<'tcx> Visitor<'tcx> for DerefScan<'_, 'tcx> {
            fn visit_place(
                &mut self,
                place: &Place<'tcx>,
                context: PlaceContext,
                location: Location,
            ) {
                let last_deref = if self.skip_last_deref {
                    place.projection.iter().rposition(|elem| matches!(elem, ProjectionElem::Deref))
                } else {
                    None
                };
                for (index, elem) in place.projection.iter().enumerate() {
                    if !matches!(elem, ProjectionElem::Deref) {
                        continue;
                    }
                    if last_deref == Some(index) {
                        continue;
                    }
                    if matches!(
                        Place::ty_from(
                            place.local,
                            &place.projection[..index],
                            &self.body.local_decls,
                            self.tcx,
                        )
                        .ty
                        .kind(),
                        ty::RawPtr(..)
                    ) {
                        self.raw_deref = true;
                    }
                }
                self.super_place(place, context, location);
            }
        }

        let mut scan = DerefScan {
            tcx,
            body,
            skip_last_deref: matches!(value, Rvalue::RawPtr(..)),
            raw_deref: false,
        };
        scan.visit_rvalue(value, Location { block: START_BLOCK, statement_index: 0 });
        scan.raw_deref
    }

    pub(crate) fn rvalue_has_tainted_deref<'tcx>(
        &self,
        _body: &Body<'tcx>,
        value: &Rvalue<'tcx>,
    ) -> bool {
        struct DerefScan<'a> {
            state: &'a AbstractState,
            skip_last_deref: bool,
            tainted_deref: bool,
        }
        impl<'tcx> Visitor<'tcx> for DerefScan<'_> {
            fn visit_place(
                &mut self,
                place: &Place<'tcx>,
                context: PlaceContext,
                location: Location,
            ) {
                let last_deref = if self.skip_last_deref {
                    place.projection.iter().rposition(|elem| matches!(elem, ProjectionElem::Deref))
                } else {
                    None
                };
                for (index, elem) in place.projection.iter().enumerate() {
                    if !matches!(elem, ProjectionElem::Deref) {
                        continue;
                    }
                    if last_deref == Some(index) {
                        continue;
                    }
                    if self.state.ptr_origin[place.local] >= PointerOrigin::UnknownRaw
                        || self.state.guard_owned.contains(place.local)
                    {
                        self.tainted_deref = true;
                    }
                }
                self.super_place(place, context, location);
            }
        }

        let mut scan = DerefScan {
            state: self,
            skip_last_deref: matches!(value, Rvalue::RawPtr(..)),
            tainted_deref: false,
        };
        scan.visit_rvalue(value, Location { block: START_BLOCK, statement_index: 0 });
        scan.tainted_deref
    }

    pub(crate) fn taint_target_with_guard(&mut self, local: Local) -> bool {
        let mut changed = self.guard_owned.insert(local);
        if let Some(target) = self.mut_ref_target[local] {
            changed |= self.guard_owned.insert(target);
        }
        for upvar in self.closure_upvars[local].iter().copied() {
            changed |= self.guard_owned.insert(upvar);
        }
        changed
    }
}

pub(crate) fn ty_is_std_thread_id<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    match ty.kind() {
        ty::Adt(adt, _) => {
            tcx.crate_name(adt.did().krate) == sym::std
                && tcx.opt_item_name(adt.did()).is_some_and(|name| name.as_str() == "ThreadId")
        }
        ty::Ref(_, inner, _) => ty_is_std_thread_id(tcx, inner),
        _ => false,
    }
}

pub(crate) fn def_id_is_ptr_addr(tcx: TyCtxt<'_>, def_id: rustc_hir::def_id::DefId) -> bool {
    tcx.crate_name(def_id.krate) == sym::core
        && tcx.opt_item_name(def_id).is_some_and(|name| name.as_str() == "addr")
}

pub(crate) fn ty_owns_dyn<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
) -> bool {
    let mut pending = vec![ty];
    let mut seen = FxHashSet::default();
    let mut steps = 0usize;
    while let Some(cur) = pending.pop() {
        if !seen.insert(cur) {
            continue;
        }
        steps += 1;
        if steps > 128 {
            return false;
        }
        match cur.kind() {
            ty::Dynamic(..) if !ty_is_send(tcx, env, cur) => return true,
            ty::Dynamic(..) => {}
            ty::Ref(..) | ty::RawPtr(..) => {}
            ty::Array(inner, _) | ty::Slice(inner) | ty::Pat(inner, _) => pending.push(inner),
            ty::Tuple(elems) => pending.extend(elems.iter()),
            ty::Adt(adt, args) => {
                if adt.is_phantom_data() {
                    continue;
                }
                if adt.is_box()
                    || tcx.is_diagnostic_item(sym::Vec, adt.did())
                    || tcx.is_diagnostic_item(sym::Rc, adt.did())
                    || tcx.is_diagnostic_item(sym::Arc, adt.did())
                {
                    if let Some(elem) = args.types().next() {
                        pending.push(elem);
                    }
                    continue;
                }
                for field in adt.all_fields() {
                    if let Ok(field_ty) =
                        tcx.try_normalize_erasing_regions(env, field.ty(tcx, args))
                    {
                        pending.push(field_ty);
                    }
                }
            }
            _ => {}
        }
    }
    false
}

#[inline]
pub(crate) fn ty_contains_fn_ptr<'tcx>(ty: Ty<'tcx>) -> bool {
    fn walk<'tcx>(ty: Ty<'tcx>, budget: &mut usize) -> bool {
        match ty.kind() {
            ty::Bool
            | ty::Char
            | ty::Int(_)
            | ty::Uint(_)
            | ty::Float(_)
            | ty::Str
            | ty::Never
            | ty::FnDef(..)
            | ty::Foreign(_)
            | ty::Param(_)
            | ty::Error(_) => false,
            ty::FnPtr(..) => true,
            ty::Ref(_, inner, _)
            | ty::RawPtr(inner, _)
            | ty::Slice(inner)
            | ty::Array(inner, _)
            | ty::Pat(inner, _) => {
                if *budget == 0 {
                    return false;
                }
                *budget -= 1;
                walk(inner, budget)
            }
            ty::Tuple(elems) => {
                for elem in elems.iter() {
                    if *budget == 0 {
                        return false;
                    }
                    *budget -= 1;
                    if walk(elem, budget) {
                        return true;
                    }
                }
                false
            }
            ty::Adt(_, args) => {
                for elem in args.types() {
                    if *budget == 0 {
                        return false;
                    }
                    *budget -= 1;
                    if walk(elem, budget) {
                        return true;
                    }
                }
                false
            }
            _ => false,
        }
    }
    let mut budget = 64usize;
    walk(ty, &mut budget)
}

pub(crate) fn ty_can_carry_unknown_raw<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
) -> bool {
    matches!(ty.kind(), ty::Ref(..) | ty::RawPtr(..))
        || ty_contains_fn_ptr(ty)
        || !ty_is_send(tcx, env, ty)
}

pub(crate) fn ty_contains_non_send_shared_ref<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
) -> bool {
    let mut pending = vec![ty];
    let mut seen = FxHashSet::default();
    let mut steps = 0usize;
    while let Some(cur) = pending.pop() {
        if !seen.insert(cur) {
            continue;
        }
        steps += 1;
        if steps > 128 {
            return false;
        }
        match cur.kind() {
            ty::Ref(_, _, ty::Mutability::Not) => {
                if !ty_is_send(tcx, env, cur) {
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
                    if let Ok(field_ty) =
                        tcx.try_normalize_erasing_regions(env, field.ty(tcx, args))
                    {
                        pending.push(field_ty);
                    }
                }
            }
            _ => {}
        }
    }
    false
}

pub(crate) fn ty_contains_ptr_or_ref<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
) -> bool {
    let mut pending = vec![ty];
    let mut seen = FxHashSet::default();
    let mut steps = 0usize;
    while let Some(cur) = pending.pop() {
        if !seen.insert(cur) {
            continue;
        }
        steps += 1;
        if steps > 128 {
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
                    || tcx.is_lang_item(adt.did(), rustc_attr_ir::LangItem::NonNull)
                {
                    return true;
                }
                for field in adt.all_fields() {
                    if let Ok(field_ty) =
                        tcx.try_normalize_erasing_regions(env, field.ty(tcx, args))
                    {
                        pending.push(field_ty);
                    }
                }
            }
            _ => {}
        }
    }
    false
}

pub(crate) fn ptr_like_pointee<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    depth: u8,
) -> Option<Ty<'tcx>> {
    if depth > 8 {
        return None;
    }
    let env = TypingEnv::fully_monomorphized();
    match ty.kind() {
        ty::RawPtr(pointee, _) | ty::Ref(_, pointee, _) => Some(pointee),
        ty::Pat(inner, _) => ptr_like_pointee(tcx, inner, depth + 1),
        ty::Adt(adt, args) if adt.is_struct() && adt.repr().transparent() => {
            let mut non_zst_field = None;
            for field in adt.non_enum_variant().fields.iter() {
                let field_ty = tcx.try_normalize_erasing_regions(env, field.ty(tcx, args)).ok()?;
                let is_zst = tcx
                    .layout_of(env.as_query_input(field_ty))
                    .is_ok_and(|layout| layout.is_1zst());
                if is_zst {
                    continue;
                }
                if non_zst_field.is_some() {
                    return None;
                }
                non_zst_field = Some(field_ty);
            }
            non_zst_field.and_then(|field_ty| ptr_like_pointee(tcx, field_ty, depth + 1))
        }
        _ => None,
    }
}

pub(crate) fn is_non_escaping_null_or_align_check(
    body: &Body<'_>,
    bb: BasicBlock,
    stmt_idx: usize,
    dst: Place<'_>,
) -> bool {
    if !dst.projection.is_empty() || dst.local == RETURN_PLACE {
        return false;
    }
    let block = &body.basic_blocks[bb];
    let mut checked_locals = DenseBitSet::new_empty(body.local_decls.len());
    checked_locals.insert(dst.local);
    let mut rem_locals = DenseBitSet::new_empty(body.local_decls.len());
    let mut reads = DenseBitSet::new_empty(body.local_decls.len());

    for statement in &block.statements[stmt_idx + 1..] {
        match &statement.kind {
            StatementKind::StorageDead(local) => {
                checked_locals.remove(*local);
                rem_locals.remove(*local);
            }
            StatementKind::StorageLive(_) | StatementKind::Nop | StatementKind::FakeRead(..) => {}
            StatementKind::Assign(assign) => {
                let (lhs, rvalue) = &**assign;
                reads.clear();
                if !lhs.projection.is_empty() {
                    record_place_reads(lhs, &mut reads, true);
                }
                record_rvalue_reads(rvalue, &mut reads);
                let uses_addr = reads.contains(dst.local);
                let uses_rem = rem_locals.iter().any(|local| reads.contains(local));
                if !uses_addr && !uses_rem {
                    continue;
                }
                if !lhs.projection.is_empty() {
                    return false;
                }
                match rvalue {
                    Rvalue::BinaryOp(BinOp::Eq | BinOp::Ne, ops) => {
                        let (a, b) = (&ops.0, &ops.1);
                        let a_is_tracked = a.place().is_some_and(|place| {
                            place.projection.is_empty()
                                && (place.local == dst.local || rem_locals.contains(place.local))
                        });
                        let b_is_tracked = b.place().is_some_and(|place| {
                            place.projection.is_empty()
                                && (place.local == dst.local || rem_locals.contains(place.local))
                        });
                        if !((a_is_tracked && operand_is_zero_int(b))
                            || (b_is_tracked && operand_is_zero_int(a)))
                        {
                            return false;
                        }
                    }
                    Rvalue::BinaryOp(BinOp::BitAnd, _) if uses_addr && !uses_rem => {
                        if lhs.local == RETURN_PLACE {
                            return false;
                        }
                        rem_locals.insert(lhs.local);
                        checked_locals.insert(lhs.local);
                    }
                    _ => return false,
                }
            }
            _ => return false,
        }
    }

    let term = &block.terminator.kind;
    reads.clear();
    match term {
        TerminatorKind::SwitchInt { discr, targets } => {
            record_operand_reads(discr, &mut reads);
            if reads.contains(dst.local) || rem_locals.iter().any(|local| reads.contains(local)) {
                if !targets.iter().all(|(val, _)| val == 0) {
                    return false;
                }
            }
        }
        TerminatorKind::Assert { cond, msg, .. } => {
            record_operand_reads(cond, &mut reads);
            if reads.contains(dst.local) || rem_locals.iter().any(|local| reads.contains(local)) {
                return false;
            }
            let is_ptr_ub_assert = matches!(
                **msg,
                AssertKind::MisalignedPointerDereference { .. }
                    | AssertKind::NullPointerDereference
                    | AssertKind::NullReferenceConstructed
            );
            if !is_ptr_ub_assert {
                let mut all_term_reads = DenseBitSet::new_empty(body.local_decls.len());
                transfer_block_liveness_backward(
                    &BasicBlockData::new(block.terminator.clone(), block.is_cleanup),
                    &mut all_term_reads,
                );
                if all_term_reads.contains(dst.local)
                    || rem_locals.iter().any(|local| all_term_reads.contains(local))
                {
                    return false;
                }
            }
        }
        _ => {
            let mut all_term_reads = DenseBitSet::new_empty(body.local_decls.len());
            transfer_block_liveness_backward(
                &BasicBlockData::new(block.terminator.clone(), block.is_cleanup),
                &mut all_term_reads,
            );
            if all_term_reads.contains(dst.local)
                || rem_locals.iter().any(|local| all_term_reads.contains(local))
            {
                return false;
            }
        }
    }

    let mut other_reads = DenseBitSet::new_empty(body.local_decls.len());
    for (other_bb, other_block) in body.basic_blocks.iter_enumerated() {
        if other_bb == bb {
            continue;
        }
        other_reads.clear();
        transfer_block_liveness_backward(other_block, &mut other_reads);
        if other_reads.contains(dst.local)
            || rem_locals.iter().any(|local| other_reads.contains(local))
        {
            return false;
        }
    }
    true
}

fn operand_is_zero_int(op: &Operand<'_>) -> bool {
    let Operand::Constant(constant) = op else {
        return false;
    };
    constant.const_.try_to_scalar_int().is_some_and(|scalar| scalar.is_null())
}

pub(crate) fn record_place_reads(
    place: &Place<'_>,
    live: &mut DenseBitSet<Local>,
    include_base: bool,
) {
    if include_base {
        live.insert(place.local);
    }
    for elem in place.projection {
        if let ProjectionElem::Index(index_local) = elem {
            live.insert(index_local);
        }
    }
}

pub(crate) fn record_operand_reads(operand: &Operand<'_>, live: &mut DenseBitSet<Local>) {
    if let Some(place) = operand.place() {
        record_place_reads(&place, live, true);
    }
}

fn record_rvalue_reads(rvalue: &Rvalue<'_>, live: &mut DenseBitSet<Local>) {
    match rvalue {
        Rvalue::Use(op, _)
        | Rvalue::Repeat(op, _)
        | Rvalue::Cast(_, op, _)
        | Rvalue::UnaryOp(_, op)
        | Rvalue::WrapUnsafeBinder(op, _) => record_operand_reads(op, live),
        Rvalue::BinaryOp(_, ops) => {
            record_operand_reads(&ops.0, live);
            record_operand_reads(&ops.1, live);
        }
        Rvalue::Aggregate(_, ops) => {
            for op in ops {
                record_operand_reads(op, live);
            }
        }
        Rvalue::Ref(_, _, place)
        | Rvalue::RawPtr(_, place)
        | Rvalue::Reborrow(_, _, place)
        | Rvalue::CopyForDeref(place)
        | Rvalue::Discriminant(place) => record_place_reads(place, live, true),
        Rvalue::ThreadLocalRef(_) => {}
    }
}

pub(crate) fn transfer_block_liveness_backward(
    block: &BasicBlockData<'_>,
    live: &mut DenseBitSet<Local>,
) {
    match &block.terminator.kind {
        TerminatorKind::Call { func, args, destination, .. } => {
            if destination.projection.is_empty() {
                live.remove(destination.local);
            } else {
                record_place_reads(destination, live, true);
            }
            record_operand_reads(func, live);
            for arg in args {
                record_operand_reads(&arg.node, live);
            }
        }
        TerminatorKind::TailCall { func, args, .. } => {
            record_operand_reads(func, live);
            for arg in args {
                record_operand_reads(&arg.node, live);
            }
        }
        TerminatorKind::Drop { place, .. } => record_place_reads(place, live, true),
        TerminatorKind::SwitchInt { discr, .. } => record_operand_reads(discr, live),
        TerminatorKind::Assert { cond, msg, .. } => {
            record_operand_reads(cond, live);
            match &**msg {
                AssertKind::BoundsCheck { len, index } => {
                    record_operand_reads(len, live);
                    record_operand_reads(index, live);
                }
                AssertKind::Overflow(_, left, right) => {
                    record_operand_reads(left, live);
                    record_operand_reads(right, live);
                }
                AssertKind::OverflowNeg(op)
                | AssertKind::DivisionByZero(op)
                | AssertKind::RemainderByZero(op)
                | AssertKind::InvalidEnumConstruction(op) => record_operand_reads(op, live),
                AssertKind::MisalignedPointerDereference { required, found } => {
                    record_operand_reads(required, live);
                    record_operand_reads(found, live);
                }
                AssertKind::ResumedAfterReturn(_)
                | AssertKind::ResumedAfterPanic(_)
                | AssertKind::ResumedAfterDrop(_)
                | AssertKind::NullPointerDereference
                | AssertKind::NullReferenceConstructed => {}
            }
        }
        TerminatorKind::InlineAsm { operands, .. } => {
            for operand in operands {
                match operand {
                    InlineAsmOperand::In { value, .. } => record_operand_reads(value, live),
                    InlineAsmOperand::Out { place: Some(place), .. } => {
                        if place.projection.is_empty() {
                            live.remove(place.local);
                        } else {
                            record_place_reads(place, live, true);
                        }
                    }
                    InlineAsmOperand::InOut { in_value, out_place, .. } => {
                        if let Some(place) = out_place {
                            if place.projection.is_empty() {
                                live.remove(place.local);
                            } else {
                                record_place_reads(place, live, true);
                            }
                        }
                        record_operand_reads(in_value, live);
                    }
                    _ => {}
                }
            }
        }
        TerminatorKind::Return => {
            live.insert(RETURN_PLACE);
        }
        TerminatorKind::Yield { value, resume_arg, .. } => {
            if resume_arg.projection.is_empty() {
                live.remove(resume_arg.local);
            } else {
                record_place_reads(resume_arg, live, true);
            }
            record_operand_reads(value, live);
        }
        _ => {}
    }
    for statement in block.statements.iter().rev() {
        match &statement.kind {
            StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                live.remove(*local);
            }
            StatementKind::Assign(assign) => {
                let (lhs, rvalue) = &**assign;
                if lhs.projection.is_empty() {
                    live.remove(lhs.local);
                } else {
                    record_place_reads(lhs, live, true);
                }
                record_rvalue_reads(rvalue, live);
            }
            StatementKind::SetDiscriminant { place, .. } => {
                record_place_reads(place, live, !place.projection.is_empty());
            }
            StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(cno)) => {
                record_operand_reads(&cno.src, live);
                record_operand_reads(&cno.dst, live);
            }
            StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(op)) => {
                record_operand_reads(op, live);
            }
            _ => {}
        }
    }
}

pub(crate) fn rvalue_arg_dep_mask(rvalue: &Rvalue<'_>, masks: &IndexVec<Local, u64>) -> u64 {
    let op_mask = |op: &Operand<'_>| op.place().map_or(0, |place| masks[place.local]);
    match rvalue {
        Rvalue::Use(op, _)
        | Rvalue::Cast(_, op, _)
        | Rvalue::UnaryOp(_, op)
        | Rvalue::Repeat(op, _)
        | Rvalue::WrapUnsafeBinder(op, _) => op_mask(op),
        Rvalue::Ref(_, _, place)
        | Rvalue::RawPtr(_, place)
        | Rvalue::Reborrow(_, _, place)
        | Rvalue::CopyForDeref(place) => masks[place.local],
        Rvalue::BinaryOp(_, ops) => op_mask(&ops.0) | op_mask(&ops.1),
        Rvalue::Aggregate(_, ops) => ops.iter().fold(0, |acc, op| acc | op_mask(op)),
        _ => 0,
    }
}

pub(crate) fn rvalue_uses_any(rvalue: &Rvalue<'_>, set: &DenseBitSet<Local>) -> bool {
    let op_in = |op: &Operand<'_>| op.place().is_some_and(|place| set.contains(place.local));
    match rvalue {
        Rvalue::Use(op, _)
        | Rvalue::Cast(_, op, _)
        | Rvalue::UnaryOp(_, op)
        | Rvalue::Repeat(op, _)
        | Rvalue::WrapUnsafeBinder(op, _) => op_in(op),
        Rvalue::Ref(_, _, place)
        | Rvalue::RawPtr(_, place)
        | Rvalue::Reborrow(_, _, place)
        | Rvalue::CopyForDeref(place) => set.contains(place.local),
        Rvalue::BinaryOp(_, ops) => op_in(&ops.0) || op_in(&ops.1),
        Rvalue::Aggregate(_, ops) => ops.iter().any(op_in),
        _ => false,
    }
}

pub(crate) fn operand_is_global_static<'tcx>(
    tcx: TyCtxt<'tcx>,
    operand: &Operand<'tcx>,
    global_static_locals: &DenseBitSet<Local>,
) -> bool {
    match operand {
        Operand::Copy(place) | Operand::Move(place) => global_static_locals.contains(place.local),
        Operand::Constant(constant) => constant_global_static_def_id(tcx, constant)
            .is_some_and(|def_id| !tcx.is_thread_local_static(def_id)),
        Operand::RuntimeChecks(_) => false,
    }
}

pub(crate) fn constant_global_static_target<'tcx>(
    tcx: TyCtxt<'tcx>,
    constant: &ConstOperand<'tcx>,
) -> Option<(rustc_hir::def_id::DefId, u64)> {
    let Const::Val(ConstValue::Scalar(interpret::Scalar::Ptr(ptr, _)), _) = constant.const_ else {
        return None;
    };
    match tcx.global_alloc(ptr.provenance.alloc_id()) {
        interpret::GlobalAlloc::Static(def_id) => Some((def_id, ptr.into_raw_parts().1.bytes())),
        _ => None,
    }
}

fn constant_global_static_def_id<'tcx>(
    tcx: TyCtxt<'tcx>,
    constant: &ConstOperand<'tcx>,
) -> Option<rustc_hir::def_id::DefId> {
    constant_global_static_target(tcx, constant).map(|(def_id, _)| def_id)
}

pub(crate) fn constant_is_mutable_global_static<'tcx>(
    tcx: TyCtxt<'tcx>,
    _env: TypingEnv<'tcx>,
    constant: &ConstOperand<'tcx>,
) -> bool {
    constant_global_static_def_id(tcx, constant)
        .is_some_and(|def_id| !tcx.is_thread_local_static(def_id) && tcx.is_mutable_static(def_id))
}

pub(crate) fn constant_is_thread_local_static<'tcx>(
    tcx: TyCtxt<'tcx>,
    _env: TypingEnv<'tcx>,
    constant: &ConstOperand<'tcx>,
) -> bool {
    constant_global_static_def_id(tcx, constant)
        .is_some_and(|def_id| tcx.is_thread_local_static(def_id))
}

pub(crate) fn rvalue_is_mutable_global_static<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    rvalue: &Rvalue<'tcx>,
    global_mut_static_locals: &DenseBitSet<Local>,
) -> bool {
    let operand_is_mutable_static = |operand: &Operand<'tcx>| match operand {
        Operand::Copy(place) | Operand::Move(place) => {
            global_mut_static_locals.contains(place.local)
        }
        Operand::Constant(constant) => constant_is_mutable_global_static(tcx, env, constant),
        Operand::RuntimeChecks(_) => false,
    };
    match rvalue {
        Rvalue::Use(operand, _) | Rvalue::Cast(_, operand, _) => {
            operand_is_mutable_static(operand)
        }
        Rvalue::Ref(_, _, place)
        | Rvalue::RawPtr(_, place)
        | Rvalue::Reborrow(_, _, place)
        | Rvalue::CopyForDeref(place) => global_mut_static_locals.contains(place.local),
        _ => false,
    }
}

pub(crate) fn rvalue_is_global_static<'tcx>(
    tcx: TyCtxt<'tcx>,
    rvalue: &Rvalue<'tcx>,
    global_static_locals: &DenseBitSet<Local>,
) -> bool {
    match rvalue {
        Rvalue::Use(op, _) | Rvalue::Cast(_, op, _) => {
            operand_is_global_static(tcx, op, global_static_locals)
        }
        Rvalue::Ref(_, _, place)
        | Rvalue::RawPtr(_, place)
        | Rvalue::Reborrow(_, _, place)
        | Rvalue::CopyForDeref(place) => global_static_locals.contains(place.local),
        _ => false,
    }
}

pub(crate) fn def_id_is_provenance_preserving<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    func: &Operand<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
    output: Ty<'tcx>,
    state: &AbstractState,
) -> bool {
    let ty::FnDef(def_id, _) = func.ty(&body.local_decls, tcx).kind() else {
        return false;
    };
    let Some(name) = tcx.opt_item_name(def_id) else { return false };
    let private_args = args
        .iter()
        .all(|arg| {
            state.operand_origin(tcx, TypingEnv::fully_monomorphized(), &arg.node)
                == PointerOrigin::SafePrivate
        });
    let pointer_method = matches!(
        name.as_str(),
        "as_ptr"
            | "as_mut_ptr"
            | "add"
            | "sub"
            | "offset"
            | "byte_add"
            | "byte_sub"
            | "byte_offset"
            | "wrapping_add"
            | "wrapping_sub"
            | "wrapping_offset"
            | "wrapping_byte_add"
            | "wrapping_byte_sub"
            | "wrapping_byte_offset"
            | "cast"
            | "cast_const"
            | "cast_mut"
    );
    let is_pointer_type = |ty: Ty<'tcx>| match ty.kind() {
        ty::RawPtr(..) => true,
        ty::Ref(_, pointee, _) => matches!(pointee.kind(), ty::Slice(..) | ty::RawPtr(..)),
        _ => false,
    };
    if tcx.crate_name(def_id.krate) == sym::core
        && pointer_method
        && !args.is_empty()
        && is_pointer_type(args[0].node.ty(&body.local_decls, tcx))
        && is_pointer_type(output)
        && private_args
    {
        return true;
    }
    matches!(tcx.crate_name(def_id.krate), sym::alloc | sym::std)
        && matches!(name.as_str(), "new" | "with_capacity")
        && output.is_preempt_value(tcx, TypingEnv::fully_monomorphized())
        && private_args
}

pub(crate) fn compute_preempt_ty_is_send<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    match ty.kind() {
        ty::Int(_)
        | ty::Uint(_)
        | ty::Float(_)
        | ty::Bool
        | ty::Char
        | ty::Str
        | ty::Never
        | ty::FnDef(..)
        | ty::FnPtr(..) => return true,
        ty::RawPtr(..) => return false,
        _ => {}
    }
    let Some(send_trait) = tcx.lang_items().send_trait() else {
        return false;
    };
    let env = TypingEnv::fully_monomorphized();
    let (infcx, param_env) = tcx.infer_ctxt().ignoring_regions().build_with_typing_env(env);
    traits::type_known_to_meet_bound_modulo_regions(&infcx, param_env, ty, send_trait)
}

pub(crate) fn ty_is_send<'tcx>(tcx: TyCtxt<'tcx>, _env: TypingEnv<'tcx>, ty: Ty<'tcx>) -> bool {
    match ty.kind() {
        ty::Int(_)
        | ty::Uint(_)
        | ty::Float(_)
        | ty::Bool
        | ty::Char
        | ty::Str
        | ty::Never
        | ty::FnDef(..)
        | ty::FnPtr(..) => true,
        ty::RawPtr(..) => false,
        _ => tcx.preempt_ty_is_send(tcx.erase_and_anonymize_regions(ty)),
    }
}

#[cfg(test)]
mod tests {
    use super::PointerOrigin;

    #[test]
    fn pointer_origin_order_tracks_increasing_uncertainty() {
        assert!(PointerOrigin::SafePrivate < PointerOrigin::UnknownRaw);
        assert!(PointerOrigin::UnknownRaw < PointerOrigin::Tls);
        assert_eq!(PointerOrigin::Tls.max(PointerOrigin::SafePrivate), PointerOrigin::Tls);
    }
}

#[derive(Clone, Copy, Default)]
pub(crate) struct SyncTargetSet {
    items: [Option<SyncTarget>; 8],
    len: u8,
}

impl SyncTargetSet {
    pub(crate) fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = SyncTarget> + '_ {
        self.items[..usize::from(self.len)].iter().flatten().copied()
    }

    pub(crate) fn insert(&mut self, target: SyncTarget) -> bool {
        let len = usize::from(self.len);
        if len >= 8 {
            return false;
        }
        for slot in &self.items[..len] {
            if *slot == Some(target) {
                return false;
            }
        }
        self.items[len] = Some(target);
        self.len += 1;
        true
    }

    pub(crate) fn extend(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for target in other.iter() {
            changed |= self.insert(target);
        }
        changed
    }

    pub(crate) fn matches_any(&self, other: &Self) -> bool {
        for a in self.iter() {
            for b in other.iter() {
                if a.matches(b) {
                    return true;
                }
            }
        }
        false
    }
}

pub(crate) fn place_sync_targets(
    local_targets: &IndexVec<Local, SyncTargetSet>,
    place: Place<'_>,
    treat_local_as_base: bool,
) -> SyncTargetSet {
    let first_field = place.projection.iter().find_map(|elem| match elem {
        ProjectionElem::Field(field, _) => Some(field),
        _ => None,
    });
    let mut out = SyncTargetSet::default();
    let existing = local_targets[place.local];
    if !existing.is_empty() {
        for target in existing.iter() {
            out.insert(SyncTarget { base: target.base, field: target.field.or(first_field) });
        }
    } else if treat_local_as_base {
        out.insert(SyncTarget { base: SyncTargetBase::Local(place.local), field: first_field });
    }
    out
}

pub(crate) fn operand_sync_targets<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_targets: &IndexVec<Local, SyncTargetSet>,
    operand: &Operand<'tcx>,
) -> SyncTargetSet {
    match operand {
        Operand::Copy(place) | Operand::Move(place) => place_sync_targets(local_targets, *place, false),
        Operand::Constant(constant) => {
            let mut out = SyncTargetSet::default();
            if let Some((def_id, offset)) = constant_global_static_target(tcx, constant)
                && !tcx.is_thread_local_static(def_id)
            {
                out.insert(SyncTarget {
                    base: SyncTargetBase::Static(def_id, offset),
                    field: None,
                });
            }
            out
        }
        Operand::RuntimeChecks(_) => SyncTargetSet::default(),
    }
}
