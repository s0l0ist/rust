use std::cell::Cell;

use rustc_data_structures::fx::FxHashSet;
use rustc_index::IndexVec;
use rustc_index::bit_set::DenseBitSet;
use rustc_middle::middle::preempt::PreemptTyProps;
use rustc_middle::mir::visit::{PlaceContext, Visitor};
use rustc_middle::mir::*;
use rustc_middle::ty::{self, Instance, Ty, TyCtxt, TypingEnv};
use rustc_span::sym;
use super::sync_locks::{SyncTarget, SyncTargetBase};

const FLAG_GUARD_FREE_KNOWN: u8 = 1 << 0;
const FLAG_GUARD_FREE_VAL: u8 = 1 << 1;
const FLAG_PREEMPT_VALUE_KNOWN: u8 = 1 << 2;
const FLAG_PREEMPT_VALUE_VAL: u8 = 1 << 3;
const FLAG_NEEDS_DROP_KNOWN: u8 = 1 << 4;
const FLAG_NEEDS_DROP_VAL: u8 = 1 << 5;
const MAX_CONST_ALLOCATIONS: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum PointerOrigin {
    SafePrivate,
    UnknownRaw,
    Tls,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct SmallLocalSet {
    inline: [Option<Local>; 4],
    len: u8,
    overflow: Option<Box<DenseBitSet<Local>>>,
}

impl SmallLocalSet {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.len == 0 && self.overflow.is_none()
    }

    pub(crate) fn insert(&mut self, local: Local, domain_size: usize) -> bool {
        if let Some(overflow) = &mut self.overflow {
            return overflow.insert(local);
        }

        let len = usize::from(self.len);
        if self.inline[..len].contains(&Some(local)) {
            return false;
        }
        if len < self.inline.len() {
            self.inline[len] = Some(local);
            self.len += 1;
            return true;
        }

        let mut overflow = DenseBitSet::new_empty(domain_size);
        for existing in self.inline[..len].iter().flatten().copied() {
            overflow.insert(existing);
        }
        let inserted = overflow.insert(local);
        self.overflow = Some(Box::new(overflow));
        inserted
    }

    pub(crate) fn extend_from(&mut self, other: &Self, domain_size: usize) -> bool {
        let mut changed = false;
        other.for_each(|local| changed |= self.insert(local, domain_size));
        changed
    }

    pub(crate) fn for_each(&self, mut f: impl FnMut(Local)) {
        if let Some(overflow) = &self.overflow {
            for local in overflow.iter() {
                f(local);
            }
        } else {
            for local in self.inline[..usize::from(self.len)].iter().flatten().copied() {
                f(local);
            }
        }
    }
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
    pub(crate) tls_value_locals: DenseBitSet<Local>,
    pub(crate) mut_ref_targets: IndexVec<Local, SmallLocalSet>,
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
            tls_value_locals: DenseBitSet::new_empty(local_count),
            mut_ref_targets: IndexVec::from_elem_n(SmallLocalSet::new(), local_count),
            closure_upvars: IndexVec::from_elem_n(Vec::new(), local_count),
        };

        for (local, decl) in body.local_decls.iter_enumerated() {
            if let ClearCrossCrate::Set(info) = &decl.local_info
                && let LocalInfo::StaticRef { def_id, is_thread_local } = **info
            {
                if is_thread_local {
                    state.ptr_origin[local] = PointerOrigin::Tls;
                    state.tls_value_locals.insert(local);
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
                state.tls_value_locals.insert(local);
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
        self.mut_ref_targets[local]
            .for_each(|target| changed |= self.guard_owned.insert(target));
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

pub(crate) fn ty_is_mut_outparam_carrier<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    match ty.kind() {
        ty::Ref(_, _, ty::Mutability::Mut)
        | ty::RawPtr(..)
        | ty::Closure(..)
        | ty::Coroutine(..) => true,
        ty::Adt(adt, args) if tcx.is_lang_item(adt.did(), rustc_attr_ir::LangItem::Pin) => {
            args.types()
                .next()
                .is_some_and(|inner| ty_is_mut_outparam_carrier(tcx, inner))
        }
        _ => false,
    }
}

pub(crate) fn ty_is_tls_index_key<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
) -> bool {
    if ty.is_unit()
        || matches!(ty.kind(), ty::Bool | ty::Ref(..) | ty::RawPtr(..))
        || !tcx.type_is_copy_modulo_regions(env, ty)
    {
        return false;
    }
    ty_is_std_thread_id(tcx, ty) || ty.is_preempt_value(tcx, env)
}

pub(crate) fn def_id_is_ptr_addr(tcx: TyCtxt<'_>, def_id: rustc_hir::def_id::DefId) -> bool {
    tcx.crate_name(def_id.krate) == sym::core
        && tcx.opt_item_name(def_id).is_some_and(|name| name.as_str() == "addr")
}

pub(crate) fn ty_owns_dyn<'tcx>(
    tcx: TyCtxt<'tcx>,
    _env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
) -> bool {
    ty.preempt_ty_props(tcx).contains(PreemptTyProps::OWNS_DYN)
}

#[inline]
pub(crate) fn ty_contains_fn_ptr<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    ty.preempt_ty_props(tcx).contains(PreemptTyProps::CONTAINS_FN_PTR)
}

pub(crate) fn ty_can_carry_unknown_raw<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
) -> bool {
    matches!(ty.kind(), ty::Ref(..) | ty::RawPtr(..))
        || ty_contains_fn_ptr(tcx, ty)
        || !ty_is_send(tcx, env, ty)
}

pub(crate) fn ty_contains_non_send_shared_ref<'tcx>(
    tcx: TyCtxt<'tcx>,
    _env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
) -> bool {
    ty.preempt_ty_props(tcx).contains(PreemptTyProps::CONTAINS_NON_SEND_SHARED_REF)
}

pub(crate) fn ty_contains_ptr_or_ref<'tcx>(
    tcx: TyCtxt<'tcx>,
    _env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
) -> bool {
    ty.preempt_ty_props(tcx).contains(PreemptTyProps::CONTAINS_PTR_OR_REF)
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
                    InlineAsmOperand::Out { place: None, .. }
                    | InlineAsmOperand::Const { .. }
                    | InlineAsmOperand::SymFn { .. }
                    | InlineAsmOperand::SymStatic { .. }
                    | InlineAsmOperand::Label { .. } => {}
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
    let place_in = |place: &Place<'_>| {
        set.contains(place.local)
            || place.projection.iter().any(|elem| {
                matches!(elem, ProjectionElem::Index(index) if set.contains(index))
            })
    };
    let op_in = |op: &Operand<'_>| op.place().is_some_and(|place| place_in(&place));
    match rvalue {
        Rvalue::Use(op, _)
        | Rvalue::Cast(_, op, _)
        | Rvalue::UnaryOp(_, op)
        | Rvalue::Repeat(op, _)
        | Rvalue::WrapUnsafeBinder(op, _) => op_in(op),
        Rvalue::Ref(_, _, place)
        | Rvalue::RawPtr(_, place)
        | Rvalue::Reborrow(_, _, place)
        | Rvalue::CopyForDeref(place) => place_in(place),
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
        Operand::Constant(constant) => scan_const_alloc_flags(tcx, constant).has_global_static,
        Operand::RuntimeChecks(_) => false,
    }
}

#[derive(Default)]
struct ConstAllocFlags {
    has_global_static: bool,
    has_mutable_global_static: bool,
    has_thread_local_static: bool,
    truncated: bool,
}

fn scan_const_alloc_flags<'tcx>(
    tcx: TyCtxt<'tcx>,
    constant: &ConstOperand<'tcx>,
) -> ConstAllocFlags {
    fn visit_alloc<'tcx>(
        tcx: TyCtxt<'tcx>,
        alloc_id: interpret::AllocId,
        visited: &mut FxHashSet<interpret::AllocId>,
        flags: &mut ConstAllocFlags,
    ) {
        if flags.truncated || visited.contains(&alloc_id) {
            return;
        }
        if visited.len() >= MAX_CONST_ALLOCATIONS {
            flags.has_global_static = true;
            flags.has_mutable_global_static = true;
            flags.truncated = true;
            return;
        }
        visited.insert(alloc_id);

        match tcx.global_alloc(alloc_id) {
            interpret::GlobalAlloc::Static(def_id) => {
                if tcx.is_thread_local_static(def_id) {
                    flags.has_thread_local_static = true;
                } else {
                    flags.has_global_static = true;
                    if tcx.is_mutable_static(def_id) {
                        flags.has_mutable_global_static = true;
                    }
                }
            }
            interpret::GlobalAlloc::Memory(mem) => {
                for provenance in mem.inner().provenance().ptrs().values() {
                    visit_alloc(tcx, provenance.alloc_id(), visited, flags);
                }
            }
            interpret::GlobalAlloc::Function { .. }
            | interpret::GlobalAlloc::VTable(..)
            | interpret::GlobalAlloc::TypeId { .. } => {}
        }
    }

    let mut flags = ConstAllocFlags::default();
    let mut visited = FxHashSet::default();
    match constant.const_ {
        Const::Val(ConstValue::Scalar(interpret::Scalar::Ptr(ptr, _)), _) => {
            visit_alloc(tcx, ptr.provenance.alloc_id(), &mut visited, &mut flags);
        }
        Const::Val(ConstValue::Scalar(interpret::Scalar::Int { .. }), _)
        | Const::Val(ConstValue::ZeroSized, _) => {}
        Const::Val(ConstValue::Slice { alloc_id, .. }, _)
        | Const::Val(ConstValue::Indirect { alloc_id, .. }, _) => {
            visit_alloc(tcx, alloc_id, &mut visited, &mut flags);
        }
        Const::Unevaluated(uneval, _) => {
            if let Ok(val) = tcx.const_eval_resolve(
                TypingEnv::fully_monomorphized(),
                uneval,
                rustc_span::DUMMY_SP,
            ) {
                match val {
                    ConstValue::Scalar(interpret::Scalar::Ptr(ptr, _)) => {
                        visit_alloc(tcx, ptr.provenance.alloc_id(), &mut visited, &mut flags);
                    }
                    ConstValue::Scalar(interpret::Scalar::Int { .. }) | ConstValue::ZeroSized => {}
                    ConstValue::Slice { alloc_id, .. } | ConstValue::Indirect { alloc_id, .. } => {
                        visit_alloc(tcx, alloc_id, &mut visited, &mut flags);
                    }
                }
            }
        }
        Const::Ty(..) => {}
    }
    flags
}

pub(crate) fn constant_has_global_static<'tcx>(
    tcx: TyCtxt<'tcx>,
    constant: &ConstOperand<'tcx>,
) -> bool {
    scan_const_alloc_flags(tcx, constant).has_global_static
}

pub(crate) fn constant_global_static_target<'tcx>(
    tcx: TyCtxt<'tcx>,
    constant: &ConstOperand<'tcx>,
) -> Option<(rustc_hir::def_id::DefId, u64)> {
    match constant.const_ {
        Const::Val(ConstValue::Scalar(interpret::Scalar::Ptr(ptr, _)), _) => {
            match tcx.global_alloc(ptr.provenance.alloc_id()) {
                interpret::GlobalAlloc::Static(def_id) => {
                    Some((def_id, ptr.into_raw_parts().1.bytes()))
                }
                interpret::GlobalAlloc::Memory(_)
                | interpret::GlobalAlloc::Function { .. }
                | interpret::GlobalAlloc::VTable(..)
                | interpret::GlobalAlloc::TypeId { .. } => None,
            }
        }
        Const::Val(ConstValue::Scalar(interpret::Scalar::Int { .. }), _)
        | Const::Val(ConstValue::ZeroSized, _)
        | Const::Val(ConstValue::Slice { .. }, _)
        | Const::Val(ConstValue::Indirect { .. }, _)
        | Const::Ty(..)
        | Const::Unevaluated(..) => None,
    }
}

pub(crate) fn constant_is_mutable_global_static<'tcx>(
    tcx: TyCtxt<'tcx>,
    _env: TypingEnv<'tcx>,
    constant: &ConstOperand<'tcx>,
) -> bool {
    scan_const_alloc_flags(tcx, constant).has_mutable_global_static
}

pub(crate) fn constant_is_thread_local_static<'tcx>(
    tcx: TyCtxt<'tcx>,
    _env: TypingEnv<'tcx>,
    constant: &ConstOperand<'tcx>,
) -> bool {
    scan_const_alloc_flags(tcx, constant).has_thread_local_static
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
    let place_is_mutable_static = |place: &Place<'tcx>| {
        global_mut_static_locals.contains(place.local)
    };
    match rvalue {
        Rvalue::Use(operand, _)
        | Rvalue::Repeat(operand, _)
        | Rvalue::Cast(_, operand, _)
        | Rvalue::UnaryOp(_, operand)
        | Rvalue::WrapUnsafeBinder(operand, _) => operand_is_mutable_static(operand),
        Rvalue::BinaryOp(_, operands) => {
            operand_is_mutable_static(&operands.0) || operand_is_mutable_static(&operands.1)
        }
        Rvalue::Aggregate(_, operands) => operands.iter().any(operand_is_mutable_static),
        Rvalue::Ref(_, _, place)
        | Rvalue::RawPtr(_, place)
        | Rvalue::Reborrow(_, _, place)
        | Rvalue::CopyForDeref(place) => place_is_mutable_static(place),
        Rvalue::ThreadLocalRef(_) | Rvalue::Discriminant(_) => false,
    }
}

pub(crate) fn rvalue_is_global_static<'tcx>(
    tcx: TyCtxt<'tcx>,
    rvalue: &Rvalue<'tcx>,
    global_static_locals: &DenseBitSet<Local>,
) -> bool {
    let place_is_global_static = |place: &Place<'tcx>| global_static_locals.contains(place.local);
    match rvalue {
        Rvalue::Use(op, _)
        | Rvalue::Repeat(op, _)
        | Rvalue::Cast(_, op, _)
        | Rvalue::UnaryOp(_, op)
        | Rvalue::WrapUnsafeBinder(op, _) => {
            operand_is_global_static(tcx, op, global_static_locals)
        }
        Rvalue::BinaryOp(_, operands) => {
            operand_is_global_static(tcx, &operands.0, global_static_locals)
                || operand_is_global_static(tcx, &operands.1, global_static_locals)
        }
        Rvalue::Aggregate(_, operands) => operands
            .iter()
            .any(|op| operand_is_global_static(tcx, op, global_static_locals)),
        Rvalue::Ref(_, _, place)
        | Rvalue::RawPtr(_, place)
        | Rvalue::Reborrow(_, _, place)
        | Rvalue::CopyForDeref(place) => place_is_global_static(place),
        Rvalue::ThreadLocalRef(_) | Rvalue::Discriminant(_) => false,
    }
}

pub(crate) fn ty_is_send<'tcx>(tcx: TyCtxt<'tcx>, env: TypingEnv<'tcx>, ty: Ty<'tcx>) -> bool {
    ty.is_preempt_send(tcx, env)
}

#[cfg(test)]
mod tests {
    use super::{PointerOrigin, SmallLocalSet};
    use rustc_middle::mir::Local;

    fn locals(set: &SmallLocalSet) -> Vec<Local> {
        let mut locals = Vec::new();
        set.for_each(|local| locals.push(local));
        locals
    }

    #[test]
    fn small_local_set_inserts_and_deduplicates() {
        let mut set = SmallLocalSet::new();
        let local = Local::from_usize(2);
        assert!(set.is_empty());
        assert!(set.insert(local, 16));
        assert!(!set.is_empty());
        assert!(!set.insert(local, 16));
        assert_eq!(locals(&set), vec![local]);
    }

    #[test]
    fn small_local_set_transitions_to_dense_overflow() {
        let mut set = SmallLocalSet::new();
        let expected = (0..6).map(Local::from_usize).collect::<Vec<_>>();
        for local in expected.iter().copied() {
            assert!(set.insert(local, 8));
        }
        assert!(!set.insert(expected[5], 8));
        let mut actual = locals(&set);
        actual.sort();
        assert_eq!(actual, expected);
    }

    #[test]
    fn small_local_set_extends_and_reports_changes() {
        let mut set = SmallLocalSet::new();
        let mut other = SmallLocalSet::new();
        let a = Local::from_usize(1);
        let b = Local::from_usize(3);
        assert!(set.insert(a, 8));
        assert!(other.insert(a, 8));
        assert!(other.insert(b, 8));
        assert!(set.extend_from(&other, 8));
        assert!(!set.extend_from(&other, 8));
        let mut actual = locals(&set);
        actual.sort();
        assert_eq!(actual, vec![a, b]);
    }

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

fn apply_place_sync_projections(target: &mut SyncTarget, place: Place<'_>) {
    for elem in place.projection.iter() {
        match elem {
            ProjectionElem::Field(field, _) => target.push_field(field),
            ProjectionElem::Downcast(_, variant) => target.push_variant(variant),
            ProjectionElem::Deref
            | ProjectionElem::Index(_)
            | ProjectionElem::ConstantIndex { .. }
            | ProjectionElem::Subslice { .. }
            | ProjectionElem::OpaqueCast(_)
            | ProjectionElem::UnwrapUnsafeBinder(_)
            | ProjectionElem::PhantomDeref
            | ProjectionElem::Wrap(_)
            | ProjectionElem::View(_) => {}
        }
    }
}

pub(crate) fn place_sync_targets(
    local_targets: &IndexVec<Local, SyncTargetSet>,
    place: Place<'_>,
    treat_local_as_base: bool,
) -> SyncTargetSet {
    let mut out = SyncTargetSet::default();
    let existing = local_targets[place.local];
    if !existing.is_empty() {
        for target in existing.iter() {
            let mut target = target;
            apply_place_sync_projections(&mut target, place);
            out.insert(target);
        }
    } else if treat_local_as_base {
        let mut target = SyncTarget::new(SyncTargetBase::Local(place.local));
        apply_place_sync_projections(&mut target, place);
        out.insert(target);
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
                out.insert(SyncTarget::new(SyncTargetBase::Static(def_id, offset)));
            }
            out
        }
        Operand::RuntimeChecks(_) => SyncTargetSet::default(),
    }
}
