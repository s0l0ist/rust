use std::collections::BTreeMap;

use rustc_abi::FieldIdx;
use rustc_data_structures::fx::FxHashSet;
use rustc_hir::def_id::DefId;
use rustc_index::bit_set::DenseBitSet;
use rustc_middle::mir::interpret::Scalar;
use rustc_middle::mir::*;
use rustc_middle::ty::{self, Ty, TyCtxt, TypingEnv};
use rustc_span::{Spanned, sym};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum SyncTargetBase {
    Arg(u8),
    Local(Local),
    Static(DefId, u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct SyncTarget {
    pub(crate) base: SyncTargetBase,
    pub(crate) field: Option<FieldIdx>,
}

impl SyncTarget {
    pub(crate) fn matches(self, other: Self) -> bool {
        self.base == other.base
            && (self.field.is_none() || other.field.is_none() || self.field == other.field)
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct AtomicOrderingFlags {
    pub(crate) acquire: bool,
    pub(crate) release: bool,
}

pub(crate) struct SyncRegionResult {
    pub(crate) deferred_blocks: DenseBitSet<BasicBlock>,
    pub(crate) self_contained_sync_section: bool,
}

pub(crate) fn is_atomic_rmw(name: &str) -> bool {
    [
        "atomic_cxchg",
        "atomic_xchg",
        "atomic_xadd",
        "atomic_xsub",
        "atomic_and",
        "atomic_or",
        "atomic_xor",
        "atomic_nand",
        "atomic_max",
        "atomic_min",
        "atomic_umax",
        "atomic_umin",
    ]
    .iter()
    .any(|prefix| name.starts_with(prefix))
}

pub(crate) fn atomic_intrinsic_ordering_flags<'tcx>(
    tcx: TyCtxt<'tcx>,
    args: ty::GenericArgs<'tcx>,
) -> AtomicOrderingFlags {
    let mut saw_ordering = false;
    let mut flags = AtomicOrderingFlags::default();
    for ct in args.consts() {
        let ty::ConstKind::Value(val) = ct.kind() else {
            continue;
        };
        let ty::Adt(adt, _) = val.ty.kind() else {
            continue;
        };
        if tcx.opt_item_name(adt.did()).is_none_or(|name| name.as_str() != "AtomicOrdering") {
            continue;
        }
        saw_ordering = true;
        match val.to_branch()[0].to_leaf().to_atomic_ordering() {
            ty::AtomicOrdering::Relaxed => {}
            ty::AtomicOrdering::Acquire => flags.acquire = true,
            ty::AtomicOrdering::Release => flags.release = true,
            ty::AtomicOrdering::AcqRel | ty::AtomicOrdering::SeqCst => {
                flags.acquire = true;
                flags.release = true;
            }
        }
    }
    if saw_ordering { flags } else { AtomicOrderingFlags { acquire: true, release: true } }
}

fn ordering_variant_flags(name: &str) -> Option<AtomicOrderingFlags> {
    match name {
        "Relaxed" => Some(AtomicOrderingFlags::default()),
        "Acquire" => Some(AtomicOrderingFlags { acquire: true, release: false }),
        "Release" => Some(AtomicOrderingFlags { acquire: false, release: true }),
        "AcqRel" | "SeqCst" => Some(AtomicOrderingFlags { acquire: true, release: true }),
        _ => None,
    }
}

fn ordering_flags_for_discriminant<'tcx>(
    tcx: TyCtxt<'tcx>,
    adt: ty::AdtDef<'tcx>,
    discriminant: u128,
) -> Option<AtomicOrderingFlags> {
    adt.variants().iter_enumerated().find_map(|(variant_idx, variant)| {
        (adt.discriminant_for_variant(tcx, variant_idx).val == discriminant)
            .then(|| ordering_variant_flags(variant.name.as_str()))
            .flatten()
    })
}

fn constant_ordering_discriminant(operand: &Operand<'_>) -> Option<u128> {
    let Operand::Constant(constant) = operand else {
        return None;
    };
    match constant.const_ {
        Const::Val(ConstValue::Scalar(Scalar::Int(value)), _) => Some(value.to_bits_unchecked()),
        _ => None,
    }
}

fn assignment_ordering_discriminant<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    block: BasicBlock,
    local: Local,
    ordering_adt: ty::AdtDef<'tcx>,
) -> Option<u128> {
    for statement in body.basic_blocks[block].statements.iter().rev() {
        let StatementKind::Assign(assignment) = &statement.kind else {
            continue;
        };
        let (destination, value) = &**assignment;
        if destination.local != local || !destination.projection.is_empty() {
            continue;
        }
        return match value {
            Rvalue::Use(operand, _) => constant_ordering_discriminant(operand),
            Rvalue::Aggregate(kind, _) => match &**kind {
                AggregateKind::Adt(def_id, variant_idx, ..) if *def_id == ordering_adt.did() => {
                    Some(ordering_adt.discriminant_for_variant(tcx, *variant_idx).val)
                }
                _ => None,
            },
            _ => None,
        };
    }
    None
}

fn call_block_for_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    def_id: DefId,
    call_args: &[Spanned<Operand<'tcx>>],
) -> Option<BasicBlock> {
    body.basic_blocks.indices().find(|&block| {
        let TerminatorKind::Call { func, args, .. } = &body.basic_blocks[block].terminator.kind
        else {
            return false;
        };
        let ty::FnDef(callee, _) = func.ty(&body.local_decls, tcx).kind() else {
            return false;
        };
        callee == def_id
            && args.len() == call_args.len()
            && args.iter().zip(call_args).all(|(actual, expected)| actual.node == expected.node)
    })
}

fn def_id_in_core_sync_atomic(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    if tcx.crate_name(def_id.krate) != sym::core {
        return false;
    }
    let path = tcx.def_path(def_id);
    let mut modules = path.data.iter().filter_map(|elem| match elem.data {
        rustc_hir::definitions::DefPathData::TypeNs(s) => Some(s),
        _ => None,
    });
    modules.next().is_some_and(|s| s.as_str() == "sync")
        && modules.next().is_some_and(|s| s.as_str() == "atomic")
}

pub(crate) fn call_atomic_ordering_flags<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    def_id: DefId,
    call_args: &[Spanned<Operand<'tcx>>],
) -> Option<AtomicOrderingFlags> {
    if !def_id_in_core_sync_atomic(tcx, def_id) {
        return None;
    }

    let item_name = tcx.item_name(def_id);
    let name = item_name.as_str();
    let is_load = name == "load";
    let is_store = name == "store";
    let is_rmw = matches!(
        name,
        "compare_exchange"
            | "compare_exchange_weak"
            | "swap"
            | "fetch_add"
            | "fetch_sub"
            | "fetch_and"
            | "fetch_nand"
            | "fetch_or"
            | "fetch_xor"
            | "fetch_max"
            | "fetch_min"
            | "fetch_update"
            | "fence"
    );
    if !is_load && !is_store && !is_rmw {
        return None;
    }

    let call_block = call_block_for_args(tcx, body, def_id, call_args);
    let mut saw_ordering = false;
    let mut flags = AtomicOrderingFlags::default();
    for argument in call_args {
        let arg_ty = argument.node.ty(&body.local_decls, tcx);
        let ty::Adt(adt, _) = arg_ty.kind() else {
            continue;
        };
        if !adt.is_enum()
            || tcx.item_name(adt.did()) != sym::Ordering
            || tcx.crate_name(adt.did().krate) != sym::core
        {
            continue;
        }
        saw_ordering = true;

        let discriminant = if let Some(value) = constant_ordering_discriminant(&argument.node) {
            value
        } else {
            let place = match &argument.node {
                Operand::Copy(place) | Operand::Move(place) if place.projection.is_empty() => {
                    Some(*place)
                }
                _ => None,
            }?;
            let block = call_block?;
            assignment_ordering_discriminant(tcx, body, block, place.local, adt)?
        };
        let resolved = ordering_flags_for_discriminant(tcx, adt, discriminant)?;
        flags.acquire |= resolved.acquire;
        flags.release |= resolved.release;
    }

    if !saw_ordering {
        return None;
    }
    if is_load {
        Some(AtomicOrderingFlags::default())
    } else if is_store {
        Some(AtomicOrderingFlags { acquire: false, release: flags.release })
    } else {
        Some(flags)
    }
}

fn adt_contains_sync_primitive<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    root_ty: Ty<'tcx>,
) -> bool {
    let mut pending = vec![root_ty];
    let mut seen = FxHashSet::default();
    let mut steps = 0usize;
    while let Some(cur) = pending.pop() {
        if !seen.insert(cur) {
            continue;
        }
        steps += 1;
        if steps > 256 {
            return false;
        }
        match cur.kind() {
            ty::RawPtr(..) | ty::Ref(..) => {}
            ty::Array(inner, _) | ty::Slice(inner) | ty::Pat(inner, _) => pending.push(inner),
            ty::Tuple(elems) => pending.extend(elems.iter()),
            ty::Adt(adt, args) => {
                if adt.is_unsafe_cell() || def_id_in_core_sync_atomic(tcx, adt.did()) {
                    return true;
                }
                if adt.is_phantom_data()
                    || adt.is_box()
                    || tcx.is_diagnostic_item(sym::Vec, adt.did())
                    || tcx.is_diagnostic_item(sym::Arc, adt.did())
                    || tcx.is_diagnostic_item(sym::Rc, adt.did())
                    || tcx.is_lang_item(adt.did(), rustc_attr_ir::LangItem::NonNull)
                    || adt.is_union()
                {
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

fn is_transparent_result_enum(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    tcx.is_diagnostic_item(sym::Option, def_id)
        || tcx.is_diagnostic_item(sym::Result, def_id)
        || tcx.is_lang_item(def_id, rustc_attr_ir::LangItem::Poll)
}

fn ty_is_refcount_wrapper<'tcx>(tcx: TyCtxt<'tcx>, mut ty: Ty<'tcx>) -> bool {
    while let ty::Pat(inner, _) = ty.kind() {
        ty = inner;
    }
    let ty::Adt(adt, _) = ty.kind() else {
        return false;
    };
    tcx.is_diagnostic_item(sym::Arc, adt.did())
        || tcx.is_diagnostic_item(sym::Rc, adt.did())
        || (tcx.crate_name(adt.did().krate) == sym::alloc
            && tcx.opt_item_name(adt.did()).is_some_and(|name| name.as_str() == "Weak"))
}

pub(crate) fn ty_is_excluded_refcount_wrapper<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
) -> bool {
    ty_is_excluded_refcount_wrapper_depth(tcx, env, ty, 0)
}

fn ty_is_excluded_refcount_wrapper_depth<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    mut ty: Ty<'tcx>,
    depth: usize,
) -> bool {
    while let ty::Pat(inner, _) = ty.kind() {
        ty = inner;
    }
    if ty_is_refcount_wrapper(tcx, ty) {
        return true;
    }
    if depth >= 8 {
        return false;
    }
    let ty::Adt(adt, args) = ty.kind() else {
        return false;
    };
    if !is_transparent_result_enum(tcx, adt.did()) {
        return false;
    }

    let mut found_refcount_wrapper = false;
    for payload in args.types() {
        if ty_is_excluded_refcount_wrapper_depth(tcx, env, payload, depth + 1) {
            found_refcount_wrapper = true;
        } else if payload.needs_drop(tcx, env) {
            return false;
        }
    }
    found_refcount_wrapper
}

fn adt_is_lock_container<'tcx>(tcx: TyCtxt<'tcx>, adt: ty::AdtDef<'tcx>) -> bool {
    adt.is_box()
        || tcx.is_diagnostic_item(sym::Arc, adt.did())
        || tcx.is_diagnostic_item(sym::Rc, adt.did())
        || tcx.is_lang_item(adt.did(), rustc_attr_ir::LangItem::NonNull)
        || tcx.is_diagnostic_item(sym::Vec, adt.did())
        || tcx.is_diagnostic_item(sym::VecDeque, adt.did())
        || adt.is_unsafe_cell()
        || tcx.is_lang_item(adt.did(), rustc_attr_ir::LangItem::MaybeUninit)
        || adt.is_manually_drop()
        || tcx.is_diagnostic_item(sym::OnceLock, adt.did())
}

fn adt_is_core_atomic_type(tcx: TyCtxt<'_>, adt: ty::AdtDef<'_>) -> bool {
    def_id_in_core_sync_atomic(tcx, adt.did())
        && tcx.item_name(adt.did()).as_str().starts_with("Atomic")
}

fn collect_lock_adts<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    root_ty: Ty<'tcx>,
    out: &mut FxHashSet<Ty<'tcx>>,
) {
    let mut pending = vec![root_ty];
    let mut seen = FxHashSet::default();
    let mut steps = 0usize;
    while let Some(cur) = pending.pop() {
        if !seen.insert(cur) {
            continue;
        }
        steps += 1;
        if steps > 256 {
            break;
        }
        match cur.kind() {
            ty::Ref(_, inner, _) | ty::RawPtr(inner, _) | ty::Pat(inner, _) => pending.push(inner),
            ty::Slice(inner) | ty::Array(inner, _) => pending.push(inner),
            ty::Tuple(elems) => pending.extend(elems.iter()),
            ty::Adt(adt, args) => {
                if adt.is_phantom_data() || adt.is_union() {
                    continue;
                }
                if adt_is_core_atomic_type(tcx, adt) {
                    out.insert(tcx.erase_and_anonymize_regions(cur));
                    continue;
                }
                if adt_is_lock_container(tcx, adt) {
                    if let Some(elem) = args.types().next() {
                        pending.push(elem);
                    }
                    continue;
                }
                if !is_transparent_result_enum(tcx, adt.did())
                    && !tcx.is_diagnostic_item(sym::Vec, adt.did())
                    && !def_id_in_core_sync_atomic(tcx, adt.did())
                    && adt_contains_sync_primitive(tcx, env, cur)
                {
                    out.insert(tcx.erase_and_anonymize_regions(cur));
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
}

pub(crate) fn output_ty_looks_like_sync_guard<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    global_static_locals: &DenseBitSet<Local>,
    output_ty: Ty<'tcx>,
) -> bool {
    ty_looks_like_sync_guard_with_extra_roots(tcx, env, body, global_static_locals, &[], output_ty)
}

pub(crate) fn ty_looks_like_sync_guard_with_extra_roots<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    global_static_locals: &DenseBitSet<Local>,
    extra_lock_roots: &[Ty<'tcx>],
    output_ty: Ty<'tcx>,
) -> bool {
    if ty_is_excluded_refcount_wrapper(tcx, env, output_ty) {
        return false;
    }
    let mut lock_adts = FxHashSet::default();
    let mut input_adts = FxHashSet::default();
    for local in body.args_iter() {
        let arg_ty = body.local_decls[local].ty;
        collect_lock_adts(tcx, env, arg_ty, &mut lock_adts);
        let peeled = arg_ty.peel_refs();
        if let ty::Adt(adt, args) = peeled.kind() {
            if adt.is_box()
                || tcx.is_diagnostic_item(sym::Arc, adt.did())
                || tcx.is_diagnostic_item(sym::Rc, adt.did())
            {
                if let Some(elem) = args.types().next()
                    && matches!(elem.kind(), ty::Adt(..))
                {
                    input_adts.insert(tcx.erase_and_anonymize_regions(elem));
                }
            } else {
                input_adts.insert(tcx.erase_and_anonymize_regions(peeled));
            }
        }
    }
    for local in global_static_locals.iter() {
        collect_lock_adts(tcx, env, body.local_decls[local].ty, &mut lock_adts);
    }
    for &root_ty in extra_lock_roots {
        collect_lock_adts(tcx, env, root_ty, &mut lock_adts);
    }
    if lock_adts.is_empty() {
        return false;
    }
    #[derive(Clone, Copy, PartialEq, Eq, Hash)]
    enum GuardWalkState {
        TopLevel,
        InStructField,
        BehindHandle,
    }
    let is_handle_wrapper = |inner: Ty<'tcx>| {
        matches!(inner.kind(), ty::Slice(..) | ty::Array(..) | ty::Tuple(..) | ty::Pat(..))
            || matches!(
                inner.kind(),
                ty::Adt(adt, _)
                    if adt_is_lock_container(tcx, adt)
                        || is_transparent_result_enum(tcx, adt.did())
            )
    };
    let mut pending = vec![(output_ty, GuardWalkState::TopLevel)];
    let mut seen = FxHashSet::default();
    let mut steps = 0usize;
    while let Some((cur, state)) = pending.pop() {
        if !seen.insert((cur, state)) {
            continue;
        }
        steps += 1;
        if steps > 256 {
            break;
        }
        match cur.kind() {
            ty::Pat(inner, _) => pending.push((inner, state)),
            ty::Slice(inner) | ty::Array(inner, _) => pending.push((inner, state)),
            ty::Ref(_, pointee, _) | ty::RawPtr(pointee, _) => {
                let mut inner = pointee;
                while let ty::Pat(next, _) = inner.kind() {
                    inner = next;
                }
                if matches!(inner.kind(), ty::Adt(..))
                    && lock_adts.contains(&tcx.erase_and_anonymize_regions(inner))
                {
                    return true;
                }
                if is_handle_wrapper(inner) {
                    pending.push((inner, GuardWalkState::BehindHandle));
                }
            }
            ty::Tuple(elems) => pending.extend(elems.iter().map(|elem| (elem, state))),
            ty::Adt(adt, args) => {
                if adt.is_phantom_data() || adt.is_union() {
                    continue;
                }
                if state == GuardWalkState::BehindHandle
                    && lock_adts.contains(&tcx.erase_and_anonymize_regions(cur))
                {
                    return true;
                }
                if is_transparent_result_enum(tcx, adt.did()) {
                    for field in adt.all_fields() {
                        if let Ok(field_ty) =
                            tcx.try_normalize_erasing_regions(env, field.ty(tcx, args))
                        {
                            pending.push((field_ty, state));
                        }
                    }
                    continue;
                }
                if tcx.is_lang_item(adt.did(), rustc_attr_ir::LangItem::NonNull) {
                    if let Some(elem) = args.types().next() {
                        if lock_adts.contains(&tcx.erase_and_anonymize_regions(elem)) {
                            return true;
                        }
                        if is_handle_wrapper(elem) {
                            pending.push((elem, GuardWalkState::BehindHandle));
                        }
                    }
                    continue;
                }
                if tcx.is_diagnostic_item(sym::Arc, adt.did())
                    || tcx.is_diagnostic_item(sym::Rc, adt.did())
                {
                    if state != GuardWalkState::TopLevel
                        && let Some(elem) = args.types().next()
                    {
                        if matches!(elem.kind(), ty::Adt(..))
                            && lock_adts.contains(&tcx.erase_and_anonymize_regions(elem))
                        {
                            return true;
                        }
                        if is_handle_wrapper(elem) {
                            pending.push((elem, GuardWalkState::BehindHandle));
                        }
                    }
                    continue;
                }
                if adt.is_manually_drop()
                    || tcx.is_lang_item(adt.did(), rustc_attr_ir::LangItem::MaybeUninit)
                {
                    if let Some(elem) = args.types().next() {
                        pending.push((elem, state));
                    }
                    continue;
                }
                if adt.is_box() {
                    if let Some(elem) = args.types().next() {
                        if matches!(elem.kind(), ty::Adt(..))
                            && lock_adts.contains(&tcx.erase_and_anonymize_regions(elem))
                        {
                            return true;
                        }
                        pending.push((elem, state));
                    }
                    continue;
                }
                if state == GuardWalkState::TopLevel
                    && input_adts.contains(&tcx.erase_and_anonymize_regions(cur))
                {
                    continue;
                }
                if adt_is_lock_container(tcx, adt) {
                    if let Some(elem) = args.types().next() {
                        pending.push((elem, state));
                    }
                    continue;
                }
                if state != GuardWalkState::BehindHandle {
                    for field in adt.all_fields() {
                        if let Ok(field_ty) =
                            tcx.try_normalize_erasing_regions(env, field.ty(tcx, args))
                        {
                            pending.push((field_ty, GuardWalkState::InStructField));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    false
}

fn compute_sync_region_over_edges(
    block_count: usize,
    is_cleanup: &[bool],
    succs: &[Vec<BasicBlock>],
    acquire: &DenseBitSet<BasicBlock>,
    release: &DenseBitSet<BasicBlock>,
    unsafe_deref: &DenseBitSet<BasicBlock>,
    paired_releases: &[(BasicBlock, BasicBlock)],
    output_ty_is_unit_or_bool: bool,
) -> SyncRegionResult {
    let mut deferred_blocks = DenseBitSet::new_empty(block_count);
    let mut self_contained_sync_section = false;
    if acquire.is_empty() || (unsafe_deref.is_empty() && paired_releases.is_empty()) {
        return SyncRegionResult { deferred_blocks, self_contained_sync_section };
    }

    let mut predecessors = vec![Vec::new(); block_count];
    for (from, successors) in succs.iter().enumerate() {
        for &to in successors {
            predecessors[to.index()].push(BasicBlock::from_usize(from));
        }
    }

    let mut releases_by_acquire: BTreeMap<BasicBlock, Vec<BasicBlock>> = BTreeMap::new();
    let mut paired_release_blocks = DenseBitSet::new_empty(block_count);
    for &(acq_bb, rel_bb) in paired_releases {
        if !is_cleanup[acq_bb.index()] && !is_cleanup[rel_bb.index()] {
            releases_by_acquire.entry(acq_bb).or_default().push(rel_bb);
            paired_release_blocks.insert(rel_bb);
        }
    }
    for rel_bbs in releases_by_acquire.values_mut() {
        rel_bbs.sort_unstable();
        rel_bbs.dedup();
    }

    if !unsafe_deref.is_empty() {
        for acq_bb in acquire.iter() {
            if is_cleanup[acq_bb.index()] {
                continue;
            }
            let matching_releases = releases_by_acquire.get(&acq_bb);
            let is_stopping_release = |block: BasicBlock| {
                if let Some(rel_bbs) = matching_releases {
                    rel_bbs.contains(&block) && !acquire.contains(block)
                } else {
                    release.contains(block)
                        && !acquire.contains(block)
                        && !paired_release_blocks.contains(block)
                }
            };

            let mut reached_pure_release = false;
            let mut forward = DenseBitSet::new_empty(block_count);
            forward.insert(acq_bb);
            let mut stack = vec![acq_bb];
            while let Some(block) = stack.pop() {
                if block != acq_bb && is_stopping_release(block) {
                    reached_pure_release = true;
                    continue;
                }
                for &successor in &succs[block.index()] {
                    if !is_cleanup[successor.index()] && forward.insert(successor) {
                        stack.push(successor);
                    }
                }
            }

            let mut backward = DenseBitSet::new_empty(block_count);
            let mut stack: Vec<_> = unsafe_deref
                .iter()
                .filter(|&block| !is_cleanup[block.index()])
                .collect();
            for &block in &stack {
                backward.insert(block);
            }
            while let Some(block) = stack.pop() {
                for &predecessor in &predecessors[block.index()] {
                    if is_cleanup[predecessor.index()] || is_stopping_release(predecessor) {
                        continue;
                    }
                    if backward.insert(predecessor) {
                        stack.push(predecessor);
                    }
                }
            }

            let mut added_any = false;
            for block in 0..block_count {
                let block = BasicBlock::from_usize(block);
                if forward.contains(block) && backward.contains(block) {
                    deferred_blocks.insert(block);
                    added_any = true;
                }
            }
            if added_any && reached_pure_release && !output_ty_is_unit_or_bool {
                self_contained_sync_section = true;
            }
        }
    }

    if !paired_releases.is_empty() {
        for (&acq_bb, rel_bbs) in &releases_by_acquire {
            let is_matching_pure_release = |block: BasicBlock| {
                rel_bbs.contains(&block) && !acquire.contains(block)
            };
            let mut forward = DenseBitSet::new_empty(block_count);
            forward.insert(acq_bb);
            let mut stack = vec![acq_bb];
            while let Some(block) = stack.pop() {
                if block != acq_bb && is_matching_pure_release(block) {
                    continue;
                }
                for &successor in &succs[block.index()] {
                    if !is_cleanup[successor.index()] && forward.insert(successor) {
                        stack.push(successor);
                    }
                }
            }

            let mut backward = DenseBitSet::new_empty(block_count);
            let mut stack = Vec::new();
            for &rel_bb in rel_bbs {
                if forward.contains(rel_bb) && backward.insert(rel_bb) {
                    stack.push(rel_bb);
                }
            }
            if stack.is_empty() {
                continue;
            }
            while let Some(block) = stack.pop() {
                for &predecessor in &predecessors[block.index()] {
                    if is_cleanup[predecessor.index()] {
                        continue;
                    }
                    if predecessor == acq_bb {
                        backward.insert(predecessor);
                        continue;
                    }
                    if is_matching_pure_release(predecessor) {
                        continue;
                    }
                    if backward.insert(predecessor) {
                        stack.push(predecessor);
                    }
                }
            }

            let mut added_any = false;
            for block in 0..block_count {
                let block = BasicBlock::from_usize(block);
                if forward.contains(block) && backward.contains(block) {
                    deferred_blocks.insert(block);
                    added_any = true;
                }
            }
            if added_any && !output_ty_is_unit_or_bool {
                self_contained_sync_section = true;
            }
        }
    }
    SyncRegionResult { deferred_blocks, self_contained_sync_section }
}

pub(crate) fn compute_sync_critical_section(
    body: &Body<'_>,
    sync_acquire_blocks: &DenseBitSet<BasicBlock>,
    sync_release_blocks: &DenseBitSet<BasicBlock>,
    unsafe_deref_blocks: &DenseBitSet<BasicBlock>,
    paired_releases: &[(BasicBlock, BasicBlock)],
    output_ty_is_unit_or_bool: bool,
) -> SyncRegionResult {
    let is_cleanup: Vec<_> = body.basic_blocks.iter().map(|block| block.is_cleanup).collect();
    let succs: Vec<Vec<_>> = body
        .basic_blocks
        .iter()
        .map(|block| block.terminator.successors().collect())
        .collect();
    compute_sync_region_over_edges(
        body.basic_blocks.len(),
        &is_cleanup,
        &succs,
        sync_acquire_blocks,
        sync_release_blocks,
        unsafe_deref_blocks,
        paired_releases,
        output_ty_is_unit_or_bool,
    )
}

pub(crate) fn acquire_reaches_without_release(
    body: &Body<'_>,
    acq_bb: BasicBlock,
    target_bb: BasicBlock,
    blocking_releases: &DenseBitSet<BasicBlock>,
) -> bool {
    if acq_bb == target_bb {
        return !body.basic_blocks[acq_bb].is_cleanup;
    }
    if body.basic_blocks[acq_bb].is_cleanup {
        return false;
    }

    let mut visited = DenseBitSet::new_empty(body.basic_blocks.len());
    visited.insert(acq_bb);
    let mut stack = vec![acq_bb];
    while let Some(block) = stack.pop() {
        if block == target_bb {
            return true;
        }
        if block != acq_bb && blocking_releases.contains(block) {
            continue;
        }
        for successor in body.basic_blocks[block].terminator.successors() {
            if !body.basic_blocks[successor].is_cleanup && visited.insert(successor) {
                stack.push(successor);
            }
        }
    }
    false
}

fn has_unreleased_acquire_reaching_return_over_edges(
    is_cleanup: &[bool],
    succs: &[Vec<BasicBlock>],
    returns: &[bool],
    sync_acquire_blocks: &DenseBitSet<BasicBlock>,
    sync_release_blocks: &DenseBitSet<BasicBlock>,
    paired_releases: &[(BasicBlock, BasicBlock)],
) -> bool {
    if sync_acquire_blocks.is_empty() {
        return false;
    }
    let mut releases_by_acquire: BTreeMap<BasicBlock, Vec<BasicBlock>> = BTreeMap::new();
    let mut paired_release_blocks = DenseBitSet::new_empty(succs.len());
    for &(acq_bb, rel_bb) in paired_releases {
        if !is_cleanup[acq_bb.index()] && !is_cleanup[rel_bb.index()] {
            releases_by_acquire.entry(acq_bb).or_default().push(rel_bb);
            paired_release_blocks.insert(rel_bb);
        }
    }
    for rel_bbs in releases_by_acquire.values_mut() {
        rel_bbs.sort_unstable();
        rel_bbs.dedup();
    }

    for acq_bb in sync_acquire_blocks.iter() {
        if is_cleanup[acq_bb.index()] {
            continue;
        }
        if returns[acq_bb.index()] {
            return true;
        }

        let matching_releases = releases_by_acquire.get(&acq_bb);
        let is_blocking_release = |block: BasicBlock| {
            if let Some(rel_bbs) = matching_releases {
                block != acq_bb && rel_bbs.contains(&block)
            } else {
                sync_release_blocks.contains(block) && !paired_release_blocks.contains(block)
            }
        };
        let mut visited = DenseBitSet::new_empty(succs.len());
        visited.insert(acq_bb);
        let mut queue = vec![acq_bb];
        while let Some(block) = queue.pop() {
            if block != acq_bb && is_blocking_release(block) {
                continue;
            }
            if returns[block.index()] {
                return true;
            }
            for &successor in &succs[block.index()] {
                if !is_cleanup[successor.index()]
                    && !is_blocking_release(successor)
                    && visited.insert(successor)
                {
                    queue.push(successor);
                }
            }
        }
    }
    false
}

pub(crate) fn has_unreleased_acquire_reaching_return(
    body: &Body<'_>,
    sync_acquire_blocks: &DenseBitSet<BasicBlock>,
    sync_release_blocks: &DenseBitSet<BasicBlock>,
    paired_releases: &[(BasicBlock, BasicBlock)],
) -> bool {
    let is_cleanup: Vec<_> = body.basic_blocks.iter().map(|block| block.is_cleanup).collect();
    let returns: Vec<_> = body
        .basic_blocks
        .iter()
        .map(|block| matches!(block.terminator.kind, TerminatorKind::Return))
        .collect();
    let succs: Vec<Vec<_>> = body
        .basic_blocks
        .iter()
        .map(|block| {
            block
                .terminator
                .successors()
                .filter(|&successor| !body.basic_blocks[successor].is_cleanup)
                .collect()
        })
        .collect();
    has_unreleased_acquire_reaching_return_over_edges(
        &is_cleanup,
        &succs,
        &returns,
        sync_acquire_blocks,
        sync_release_blocks,
        paired_releases,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn blocks(count: usize, indices: &[usize]) -> DenseBitSet<BasicBlock> {
        let mut result = DenseBitSet::new_empty(count);
        for &index in indices {
            result.insert(BasicBlock::from_usize(index));
        }
        result
    }

    fn region(
        succs: &[&[usize]],
        acquire: &[usize],
        release: &[usize],
        unsafe_deref: &[usize],
        output_ty_is_unit_or_bool: bool,
    ) -> SyncRegionResult {
        region_with_pairs(succs, acquire, release, unsafe_deref, &[], output_ty_is_unit_or_bool)
    }

    fn region_with_pairs(
        succs: &[&[usize]],
        acquire: &[usize],
        release: &[usize],
        unsafe_deref: &[usize],
        paired: &[(usize, usize)],
        output_ty_is_unit_or_bool: bool,
    ) -> SyncRegionResult {
        let edges: Vec<Vec<_>> = succs
            .iter()
            .map(|targets| targets.iter().map(|&target| BasicBlock::from_usize(target)).collect())
            .collect();
        let pairs: Vec<_> = paired
            .iter()
            .map(|&(a, r)| (BasicBlock::from_usize(a), BasicBlock::from_usize(r)))
            .collect();
        compute_sync_region_over_edges(
            edges.len(),
            &vec![false; edges.len()],
            &edges,
            &blocks(edges.len(), acquire),
            &blocks(edges.len(), release),
            &blocks(edges.len(), unsafe_deref),
            &pairs,
            output_ty_is_unit_or_bool,
        )
    }

    #[test]
    fn atomic_rmw_names_are_recognized() {
        for name in [
            "atomic_cxchg",
            "atomic_cxchg_weak",
            "atomic_xchg",
            "atomic_xadd",
            "atomic_xsub",
            "atomic_and",
            "atomic_or",
            "atomic_xor",
            "atomic_nand",
            "atomic_max",
            "atomic_min",
            "atomic_umax",
            "atomic_umin",
        ] {
            assert!(is_atomic_rmw(name), "{name}");
        }
        for name in ["atomic_load", "atomic_store", "atomic_fence", "load", "atomic"] {
            assert!(!is_atomic_rmw(name), "{name}");
        }
    }

    #[test]
    fn once_cell_region_stops_at_pure_release() {
        let result = region(
            &[&[1], &[2], &[3], &[4], &[]],
            &[0],
            &[3],
            &[2],
            false,
        );
        assert_eq!(
            result.deferred_blocks.iter().map(|block| block.index()).collect::<Vec<_>>(),
            vec![0, 1, 2]
        );
        assert!(result.self_contained_sync_section);
    }

    #[test]
    fn raw_mutex_unit_return_is_not_self_contained() {
        let result = region(&[&[1], &[]], &[0], &[1], &[0], true);
        assert_eq!(
            result.deferred_blocks.iter().map(|block| block.index()).collect::<Vec<_>>(),
            vec![0]
        );
        assert!(!result.self_contained_sync_section);
    }

    #[test]
    fn acqrel_acquire_is_not_a_pure_release_boundary() {
        let result = region(&[&[1], &[2], &[3], &[4], &[]], &[0], &[0, 3], &[2], false);
        assert_eq!(
            result.deferred_blocks.iter().map(|block| block.index()).collect::<Vec<_>>(),
            vec![0, 1, 2]
        );
        assert!(result.self_contained_sync_section);
    }

    #[test]
    fn disjoint_acquire_without_unsafe_deref_defers_nothing() {
        let result = region(&[&[1], &[]], &[0], &[], &[], false);
        assert!(result.deferred_blocks.is_empty());
        assert!(!result.self_contained_sync_section);
    }

    #[test]
    fn paired_acquire_release_defers_without_unsafe_deref() {
        // Models `Arc::is_unique` and `mpmc::list::Channel::send`: acquire (0) -> mid (1) -> release (2) -> ret (3).
        let result = region_with_pairs(
            &[&[1, 3], &[2], &[3], &[]],
            &[0],
            &[2],
            &[],
            &[(0, 2)],
            false,
        );
        assert_eq!(
            result.deferred_blocks.iter().map(|block| block.index()).collect::<Vec<_>>(),
            vec![0, 1, 2]
        );
        assert!(result.self_contained_sync_section);
    }

    #[test]
    fn paired_acquire_release_retry_loop_excludes_wait_backedge() {
        // Models `mpmc::array::Channel::send`: 0 (start_send) -> 1 (write) -> 3 (ret),
        // 0 --false--> 2 (wait) -> 0.
        let result = region_with_pairs(
            &[&[1, 2], &[3], &[0], &[]],
            &[0],
            &[1],
            &[],
            &[(0, 1)],
            false,
        );
        assert_eq!(
            result.deferred_blocks.iter().map(|block| block.index()).collect::<Vec<_>>(),
            vec![0, 1]
        );
        assert!(result.self_contained_sync_section);
    }

    #[test]
    fn sequential_paired_sections_keep_middle_loop_preemptible() {
        // 0 (acq1) -> 1 (rel1) -> 2 (loop) -> 2/3 -> 3 (acq2) -> 4 (rel2) -> 5 (ret).
        let result = region_with_pairs(
            &[&[1], &[2], &[2, 3], &[4], &[5], &[]],
            &[0, 3],
            &[1, 4],
            &[],
            &[(0, 1), (0, 4), (3, 1), (3, 4)],
            false,
        );
        assert_eq!(
            result.deferred_blocks.iter().map(|block| block.index()).collect::<Vec<_>>(),
            vec![0, 1, 3, 4]
        );
        assert!(result.self_contained_sync_section);
    }

    #[test]
    fn paired_acquire_to_acqrel_callee_release_defers_both() {
        // Models `mpmc::list::Channel::try_recv`: 0 (start_recv) -> 1 (read, both acq and rel) -> 2 (ret).
        let result = region_with_pairs(
            &[&[1, 2], &[2], &[]],
            &[0, 1],
            &[1],
            &[],
            &[(0, 1)],
            false,
        );
        assert_eq!(
            result.deferred_blocks.iter().map(|block| block.index()).collect::<Vec<_>>(),
            vec![0, 1]
        );
        assert!(result.self_contained_sync_section);
    }

    #[test]
    fn nested_paired_regions_keep_inner_release_inside_outer_region() {
        let result = region_with_pairs(
            &[&[1], &[2], &[3], &[4], &[5], &[]],
            &[0, 1],
            &[2, 4],
            &[],
            &[(0, 4), (1, 2)],
            false,
        );
        assert_eq!(
            result.deferred_blocks.iter().map(|block| block.index()).collect::<Vec<_>>(),
            vec![0, 1, 2, 3, 4]
        );
    }

    #[test]
    fn nested_case_one_walk_crosses_inner_release_for_outer_acquire() {
        let result = region_with_pairs(
            &[&[1], &[2], &[3], &[4], &[]],
            &[0, 1],
            &[2, 4],
            &[3],
            &[(0, 4), (1, 2)],
            false,
        );
        assert_eq!(
            result.deferred_blocks.iter().map(|block| block.index()).collect::<Vec<_>>(),
            vec![0, 1, 2, 3, 4]
        );
    }

    #[test]
    fn unpaired_outer_acquire_crosses_paired_inner_release_to_return() {
        assert!(unreleased(&[&[1], &[2], &[3], &[]], &[3], &[0, 1], &[2], &[(1, 2)]));
    }

    fn unreleased(
        succs: &[&[usize]],
        returns: &[usize],
        acquire: &[usize],
        release: &[usize],
        paired: &[(usize, usize)],
    ) -> bool {
        let edges: Vec<Vec<_>> = succs
            .iter()
            .map(|targets| targets.iter().map(|&target| BasicBlock::from_usize(target)).collect())
            .collect();
        let returns = (0..edges.len()).map(|index| returns.contains(&index)).collect::<Vec<_>>();
        let pairs: Vec<_> = paired
            .iter()
            .map(|&(a, r)| (BasicBlock::from_usize(a), BasicBlock::from_usize(r)))
            .collect();
        has_unreleased_acquire_reaching_return_over_edges(
            &vec![false; edges.len()],
            &edges,
            &returns,
            &blocks(edges.len(), acquire),
            &blocks(edges.len(), release),
            &pairs,
        )
    }

    #[test]
    fn unreleased_acquire_reaches_return_when_acquire_is_also_release() {
        assert!(unreleased(&[&[1], &[]], &[1], &[0], &[0], &[]));
    }

    #[test]
    fn release_between_acquire_and_return_stops_path() {
        assert!(!unreleased(&[&[1], &[2], &[]], &[2], &[0], &[1], &[]));
    }

    #[test]
    fn diamond_preserves_unreleased_branch_to_return() {
        assert!(unreleased(
            &[&[1, 2], &[3], &[5], &[4], &[], &[]],
            &[4, 5],
            &[0],
            &[3],
            &[],
        ));
    }

    #[test]
    fn inner_release_does_not_clear_outer_acquire_before_return() {
        assert!(unreleased(
            &[&[1, 4], &[2], &[3], &[], &[]],
            &[3],
            &[0, 1],
            &[2, 4],
            &[(0, 4), (1, 2)],
        ));
    }
}
