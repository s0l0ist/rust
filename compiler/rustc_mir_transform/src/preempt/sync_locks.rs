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
        if steps > 64 {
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
        if steps > 64 {
            break;
        }
        match cur.kind() {
            ty::Ref(_, inner, _) | ty::RawPtr(inner, _) | ty::Pat(inner, _) => pending.push(inner),
            ty::Tuple(elems) => pending.extend(elems.iter()),
            ty::Adt(adt, args) => {
                if adt.is_phantom_data()
                    || adt.is_unsafe_cell()
                    || adt.is_manually_drop()
                    || adt.is_union()
                {
                    continue;
                }
                if adt.is_box()
                    || tcx.is_diagnostic_item(sym::Arc, adt.did())
                    || tcx.is_diagnostic_item(sym::Rc, adt.did())
                    || tcx.is_lang_item(adt.did(), rustc_attr_ir::LangItem::NonNull)
                {
                    if let Some(elem) = args.types().next()
                        && !matches!(elem.kind(), ty::Slice(..) | ty::Array(..))
                    {
                        pending.push(elem);
                    }
                    continue;
                }
                if !tcx.is_diagnostic_item(sym::Option, adt.did())
                    && !tcx.is_diagnostic_item(sym::Result, adt.did())
                    && !tcx.is_diagnostic_item(sym::Vec, adt.did())
                    && !def_id_in_core_sync_atomic(tcx, adt.did())
                    && adt_contains_sync_primitive(tcx, env, cur)
                {
                    out.insert(tcx.erase_and_anonymize_regions(cur));
                }
                if adt.is_struct() {
                    for field in adt.all_fields() {
                        if let Ok(field_ty) =
                            tcx.try_normalize_erasing_regions(env, field.ty(tcx, args))
                        {
                            pending.push(field_ty);
                        }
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
    if lock_adts.is_empty() {
        return false;
    }
    let mut pending = vec![(output_ty, true)];
    let mut seen = FxHashSet::default();
    let mut steps = 0usize;
    while let Some((cur, top_level)) = pending.pop() {
        if !seen.insert((cur, top_level)) {
            continue;
        }
        steps += 1;
        if steps > 64 {
            break;
        }
        match cur.kind() {
            ty::Ref(_, pointee, _) | ty::RawPtr(pointee, _) | ty::Pat(pointee, _) => {
                let mut inner = pointee;
                while let ty::Pat(next, _) = inner.kind() {
                    inner = next;
                }
                if matches!(inner.kind(), ty::Adt(..))
                    && lock_adts.contains(&tcx.erase_and_anonymize_regions(inner))
                {
                    return true;
                }
            }
            ty::Tuple(elems) => pending.extend(elems.iter().map(|elem| (elem, top_level))),
            ty::Adt(adt, args) => {
                if adt.is_phantom_data() || adt.is_unsafe_cell() || adt.is_union() {
                    continue;
                }
                if tcx.is_diagnostic_item(sym::Option, adt.did())
                    || tcx.is_diagnostic_item(sym::Result, adt.did())
                {
                    for field in adt.all_fields() {
                        if let Ok(field_ty) =
                            tcx.try_normalize_erasing_regions(env, field.ty(tcx, args))
                        {
                            pending.push((field_ty, top_level));
                        }
                    }
                    continue;
                }
                if tcx.is_diagnostic_item(sym::Arc, adt.did())
                    || tcx.is_diagnostic_item(sym::Rc, adt.did())
                {
                    if !top_level
                        && let Some(elem) = args.types().next()
                        && matches!(elem.kind(), ty::Adt(..))
                        && lock_adts.contains(&tcx.erase_and_anonymize_regions(elem))
                    {
                        return true;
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
                        pending.push((elem, top_level));
                    }
                    continue;
                }
                if top_level && input_adts.contains(&tcx.erase_and_anonymize_regions(cur)) {
                    continue;
                }
                for field in adt.all_fields() {
                    if let Ok(field_ty) =
                        tcx.try_normalize_erasing_regions(env, field.ty(tcx, args))
                    {
                        pending.push((field_ty, false));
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

    if !unsafe_deref.is_empty() {
        let mut reached_pure_release = false;
        let mut forward = acquire.clone();
        let mut stack: Vec<_> = acquire.iter().collect();
        while let Some(block) = stack.pop() {
            if release.contains(block) && !acquire.contains(block) {
                reached_pure_release = true;
                continue;
            }
            for &successor in &succs[block.index()] {
                if !is_cleanup[successor.index()] && forward.insert(successor) {
                    stack.push(successor);
                }
            }
        }

        let mut backward = unsafe_deref.clone();
        let mut stack: Vec<_> = unsafe_deref.iter().collect();
        while let Some(block) = stack.pop() {
            for &predecessor in &predecessors[block.index()] {
                if !is_cleanup[predecessor.index()]
                    && !(release.contains(predecessor) && !acquire.contains(predecessor))
                    && backward.insert(predecessor)
                {
                    stack.push(predecessor);
                }
            }
        }

        for block in 0..block_count {
            let block = BasicBlock::from_usize(block);
            if forward.contains(block) && backward.contains(block) {
                deferred_blocks.insert(block);
                if reached_pure_release && !output_ty_is_unit_or_bool {
                    self_contained_sync_section = true;
                }
            }
        }
    }

    if !paired_releases.is_empty() {
        let mut releases_by_acquire: BTreeMap<BasicBlock, Vec<BasicBlock>> = BTreeMap::new();
        for &(acq_bb, rel_bb) in paired_releases {
            if acq_bb != rel_bb && !is_cleanup[acq_bb.index()] && !is_cleanup[rel_bb.index()] {
                let entry = releases_by_acquire.entry(acq_bb).or_default();
                if !entry.contains(&rel_bb) {
                    entry.push(rel_bb);
                }
            }
        }
        for (acq_bb, rel_bbs) in releases_by_acquire {
            let mut forward = DenseBitSet::new_empty(block_count);
            forward.insert(acq_bb);
            let mut stack = vec![acq_bb];
            while let Some(block) = stack.pop() {
                if block != acq_bb && release.contains(block) && !acquire.contains(block) {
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
            for &rel_bb in &rel_bbs {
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
                    if release.contains(predecessor) && !acquire.contains(predecessor) {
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

fn has_unreleased_acquire_reaching_return_over_edges(
    is_cleanup: &[bool],
    succs: &[Vec<BasicBlock>],
    returns: &[bool],
    sync_acquire_blocks: &DenseBitSet<BasicBlock>,
    sync_release_blocks: &DenseBitSet<BasicBlock>,
) -> bool {
    if sync_acquire_blocks.is_empty() {
        return false;
    }
    let mut visited = DenseBitSet::new_empty(succs.len());
    let mut queue = Vec::new();
    for acquire in sync_acquire_blocks.iter() {
        if is_cleanup[acquire.index()] {
            continue;
        }
        if returns[acquire.index()] {
            return true;
        }
        for &successor in &succs[acquire.index()] {
            if !is_cleanup[successor.index()]
                && !sync_release_blocks.contains(successor)
                && visited.insert(successor)
            {
                queue.push(successor);
            }
        }
    }
    while let Some(block) = queue.pop() {
        if sync_release_blocks.contains(block) {
            continue;
        }
        if returns[block.index()] {
            return true;
        }
        for &successor in &succs[block.index()] {
            if !is_cleanup[successor.index()]
                && !sync_release_blocks.contains(successor)
                && visited.insert(successor)
            {
                queue.push(successor);
            }
        }
    }
    false
}

pub(crate) fn has_unreleased_acquire_reaching_return(
    body: &Body<'_>,
    sync_acquire_blocks: &DenseBitSet<BasicBlock>,
    sync_release_blocks: &DenseBitSet<BasicBlock>,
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

    fn unreleased(
        succs: &[&[usize]],
        returns: &[usize],
        acquire: &[usize],
        release: &[usize],
    ) -> bool {
        let edges: Vec<Vec<_>> = succs
            .iter()
            .map(|targets| targets.iter().map(|&target| BasicBlock::from_usize(target)).collect())
            .collect();
        let returns = (0..edges.len()).map(|index| returns.contains(&index)).collect::<Vec<_>>();
        has_unreleased_acquire_reaching_return_over_edges(
            &vec![false; edges.len()],
            &edges,
            &returns,
            &blocks(edges.len(), acquire),
            &blocks(edges.len(), release),
        )
    }

    #[test]
    fn unreleased_acquire_reaches_return_when_acquire_is_also_release() {
        assert!(unreleased(&[&[1], &[]], &[1], &[0], &[0]));
    }

    #[test]
    fn release_between_acquire_and_return_stops_path() {
        assert!(!unreleased(&[&[1], &[2], &[]], &[2], &[0], &[1]));
    }

    #[test]
    fn diamond_preserves_unreleased_branch_to_return() {
        assert!(unreleased(
            &[&[1, 2], &[3], &[5], &[4], &[], &[]],
            &[4, 5],
            &[0],
            &[3],
        ));
    }
}
