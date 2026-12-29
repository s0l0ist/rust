use std::collections::BTreeMap;

use rustc_abi::{FieldIdx, VariantIdx};
use rustc_hir::def_id::DefId;
use rustc_index::bit_set::DenseBitSet;
use rustc_middle::middle::preempt::PreemptTyProps;
use rustc_middle::mir::*;
use rustc_middle::ty::{Ty, TyCtxt, TypingEnv};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum SyncTargetBase {
    Arg(u8),
    Local(Local),
    Static(DefId, u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum SyncTargetStep {
    Field(FieldIdx),
    Variant(VariantIdx),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct SyncTarget {
    pub(crate) base: SyncTargetBase,
    pub(crate) steps: [Option<SyncTargetStep>; 4],
    pub(crate) step_len: u8,
    /// When true (for lowered `ty::Coroutine` state roots), a root-only target
    /// (`step_len == 0`) does not prefix-match projected sibling locals.
    pub(crate) exact_root: bool,
}

impl SyncTarget {
    pub(crate) const fn new(base: SyncTargetBase) -> Self {
        Self { base, steps: [None; 4], step_len: 0, exact_root: false }
    }

    pub(crate) const fn new_exact_root(base: SyncTargetBase) -> Self {
        Self { base, steps: [None; 4], step_len: 0, exact_root: true }
    }

    #[cfg(test)]
    pub(crate) fn with_field(mut self, field: FieldIdx) -> Self {
        self.push_field(field);
        self
    }

    #[cfg(test)]
    pub(crate) fn with_variant(mut self, variant: VariantIdx) -> Self {
        self.push_variant(variant);
        self
    }

    pub(crate) fn push_field(&mut self, field: FieldIdx) {
        let idx = self.step_len as usize;
        if idx < self.steps.len() {
            self.steps[idx] = Some(SyncTargetStep::Field(field));
            self.step_len += 1;
        }
    }

    pub(crate) fn push_variant(&mut self, variant: VariantIdx) {
        let idx = self.step_len as usize;
        if idx < self.steps.len() {
            self.steps[idx] = Some(SyncTargetStep::Variant(variant));
            self.step_len += 1;
        }
    }

    pub(crate) fn matches(self, other: Self) -> bool {
        if self.base != other.base {
            return false;
        }
        if (self.exact_root || other.exact_root) && (self.step_len == 0) != (other.step_len == 0) {
            return false;
        }
        let shared = self.step_len.min(other.step_len) as usize;
        (0..shared).all(|idx| self.steps[idx] == other.steps[idx])
    }
}

pub(crate) struct SyncRegionResult {
    pub(crate) deferred_blocks: DenseBitSet<BasicBlock>,
    pub(crate) self_contained_sync_section: bool,
}

pub(crate) fn ty_is_excluded_refcount_wrapper<'tcx>(
    tcx: TyCtxt<'tcx>,
    _env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
) -> bool {
    ty.preempt_ty_props(tcx).contains(PreemptTyProps::IS_REFCOUNT_WRAPPER)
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
            if !reached_pure_release {
                continue;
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
        .map(|block| {
            // Do not bridge raw acquire-to-release critical sections across
            // coroutine `.await` (`Yield`) boundaries; guards retained across
            // `Poll::Pending` are tracked directly by `guard_owned` (`INV-R6`).
            if matches!(block.terminator.kind, TerminatorKind::Yield { .. }) {
                Vec::new()
            } else {
                block.terminator.successors().collect()
            }
        })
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
        if matches!(body.basic_blocks[block].terminator.kind, TerminatorKind::Yield { .. }) {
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
        .map(|block| {
            matches!(
                block.terminator.kind,
                TerminatorKind::Return | TerminatorKind::TailCall { .. }
            )
        })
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

fn has_unacquired_sync_release_over_edges(
    is_cleanup: &[bool],
    succs: &[Vec<BasicBlock>],
    sync_acquire_blocks: &DenseBitSet<BasicBlock>,
    unacquired_candidate_releases: &DenseBitSet<BasicBlock>,
    paired_releases: &[(BasicBlock, BasicBlock)],
) -> bool {
    let mut paired_acquire_blocks = DenseBitSet::new_empty(succs.len());
    let mut paired_release_blocks = DenseBitSet::new_empty(succs.len());
    for &(acq_bb, rel_bb) in paired_releases {
        if !is_cleanup[acq_bb.index()] && !is_cleanup[rel_bb.index()] {
            paired_acquire_blocks.insert(acq_bb);
            paired_release_blocks.insert(rel_bb);
        }
    }

    if unacquired_candidate_releases
        .iter()
        .filter(|&rel_bb| !is_cleanup[rel_bb.index()])
        .all(|rel_bb| {
            paired_release_blocks.contains(rel_bb) || paired_acquire_blocks.contains(rel_bb)
        })
    {
        return false;
    }

    let start = BasicBlock::from_usize(0);
    if is_cleanup[start.index()] {
        return false;
    }
    let mut visited = DenseBitSet::new_empty(succs.len());
    visited.insert(start);
    let mut stack = vec![start];
    while let Some(bb) = stack.pop() {
        if unacquired_candidate_releases.contains(bb)
            && !paired_release_blocks.contains(bb)
            && !paired_acquire_blocks.contains(bb)
        {
            return true;
        }
        if sync_acquire_blocks.contains(bb) && !paired_acquire_blocks.contains(bb) {
            continue;
        }
        for &successor in &succs[bb.index()] {
            if !is_cleanup[successor.index()] && visited.insert(successor) {
                stack.push(successor);
            }
        }
    }
    false
}

pub(crate) fn has_unacquired_sync_release(
    body: &Body<'_>,
    sync_acquire_blocks: &DenseBitSet<BasicBlock>,
    unacquired_candidate_releases: &DenseBitSet<BasicBlock>,
    paired_releases: &[(BasicBlock, BasicBlock)],
) -> bool {
    let is_cleanup: Vec<_> = body.basic_blocks.iter().map(|block| block.is_cleanup).collect();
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
    has_unacquired_sync_release_over_edges(
        &is_cleanup,
        &succs,
        sync_acquire_blocks,
        unacquired_candidate_releases,
        paired_releases,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::preempt::intrinsics::is_atomic_rmw;

    fn blocks(count: usize, indices: &[usize]) -> DenseBitSet<BasicBlock> {
        let mut result = DenseBitSet::new_empty(count);
        for &index in indices {
            result.insert(BasicBlock::from_usize(index));
        }
        result
    }

    fn unacquired_release(
        succs: &[&[usize]],
        acquire: &[usize],
        candidates: &[usize],
        paired: &[(usize, usize)],
    ) -> bool {
        let edges: Vec<Vec<_>> = succs
            .iter()
            .map(|targets| targets.iter().map(|&target| BasicBlock::from_usize(target)).collect())
            .collect();
        let pairs: Vec<_> = paired
            .iter()
            .map(|&(a, r)| (BasicBlock::from_usize(a), BasicBlock::from_usize(r)))
            .collect();
        has_unacquired_sync_release_over_edges(
            &vec![false; edges.len()],
            &edges,
            &blocks(edges.len(), acquire),
            &blocks(edges.len(), candidates),
            &pairs,
        )
    }

    #[test]
    fn sync_target_multi_field_distinguishes_nested_siblings() {
        let base = SyncTargetBase::Local(Local::from_usize(1));
        let field_0 = FieldIdx::from_u32(0);
        let field_1 = FieldIdx::from_u32(1);
        let root = SyncTarget::new(base);
        let inner = root.with_field(field_0);
        let nested_a = inner.with_field(field_0);
        let nested_b = inner.with_field(field_1);

        assert!(!nested_a.matches(nested_b));
        assert!(inner.matches(nested_a));
        assert!(root.matches(nested_a));
    }

    #[test]
    fn sync_target_variant_and_exact_root_isolate_coroutine_fields() {
        let root = SyncTarget::new_exact_root(SyncTargetBase::Arg(0));
        let tx = root.with_variant(VariantIdx::from_u32(3)).with_field(FieldIdx::from_u32(0));
        let rx = root.with_variant(VariantIdx::from_u32(3)).with_field(FieldIdx::from_u32(1));
        let other_variant_field0 =
            root.with_variant(VariantIdx::from_u32(4)).with_field(FieldIdx::from_u32(0));
        let tx_inner = tx.with_field(FieldIdx::from_u32(0));

        assert!(!root.matches(tx));
        assert!(!tx.matches(root));
        assert!(!tx.matches(rx));
        assert!(!tx.matches(other_variant_field0));
        assert!(tx.matches(tx_inner));
        assert!(tx_inner.matches(tx));
    }

    #[test]
    fn unacquired_release_plain_unlock_returns_true() {
        assert!(unacquired_release(&[&[1], &[]], &[], &[1], &[]));
    }

    #[test]
    fn unacquired_release_paired_internal_lock_returns_false() {
        assert!(!unacquired_release(&[&[1], &[]], &[0], &[1], &[(0, 1)]));
    }

    #[test]
    fn unacquired_release_after_paired_queue_lock_returns_true() {
        assert!(unacquired_release(&[&[1], &[2], &[]], &[0], &[2], &[(0, 1)]));
    }

    #[test]
    fn unacquired_release_after_unpaired_acquire_returns_false() {
        assert!(!unacquired_release(&[&[1], &[2], &[]], &[1], &[2], &[]));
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

    #[test]
    fn paired_acqrel_acquire_does_not_count_as_unacquired_release() {
        assert!(!unacquired_release(&[&[1], &[]], &[0], &[0, 1], &[(0, 1)]));
    }

    #[test]
    fn acqrel_without_subsequent_pure_release_does_not_defer_unrelated_deref() {
        let result = region(&[&[1], &[2], &[]], &[0], &[0], &[2], false);
        assert!(result.deferred_blocks.is_empty());
        assert!(!result.self_contained_sync_section);
    }
}
