//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::preempt::depth;

struct RawLock {
    locked: AtomicBool,
}

impl RawLock {
    const fn new() -> Self {
        Self { locked: AtomicBool::new(false) }
    }

    #[inline(never)]
    fn same_field_critical_section(&self) -> usize {
        while self.locked.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed).is_err() {
            std::hint::spin_loop();
        }
        let inside = depth();
        self.locked.store(false, Ordering::Release);
        inside
    }

    #[inline(never)]
    fn start_phase(&self, slot: &mut usize) -> bool {
        if self.locked.compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed).is_ok() {
            *slot = 7;
            true
        } else {
            false
        }
    }

    #[inline(never)]
    fn finish_phase(&self, slot: &mut usize) -> usize {
        let out = *slot;
        self.locked.store(false, Ordering::Release);
        out
    }

    #[inline(never)]
    fn two_phase_critical_section(&self) -> (usize, usize) {
        let mut slot = 0usize;
        assert!(self.start_phase(&mut slot));
        let between = depth();
        let out = self.finish_phase(&mut slot);
        (between, out)
    }

    #[inline(never)]
    fn sequential_sections_leave_middle_loop_preemptible(&self) -> (usize, usize, usize) {
        let mut slot = 0usize;
        assert!(self.start_phase(&mut slot));
        let first = depth();
        let _ = self.finish_phase(&mut slot);

        let mut middle = 0usize;
        for i in 0..8 {
            middle = middle.max(depth());
            std::hint::black_box(i);
        }

        assert!(self.start_phase(&mut slot));
        let second = depth();
        let _ = self.finish_phase(&mut slot);
        (first, middle, second)
    }
}

struct DisjointMetrics {
    started: AtomicUsize,
    finished: AtomicUsize,
}

#[inline(never)]
fn disjoint_fields_stay_preemptible(metrics: &DisjointMetrics) -> usize {
    metrics.started.fetch_add(1, Ordering::AcqRel);
    let mut max_depth = 0usize;
    for i in 0..8 {
        max_depth = max_depth.max(depth());
        std::hint::black_box(i);
    }
    metrics.finished.fetch_add(1, Ordering::Release);
    max_depth
}

#[inline(never)]
fn arc_downgrade_loop_stays_preemptible(shared: &Arc<u64>) -> usize {
    let weak = Arc::downgrade(shared);
    let mut max_depth = 0usize;
    for i in 0..8 {
        max_depth = max_depth.max(depth());
        std::hint::black_box(i);
    }
    drop(weak);
    max_depth
}

fn main() {
    let lock = RawLock::new();
    assert!(lock.same_field_critical_section() > 0);
    assert_eq!(depth(), 0);

    let (between, out) = lock.two_phase_critical_section();
    assert!(between > 0);
    assert_eq!(out, 7);
    assert_eq!(depth(), 0);

    let (first, middle, second) = lock.sequential_sections_leave_middle_loop_preemptible();
    assert!(first > 0);
    assert_eq!(middle, 0);
    assert!(second > 0);
    assert_eq!(depth(), 0);

    let metrics = DisjointMetrics {
        started: AtomicUsize::new(0),
        finished: AtomicUsize::new(0),
    };
    assert_eq!(disjoint_fields_stay_preemptible(&metrics), 0);
    assert_eq!(depth(), 0);

    let shared = Arc::new(99_u64);
    assert_eq!(arc_downgrade_loop_stays_preemptible(&shared), 0);
    assert_eq!(depth(), 0);
}
