//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]

use std::cell::{Cell, RefCell};
use std::sync::preempt::{check_poll_boundary_depth, depth};

#[derive(Clone, Copy)]
struct CopyThreadSlot {
    index: usize,
}

thread_local! {
    static THREAD_SLOT: Cell<Option<CopyThreadSlot>> = const { Cell::new(None) };
    static PLAIN_NUMBER: Cell<u64> = const { Cell::new(42) };
}

#[inline(never)]
fn current_slot() -> CopyThreadSlot {
    THREAD_SLOT.with(|cell| {
        if let Some(slot) = cell.get() {
            slot
        } else {
            let slot = CopyThreadSlot { index: 0 };
            cell.set(Some(slot));
            slot
        }
    })
}

struct FakeThreadLocal<T> {
    slots: Vec<T>,
}

unsafe impl<T: Send> Sync for FakeThreadLocal<T> {}

impl<T> FakeThreadLocal<T> {
    #[inline(never)]
    fn get_slot(&self) -> &T {
        let slot = current_slot();
        &self.slots[slot.index]
    }

    #[inline(always)]
    fn get_slot_inline(&self) -> &T {
        let slot = current_slot();
        &self.slots[slot.index]
    }
}

#[inline(never)]
fn observe_depth_during_push(stack: &mut Vec<u64>, val: u64, seen: &mut usize) {
    *seen = depth();
    stack.push(val);
}

#[inline(never)]
fn observe_depth_during_cell(cell: &Cell<u64>, val: u64, seen: &mut usize) {
    *seen = depth();
    cell.set(cell.get().wrapping_add(val));
}

#[inline(never)]
fn registry_enter_like(tl: &FakeThreadLocal<RefCell<Vec<u64>>>, val: u64) -> (usize, usize) {
    let mut inside = 0;
    {
        let mut guard = tl.get_slot().borrow_mut();
        observe_depth_during_push(&mut guard, val, &mut inside);
    }
    let after = depth();
    (inside, after)
}

#[inline(never)]
fn registry_enter_inlined(tl: &FakeThreadLocal<RefCell<Vec<u64>>>, val: u64) -> (usize, usize) {
    let mut inside = 0;
    {
        let mut guard = tl.get_slot_inline().borrow_mut();
        observe_depth_during_push(&mut guard, val, &mut inside);
    }
    let after = depth();
    (inside, after)
}

#[inline(never)]
fn cell_pool_like(tl: &FakeThreadLocal<Cell<u64>>, val: u64) -> (usize, usize) {
    let mut inside = 0;
    {
        let cell = tl.get_slot();
        observe_depth_during_cell(cell, val, &mut inside);
    }
    let after = depth();
    (inside, after)
}

#[inline(never)]
fn plain_tls_number_stays_preemptible() -> (u64, usize) {
    let n = PLAIN_NUMBER.with(|c| c.get());
    let d = depth();
    (n, d)
}

fn main() {
    let refcell_tl = FakeThreadLocal { slots: vec![RefCell::new(Vec::new())] };
    let (inside_rc, after_rc) = registry_enter_like(&refcell_tl, 7);
    assert!(inside_rc >= 1, "RefMut borrow from TLS-indexed pool must defer preemption");
    assert_eq!(after_rc, 0, "deferral must exit after RefMut drops");

    let (inside_inlined, after_inlined) = registry_enter_inlined(&refcell_tl, 9);
    assert!(inside_inlined >= 1, "inlined RefMut borrow must defer preemption");
    assert_eq!(after_inlined, 0, "deferral must exit after inlined RefMut drops");
    assert_eq!(refcell_tl.slots[0].borrow().as_slice(), &[7, 9]);

    let cell_tl = FakeThreadLocal { slots: vec![Cell::new(10)] };
    let (inside_cell, after_cell) = cell_pool_like(&cell_tl, 5);
    assert!(inside_cell >= 1, "&Cell from TLS-indexed pool must defer preemption");
    assert_eq!(after_cell, 0, "deferral must exit after &Cell borrow ends");
    assert_eq!(cell_tl.slots[0].get(), 15);

    let (n, d) = plain_tls_number_stays_preemptible();
    assert_eq!(n, 42);
    assert_eq!(d, 0, "plain Copy number from LocalKey<Cell<u64>> must stay preemptible");

    check_poll_boundary_depth();
}
