//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]
#![feature(preempt_uninstrumented)]

use std::cell::Cell;
use std::mem;
use std::sync::preempt::{check_poll_boundary_depth, clear_poison, depth};

thread_local! {
    static TLS_VALUE: Cell<u64> = const { Cell::new(17) };
}

struct TlsPtr(*mut u64);

#[cold]
#[inline(never)]
fn cold_poison_leaf() -> (usize, bool) {
    let handle = TlsPtr(TLS_VALUE.with(Cell::as_ptr));
    let _ = handle.0;
    mem::forget(handle);
    check_poll_boundary_depth()
}

#[inline(never)]
fn cold_branch(cold: bool, leaf: fn() -> (usize, bool)) -> (usize, bool) {
    if cold { leaf() } else { check_poll_boundary_depth() }
}

#[inline(never)]
fn cold_branch_direct(cold: bool) -> (usize, bool) {
    if cold { cold_poison_leaf() } else { check_poll_boundary_depth() }
}

#[preempt_uninstrumented(trampoline)]
#[inline(never)]
fn tls_slot_trampoline<R>(f: impl FnOnce() -> R) -> R {
    f()
}

#[inline(never)]
fn capture_tls_pointer(slot: &mut *mut u64) {
    tls_slot_trampoline(|| {
        *slot = TLS_VALUE.with(Cell::as_ptr);
    });
}

fn assert_clean() {
    assert_eq!(depth(), 0);
    assert_eq!(check_poll_boundary_depth(), (0, false));
}

fn main() {
    let leaf: fn() -> (usize, bool) = cold_poison_leaf;

    assert_eq!(cold_branch(false, leaf), (0, false));
    assert_clean();

    let indirect: fn(bool, fn() -> (usize, bool)) -> (usize, bool) = cold_branch;
    assert_eq!(indirect(false, leaf), (0, false));
    assert_clean();

    // Direct call and reified fn-pointer call to a function with a cold
    // self-instrumented poison leaf must keep the hot path unpoisoned at depth 0.
    assert_eq!(cold_branch_direct(false), (0, false));
    assert_clean();
    let indirect_direct: fn(bool) -> (usize, bool) = cold_branch_direct;
    assert_eq!(indirect_direct(false), (0, false));
    assert_clean();

    let (_, poisoned) = cold_branch(true, leaf);
    assert!(poisoned);
    assert!(check_poll_boundary_depth().1);
    assert!(clear_poison());
    assert_clean();

    let mut slot = std::ptr::null_mut();
    capture_tls_pointer(&mut slot);
    assert!(!slot.is_null());
    let while_live = depth();
    let _ = std::hint::black_box(slot);
    assert!(while_live >= 1);
    slot = std::ptr::null_mut();
    assert!(slot.is_null());
    assert_clean();
}
