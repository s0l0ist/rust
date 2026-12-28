//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]

use std::cell::Cell;
use std::sync::preempt::depth;

thread_local! {
    static TLS_VAL: Cell<u64> = const { Cell::new(0) };
}

#[inline(never)]
fn check_preemptible_indirect() {
    assert_eq!(depth(), 0);
}

#[inline(never)]
fn check_task_private_cell_indirect(cell: &Cell<u64>) {
    assert_eq!(depth(), 0);
    cell.set(cell.get() + 1);
}

#[inline(never)]
fn check_tls_hazardous_indirect(cell: &Cell<u64>) {
    TLS_VAL.with(|tls| {
        assert!(depth() > 0);
        tls.set(tls.get() + 1);
        cell.set(cell.get() + 1);
    });
}

#[unsafe(no_mangle)]
extern "C" fn preempt_test_callback() {
    assert!(depth() > 0);
}

#[inline(never)]
extern "C" fn call_callback() {
    preempt_test_callback();
}

#[inline(never)]
fn check_thread_id_branch() {
    let current = std::thread::current().id();
    if current == std::thread::current().id() {
        assert!(depth() > 0);
    }
}

fn main() {
    let closure = || check_preemptible_indirect();
    let callback: &dyn Fn() = &closure;
    callback();
    assert_eq!(depth(), 0);

    let function: fn() = check_preemptible_indirect;
    function();
    assert_eq!(depth(), 0);

    let cell = Cell::new(0_u64);
    let hazard_closure = |c: &Cell<u64>| check_task_private_cell_indirect(c);
    let hazard_callback: &dyn Fn(&Cell<u64>) = &hazard_closure;
    hazard_callback(&cell);
    assert_eq!(cell.get(), 1);
    assert_eq!(depth(), 0);

    let hazard_fn: fn(&Cell<u64>) = check_task_private_cell_indirect;
    hazard_fn(&cell);
    assert_eq!(cell.get(), 2);
    assert_eq!(depth(), 0);

    let tls_closure = |c: &Cell<u64>| check_tls_hazardous_indirect(c);
    let tls_callback: &dyn Fn(&Cell<u64>) = &tls_closure;
    tls_callback(&cell);
    assert_eq!(depth(), 0);

    let tls_fn: fn(&Cell<u64>) = check_tls_hazardous_indirect;
    tls_fn(&cell);
    assert_eq!(cell.get(), 4);
    assert_eq!(TLS_VAL.with(Cell::get), 2);
    assert_eq!(depth(), 0);

    let extern_fn: extern "C" fn() = preempt_test_callback;
    extern_fn();
    assert_eq!(depth(), 0);

    check_thread_id_branch();
    assert_eq!(depth(), 0);

    call_callback();
    assert_eq!(depth(), 0);
}
