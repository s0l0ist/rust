//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]

use std::cell::Cell;
use std::sync::preempt::{check_poll_boundary_depth, clear_poison, depth};

thread_local! {
    static TLS_VAL: Cell<u64> = const { Cell::new(10) };
    static TLS_RUNS: Cell<u64> = const { Cell::new(0) };
}

trait Runner {
    fn run(&self) -> u64;
}

struct PreemptibleRunner(u64);
impl Runner for PreemptibleRunner {
    #[inline(never)]
    fn run(&self) -> u64 {
        assert_eq!(depth(), 0);
        self.0 + 1
    }
}

struct CellRunner(Cell<u64>);
impl Runner for CellRunner {
    #[inline(never)]
    fn run(&self) -> u64 {
        assert_eq!(depth(), 0);
        self.0.set(self.0.get() + 1);
        self.0.get()
    }
}

struct TlsRunner(u64);
impl Runner for TlsRunner {
    #[inline(never)]
    fn run(&self) -> u64 {
        TLS_RUNS.with(|runs| {
            assert!(depth() > 0);
            runs.set(runs.get() + self.0);
            runs.get()
        })
    }
}

struct PreemptibleDrop(u64, bool);
impl Drop for PreemptibleDrop {
    #[inline(never)]
    fn drop(&mut self) {
        assert_eq!(depth() > 0, self.1);
        std::hint::black_box(self.0);
    }
}

struct TlsDrop(u64);
impl Drop for TlsDrop {
    #[inline(never)]
    fn drop(&mut self) {
        TLS_VAL.with(|c| {
            assert!(depth() > 0);
            c.set(c.get() + self.0);
        });
    }
}

#[inline(never)]
fn leaking_tls_ptr() -> *mut u64 {
    TLS_VAL.with(|c| c.as_ptr())
}

#[inline(never)]
fn preemptible_fn(x: u64) -> u64 {
    assert_eq!(depth(), 0);
    x * 2
}

#[inline(never)]
fn ffi_returned_target(x: u64) -> u64 {
    assert!(depth() > 0);
    x * 3
}

#[inline(never)]
#[allow(improper_ctypes_definitions)]
extern "C" fn returns_rust_fn_ptr() -> fn(u64) -> u64 {
    ffi_returned_target
}

#[inline(never)]
fn observe_ffi_returned_fn_ptr() -> bool {
    let f = returns_rust_fn_ptr();
    let before = depth() > 0;
    assert_eq!(f(3), 9);
    before
}

#[inline(never)]
fn call_dyn_fn(f: &(dyn Fn() -> (usize, bool) + Sync)) -> (usize, bool) {
    f()
}

#[inline(never)]
fn call_box_dyn_fn_once(f: Box<dyn FnOnce() -> (usize, bool)>) -> (usize, bool) {
    f()
}

fn main() {
    assert_eq!(check_poll_boundary_depth(), (0, false));

    // Preemptible trait object method runs at depth == 0.
    let r1: Box<dyn Runner> = Box::new(PreemptibleRunner(41));
    assert_eq!(r1.run(), 42);
    assert_eq!(depth(), 0);

    // Hazardous trait object method is callee-wrapped via PreemptIndirect shim.
    let r2: Box<dyn Runner> = Box::new(TlsRunner(5));
    assert_eq!(r2.run(), 5);
    assert_eq!(depth(), 0);
    assert_eq!(TLS_RUNS.with(Cell::get), 5);

    let r3: Box<dyn Runner> = Box::new(CellRunner(Cell::new(5)));
    assert_eq!(r3.run(), 6);
    assert_eq!(depth(), 0);
    assert_eq!(check_poll_boundary_depth(), (0, false));

    // Direct concrete drop of a preemptible type runs at depth == 0.
    let concrete = PreemptibleDrop(3, false);
    drop(concrete);
    assert_eq!(depth(), 0);

    // Vtable Drop for `Box<dyn Any>` holding a preemptible type runs at depth == 0.
    let d1: Box<dyn std::any::Any> = Box::new(PreemptibleDrop(7, false));
    drop(d1);
    assert_eq!(depth(), 0);

    let d2: Box<dyn std::any::Any> = Box::new(TlsDrop(4));
    drop(d2);
    assert_eq!(TLS_VAL.with(Cell::get), 14);
    assert_eq!(depth(), 0);

    // Passing `&dyn Fn` and `Box<dyn FnOnce>` parameters does not taint or defer
    // preemptible callees.
    assert_eq!(call_dyn_fn(&|| check_poll_boundary_depth()), (0, false));
    assert_eq!(call_box_dyn_fn_once(Box::new(|| check_poll_boundary_depth())), (0, false));
    assert_eq!(check_poll_boundary_depth(), (0, false));

    // Spawned threads and their spawning caller stay unpoisoned at depth == 0.
    let spawned = std::thread::spawn(|| check_poll_boundary_depth()).join().unwrap();
    assert_eq!(spawned, (0, false));
    assert_eq!(check_poll_boundary_depth(), (0, false));

    // Indirect target with post-call obligation poisons via PreemptIndirect shim.
    let leak_fn: fn() -> *mut u64 = leaking_tls_ptr;
    let ptr = leak_fn();
    assert!(!ptr.is_null());
    assert!(check_poll_boundary_depth().1);
    assert!(clear_poison());
    assert!(!check_poll_boundary_depth().1);
    assert_eq!(depth(), 0);

    // Direct Rust function pointer to a preemptible function runs at depth == 0.
    let ok_fn: fn(u64) -> u64 = preemptible_fn;
    assert_eq!(ok_fn(21), 42);
    assert_eq!(depth(), 0);

    // Function pointer returned from FFI is tainted Unknown and defers around the call
    // (`ffi_returned_target` asserts `depth() > 0` inside) while keeping the caller preemptible.
    assert!(!observe_ffi_returned_fn_ptr());
    assert_eq!(depth(), 0);
}
