//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]

use std::cell::{Cell, UnsafeCell};
use std::mem;
use std::panic::{catch_unwind, panic_any, AssertUnwindSafe};
use std::sync::preempt::{check_poll_boundary_depth, clear_poison, depth};
use std::thread::{self, ThreadId};

thread_local! {
    static TLS_COUNTER: Cell<u64> = const { Cell::new(0) };
    static TLS_CELL: UnsafeCell<u64> = const { UnsafeCell::new(99) };
}

struct PtrWrap(*mut u64);

struct CellWrap<'a>(&'a Cell<u64>);

struct TidWrap(ThreadId);

struct RawStaticHolder(*mut u64);
unsafe impl Sync for RawStaticHolder {}

static PLAIN_STATIC: u64 = 42;
static RAW_STATIC: RawStaticHolder = RawStaticHolder(std::ptr::null_mut());

struct TlsDropGuard {
    delta: u64,
}

impl TlsDropGuard {
    fn new(delta: u64) -> Self {
        Self { delta }
    }
}

impl Drop for TlsDropGuard {
    fn drop(&mut self) {
        TLS_COUNTER.with(|c| {
            assert!(depth() > 0);
            c.set(c.get() + self.delta);
        });
    }
}

struct WrappedTlsDrop {
    _inner: Option<TlsDropGuard>,
}

struct EvilSendGuard(*mut u64);
unsafe impl Send for EvilSendGuard {}

impl Drop for EvilSendGuard {
    fn drop(&mut self) {
        if !self.0.is_null() {
            unsafe {
                *self.0 += 1;
            }
        }
    }
}

#[inline(never)]
fn takes_ptr_wrap(w: PtrWrap) -> (u64, bool) {
    let was_deferred = depth() > 0;
    let val = unsafe { *w.0 };
    (val, was_deferred)
}

#[inline(never)]
fn takes_cell_wrap(w: CellWrap<'_>) -> bool {
    let was_deferred = depth() > 0;
    let _ = w.0.get();
    was_deferred
}

#[inline(never)]
fn takes_tid_wrap(w: TidWrap, other: ThreadId) -> (bool, bool) {
    let was_deferred = depth() > 0;
    (w.0 == other, was_deferred)
}

#[inline(never)]
fn check_tid_wrap() {
    let tid = thread::current().id();
    let (same_tid, tid_deferred) = takes_tid_wrap(TidWrap(tid), tid);
    assert!(same_tid);
    assert!(tid_deferred);
}

#[inline(never)]
fn reads_plain_static() -> (u64, bool) {
    let val = PLAIN_STATIC;
    let was_deferred = depth() > 0;
    (val, was_deferred)
}

#[inline(never)]
fn reads_raw_static() -> (bool, bool) {
    let p = RAW_STATIC.0;
    let was_deferred = depth() > 0;
    (p.is_null(), was_deferred)
}

#[inline(never)]
fn explicit_mem_drop_vec() -> bool {
    let v = vec![1.0_f64, 2.0, 3.0];
    let before = depth() > 0;
    mem::drop(v);
    let after = depth() > 0;
    before || after
}

#[inline(never)]
fn explicit_mem_drop_tls_guard() {
    let g = WrappedTlsDrop { _inner: Some(TlsDropGuard::new(5)) };
    mem::drop(g);
    assert_eq!(depth(), 0);
}

#[inline(never)]
fn generic_observe_ref<T>(value: &T) -> bool {
    let _ = std::hint::black_box(value);
    depth() > 0
}

#[inline(never)]
fn generic_drop_val<T>(value: T) -> bool {
    let before = depth() > 0;
    mem::drop(value);
    before
}

#[inline(never)]
fn generic_run_callable<F: FnMut()>(mut f: F) -> bool {
    let before = depth() > 0;
    f();
    before || depth() > 0
}

#[inline(never)]
extern "C-unwind" fn opaque_panicking_callback() {
    assert!(depth() > 0);
    TLS_COUNTER.with(|c| c.set(c.get() + 1));
    panic!("mono wrapper unwind");
}

#[inline(never)]
fn opaque_rust_tls_callback() {
    assert_eq!(depth(), 0);
    TLS_COUNTER.with(|c| {
        assert!(depth() > 0);
        c.set(c.get() + 2);
    });
}

#[inline(never)]
extern "C" fn opaque_extern_tls_callback() {
    assert!(depth() > 0);
    TLS_COUNTER.with(|c| c.set(c.get() + 2));
}

fn main() {
    let (val, ptr_deferred) = TLS_CELL.with(|cell| takes_ptr_wrap(PtrWrap(cell.get())));
    assert_eq!(val, 99);
    assert!(ptr_deferred);
    assert_eq!(depth(), 0);

    let cell = Cell::new(7_u64);
    assert!(!takes_cell_wrap(CellWrap(&cell)));
    assert_eq!(depth(), 0);

    check_tid_wrap();
    assert_eq!(depth(), 0);

    let (plain_val, plain_deferred) = reads_plain_static();
    assert_eq!(plain_val, 42);
    assert!(!plain_deferred);
    assert_eq!(depth(), 0);

    let (is_null, raw_static_deferred) = reads_raw_static();
    assert!(is_null);
    assert!(!raw_static_deferred);
    assert_eq!(depth(), 0);

    assert!(!explicit_mem_drop_vec());
    assert_eq!(depth(), 0);

    explicit_mem_drop_tls_guard();
    assert_eq!(TLS_COUNTER.with(Cell::get), 5);
    assert_eq!(depth(), 0);

    // Generic monomorphization refinement for `RequiresFreeze` / provenance.
    let plain = 123_u64;
    assert!(!generic_observe_ref(&plain));
    assert!(!generic_observe_ref(&cell));
    assert!(!generic_observe_ref(&PtrWrap(std::ptr::null_mut())));
    assert_eq!(depth(), 0);

    // Generic monomorphization refinement for `RequiresPreemptibleDrop`.
    // `TlsDropGuard::drop` itself asserts `depth() > 0` inside its `TLS_COUNTER.with(...)` block.
    assert!(!generic_drop_val(vec![1.0_f64, 2.0_f64]));
    assert!(!generic_drop_val(TlsDropGuard::new(3)));
    assert_eq!(TLS_COUNTER.with(Cell::get), 8);
    assert_eq!(depth(), 0);

    // Generic monomorphization refinement for `DependsOnCallable`.
    let mut sum = 0_u64;
    assert!(!generic_run_callable(|| {
        sum += 1;
    }));
    assert_eq!(sum, 1);
    // A self-contained TLS closure defers inside its own body without requiring caller wrapping.
    assert!(!generic_run_callable(|| {
        TLS_COUNTER.with(|c| c.set(c.get() + 2));
    }));
    assert_eq!(TLS_COUNTER.with(Cell::get), 10);
    // A Rustic `fn()` pointer is callee-wrapped if needed, so the generic caller stays preemptible.
    let fn_ptr: fn() = opaque_rust_tls_callback;
    assert!(!generic_run_callable(fn_ptr));
    assert_eq!(TLS_COUNTER.with(Cell::get), 12);
    assert_eq!(depth(), 0);

    // A non-Rustic `extern "C" fn()` pointer defers around the call (`opaque_extern_tls_callback`
    // asserts `depth() > 0` inside) while keeping the surrounding generic caller preemptible.
    let extern_fn_ptr: extern "C" fn() = opaque_extern_tls_callback;
    assert!(!generic_run_callable(extern_fn_ptr));
    assert_eq!(TLS_COUNTER.with(Cell::get), 14);
    assert_eq!(depth(), 0);

    // Unwinding out of a mono-wrapped generic must balance enter/exit.
    let panic_fn_ptr: extern "C-unwind" fn() = opaque_panicking_callback;
    let unwound = catch_unwind(AssertUnwindSafe(|| {
        generic_run_callable(panic_fn_ptr);
    }));
    assert!(unwound.is_err());
    assert_eq!(TLS_COUNTER.with(Cell::get), 15);
    assert_eq!(depth(), 0);

    // Escaping a TLS-derived guard via `panic_any` must poison the context.
    let escaped = catch_unwind(AssertUnwindSafe(|| {
        let ptr = TLS_CELL.with(|cell| cell.get());
        panic_any(EvilSendGuard(ptr));
    }));
    assert!(escaped.is_err());
    assert!(check_poll_boundary_depth().1);
    drop(escaped);
    assert!(clear_poison());
    assert!(!check_poll_boundary_depth().1);
    assert_eq!(depth(), 0);
}
