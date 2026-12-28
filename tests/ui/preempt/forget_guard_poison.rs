//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]

use std::cell::Cell;
use std::mem::{self, ManuallyDrop};
use std::sync::preempt::{check_poll_boundary_depth, clear_poison, depth, DeferGuard};

thread_local! {
    static TLS_VALUE: Cell<u64> = const { Cell::new(30) };
}

struct TlsHandle(*mut u64);

fn forgotten_tls_handle() {
    let handle = TlsHandle(TLS_VALUE.with(|cell| cell.as_ptr()));
    let _address = handle.0;
    mem::forget(handle);
}

fn manually_dropped_tls_handle() {
    let handle = TlsHandle(TLS_VALUE.with(|cell| cell.as_ptr()));
    let _handle = ManuallyDrop::new(handle);
}

fn main() {
    forgotten_tls_handle();
    assert!(check_poll_boundary_depth().1);
    assert!(clear_poison());
    assert!(!check_poll_boundary_depth().1);

    manually_dropped_tls_handle();
    assert!(check_poll_boundary_depth().1);
    assert!(clear_poison());
    assert!(!check_poll_boundary_depth().1);

    mem::forget(DeferGuard::new());
    assert!(depth() > 0);
    assert!(check_poll_boundary_depth().1);
    assert!(clear_poison());
    assert!(!check_poll_boundary_depth().1);
}
