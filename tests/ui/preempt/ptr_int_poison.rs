//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]

use std::cell::Cell;
use std::sync::preempt::{check_poll_boundary_depth, clear_poison, depth};

thread_local! {
    static TLS_VALUE: Cell<u64> = const { Cell::new(20) };
}

fn launder_tls_pointer() {
    let ptr = TLS_VALUE.with(|cell| cell.as_ptr());
    let address = ptr as usize;
    let laundered = address as *mut u64;
    unsafe {
        *laundered += 1;
    }
}

fn main() {
    launder_tls_pointer();
    let (_, poisoned) = check_poll_boundary_depth();
    assert!(poisoned);
    assert!(clear_poison());
    assert!(!check_poll_boundary_depth().1);
    assert_eq!(TLS_VALUE.with(Cell::get), 21);
    assert_eq!(depth(), 0);
}
