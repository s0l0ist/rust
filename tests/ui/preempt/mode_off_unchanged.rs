//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=off

#![feature(preempt)]

use std::cell::Cell;
use std::sync::preempt::{check_poll_boundary_depth, depth};

thread_local! {
    static TLS_VALUE: Cell<u64> = const { Cell::new(50) };
}

#[unsafe(no_mangle)]
extern "C" fn preempt_mode_off_callback() {
    assert_eq!(depth(), 0);
}

fn tls_pointer() -> *mut u64 {
    TLS_VALUE.with(|cell| cell.as_ptr())
}

fn main() {
    preempt_mode_off_callback();
    let ptr = tls_pointer();
    unsafe {
        *ptr += 1;
    }
    assert_eq!(TLS_VALUE.with(Cell::get), 51);
    assert_eq!(depth(), 0);
    assert_eq!(check_poll_boundary_depth(), (0, false));
}
