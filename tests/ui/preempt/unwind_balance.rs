//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]

use std::cell::Cell;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::preempt::depth;

thread_local! {
    static TLS_VALUE: Cell<u64> = const { Cell::new(40) };
}

struct CleanupProbe;

impl Drop for CleanupProbe {
    fn drop(&mut self) {
        assert!(depth() > 0);
    }
}

#[inline(never)]
fn trigger_panic() {
    panic!("deferred region panic");
}

fn panic_in_deferred_region() {
    let ptr = TLS_VALUE.with(|cell| cell.as_ptr());
    assert!(depth() > 0);
    trigger_panic();
    unsafe {
        *ptr += 1;
    }
}

fn panic_with_cleanup() {
    let _probe = CleanupProbe;
    panic!("cleanup panic");
}

fn main() {
    let result = catch_unwind(AssertUnwindSafe(panic_in_deferred_region));
    assert!(result.is_err());
    assert_eq!(depth(), 0);

    let result = catch_unwind(AssertUnwindSafe(panic_with_cleanup));
    assert!(result.is_err());
    assert_eq!(depth(), 0);
}
