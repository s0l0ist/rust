//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]

use std::cell::Cell;
use std::sync::preempt::depth;

thread_local! {
    static TLS_VALUE: Cell<u64> = const { Cell::new(10) };
}

fn pass_ref(value: &mut u64) -> &mut u64 {
    assert!(depth() > 0);
    value
}

fn use_tls_pointer() -> u64 {
    let ptr = TLS_VALUE.with(|cell| cell.as_ptr());
    let reference = unsafe { &mut *ptr };
    assert!(depth() > 0);

    let reference = pass_ref(reference);
    assert!(depth() > 0);
    *reference += 5;
    *reference
}

fn main() {
    assert_eq!(use_tls_pointer(), 15);
    assert_eq!(depth(), 0);
    assert_eq!(TLS_VALUE.with(Cell::get), 15);
}
