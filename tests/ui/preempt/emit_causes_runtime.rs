//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=sync -Z preempt-emit-causes=yes

#![feature(preempt)]

use std::sync::preempt::{depth, last_cause};

#[inline(never)]
extern "C" fn preempt_emit_causes_callback() {
    assert!(depth() > 0);
    assert_ne!(last_cause() & 0x8000_0000, 0);
}

#[inline(never)]
extern "C" fn preempt_emit_causes_caller() {
    preempt_emit_causes_callback();
}

fn main() {
    preempt_emit_causes_caller();
    assert_eq!(depth(), 0);
}
