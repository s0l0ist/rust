#![feature(preempt)]

use std::sync::preempt::{check_poll_boundary_depth, clear_poison, depth};

#[inline(never)]
fn helper_call() {
    assert!(depth() > 0, "TLS-derived reference must stay deferred across the helper");
}

#[inline(never)]
fn hold_tls_reference_across_call() {
    let ptr = upstream::get_tls_ptr();
    let r = unsafe { upstream::passthrough_mut(&mut *ptr) };
    assert!(depth() > 0);
    helper_call();
    *r = r.wrapping_add(1);
}

#[inline(never)]
pub fn deferred_calling_inlined_safe() {
    let ptr = upstream::get_tls_ptr();
    let mut values = [1, 2, 3, 4];

    assert!(depth() > 0);
    let sum = upstream::priv_compute_loop(&mut values);
    assert_eq!(sum, 20);
    assert!(depth() > 0);

    unsafe {
        *ptr = sum;
    }
}

#[inline(never)]
fn return_tls_pointer_for_diagnostics() -> *mut u64 {
    upstream::get_tls_ptr()
}

#[inline(never)]
fn call_poison_escape_for_diagnostics() {
    upstream::poison_escape();
}

#[inline(never)]
fn call_self_contained_bump_for_diagnostics() -> u64 {
    upstream::self_contained_tls_bump()
}

fn main() {
    let mut values = [1, 2, 3, 4];
    assert_eq!(depth(), 0);
    assert_eq!(upstream::lifetime_generic_sum(&values), 10);
    assert_eq!(depth(), 0);
    assert_eq!(upstream::priv_compute_loop(&mut values), 20);
    assert_eq!(values, [2, 4, 6, 8]);
    assert_eq!(depth(), 0);

    hold_tls_reference_across_call();
    assert_eq!(depth(), 0);

    assert_eq!(call_self_contained_bump_for_diagnostics(), 1);
    assert_eq!(depth(), 0);

    upstream::poison_escape();
    assert!(check_poll_boundary_depth().1);
    assert!(clear_poison());
    assert!(!check_poll_boundary_depth().1);
    assert_eq!(depth(), 0);

    deferred_calling_inlined_safe();
    assert_eq!(depth(), 0);

    std::hint::black_box(return_tls_pointer_for_diagnostics());
    call_poison_escape_for_diagnostics();
    assert!(check_poll_boundary_depth().1);
    assert!(clear_poison());
    assert_eq!(depth(), 0);
}
