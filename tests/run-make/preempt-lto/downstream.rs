#![feature(preempt)]
#![allow(improper_ctypes_definitions)]

use std::cell::Cell;
use std::sync::preempt::{check_poll_boundary_depth, depth};

thread_local! {
    static HELD_COUNTER: Cell<u64> = const { Cell::new(0) };
    static DROP_HOOK: Cell<usize> = const { Cell::new(0) };
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn caller_deferred_inlining_safe(slice: &mut [u64]) -> u64 {
    HELD_COUNTER.with(|cell| {
        let before = cell.get();
        cell.set(before.wrapping_add(1));
        assert!(depth() > 0);
        let result = upstream::safe_compute_loop(slice);
        assert!(depth() > 0);
        cell.set(before);
        result
    })
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn caller_safe_calling_deferred_and_loop(slice: &mut [u64]) -> u64 {
    let count = upstream::deferred_tls_touch(slice);
    std::hint::black_box(count);
    upstream::safe_compute_loop(slice)
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn caller_pure_safe_loop(slice: &mut [u64]) -> u64 {
    upstream::safe_compute_loop(slice)
}

#[no_mangle]
#[inline(never)]
pub unsafe extern "C" fn caller_requires_deferral_inlining_safe(
    ptr: *mut u64,
    slice: &mut [u64],
) -> u64 {
    assert!(depth() > 0);
    let sum = upstream::safe_compute_loop(slice);
    unsafe {
        ptr.write(sum);
    }
    sum
}

struct TlsDropping;

impl Drop for TlsDropping {
    fn drop(&mut self) {
        DROP_HOOK.with(|hook| {
            assert!(depth() > 0);
            hook.set(hook.get() + 1);
        });
    }
}

fn main() {
    let mut slice = [1u64, 2, 3, 4];

    assert_eq!(check_poll_boundary_depth(), (0, false));
    std::hint::black_box(caller_deferred_inlining_safe(&mut slice));
    assert_eq!(check_poll_boundary_depth(), (0, false));

    assert_eq!(check_poll_boundary_depth(), (0, false));
    std::hint::black_box(caller_safe_calling_deferred_and_loop(&mut slice));
    assert_eq!(check_poll_boundary_depth(), (0, false));

    assert_eq!(check_poll_boundary_depth(), (0, false));
    std::hint::black_box(caller_pure_safe_loop(&mut slice));
    assert_eq!(check_poll_boundary_depth(), (0, false));

    let mut out = 0u64;
    unsafe {
        std::hint::black_box(caller_requires_deferral_inlining_safe(&mut out, &mut slice));
    }
    assert_ne!(out, 0);
    assert_eq!(check_poll_boundary_depth(), (0, false));

    upstream::generic_mono_target(17u64);
    assert_eq!(check_poll_boundary_depth(), (0, false));
    upstream::generic_mono_target(TlsDropping);
    assert_eq!(check_poll_boundary_depth(), (0, false));

    assert!(std::panic::catch_unwind(upstream::deferred_that_panics).is_err());
    assert_eq!(check_poll_boundary_depth(), (0, false));
}
