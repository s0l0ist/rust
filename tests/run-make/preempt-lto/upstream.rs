#![feature(preempt)]

use std::cell::Cell;
use std::sync::preempt::depth;

thread_local! {
    static TLS_COUNTER: Cell<u64> = const { Cell::new(0) };
}

#[inline]
pub fn safe_compute_loop(slice: &mut [u64]) -> u64 {
    let mut sum = 0u64;
    for value in slice {
        *value = value.wrapping_add(1);
        sum = sum.wrapping_add(*value);
    }
    sum
}

#[inline]
pub fn deferred_tls_touch(slice: &mut [u64]) -> u64 {
    TLS_COUNTER.with(|cell| {
        assert!(depth() > 0);
        let before = cell.get();
        let sum = safe_compute_loop(slice);
        cell.set(before.wrapping_add(sum));
        cell.get()
    })
}

#[inline]
pub fn generic_mono_target<T>(value: T) {
    drop(value);
}

#[inline]
pub fn deferred_that_panics() {
    TLS_COUNTER.with(|cell| {
        assert!(depth() > 0);
        cell.set(cell.get().wrapping_add(1));
        std::panic::panic_any(());
    });
}
