//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![expect(incomplete_features)]
#![feature(explicit_tail_calls, preempt, preempt_uninstrumented)]

use std::cell::{Cell, UnsafeCell};
use std::marker::PhantomData;
use std::ops::{Deref, DerefMut};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::preempt::{check_poll_boundary_depth, depth};

thread_local! {
    static TAIL_TLS: Cell<u64> = const { Cell::new(41) };
}

struct TailMutex<T> {
    locked: AtomicBool,
    value: UnsafeCell<T>,
}
unsafe impl<T: Send> Sync for TailMutex<T> {}

impl<T> TailMutex<T> {
    const fn new(value: T) -> Self {
        Self { locked: AtomicBool::new(false), value: UnsafeCell::new(value) }
    }

    #[inline(never)]
    fn lock(&self) -> TailMutexGuard<'_, T> {
        while self
            .locked
            .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            std::hint::spin_loop();
        }
        TailMutexGuard { lock: self, _not_send: PhantomData }
    }
}

struct TailMutexGuard<'a, T> {
    lock: &'a TailMutex<T>,
    _not_send: PhantomData<*mut ()>,
}

impl<T> Deref for TailMutexGuard<'_, T> {
    type Target = T;
    fn deref(&self) -> &T {
        unsafe { &*self.lock.value.get() }
    }
}

impl<T> DerefMut for TailMutexGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        unsafe { &mut *self.lock.value.get() }
    }
}

impl<T> Drop for TailMutexGuard<'_, T> {
    fn drop(&mut self) {
        self.lock.locked.store(false, Ordering::Release);
    }
}

#[preempt_uninstrumented]
#[inline(never)]
fn uninstrumented_leaf(x: u64) -> (u64, usize) {
    (x.wrapping_add(1), depth())
}

#[inline(never)]
fn tail_into_uninstrumented(x: u64) -> (u64, usize) {
    become uninstrumented_leaf(x);
}

#[inline(never)]
fn acquire_guard(lock: &TailMutex<u64>) -> TailMutexGuard<'_, u64> {
    lock.lock()
}

#[inline(never)]
fn tail_return_guard(lock: &TailMutex<u64>) -> TailMutexGuard<'_, u64> {
    become acquire_guard(lock);
}

#[inline(never)]
fn read_tls_ptr() -> *const Cell<u64> {
    TAIL_TLS.with(|cell| cell as *const Cell<u64>)
}

#[inline(never)]
fn tail_return_tls_ptr() -> *const Cell<u64> {
    become read_tls_ptr();
}

#[inline(never)]
fn probe_depth(seed: u64) -> (u64, usize) {
    (seed.wrapping_add(3), depth())
}

fn main() {
    // 1. Tail-calling a RequiresCallerDeferral callee must keep deferral active inside the callee.
    let (v, callee_depth) = tail_into_uninstrumented(10);
    assert_eq!(v, 11);
    assert!(
        callee_depth > 0,
        "become into RequiresCallerDeferral callee must run with active deferral"
    );
    assert_eq!(check_poll_boundary_depth(), (0, false));

    // 2. Tail-calling a RETURNS_GUARD callee must propagate the guard obligation to callers.
    let lock = TailMutex::new(7_u64);
    {
        let mut g = tail_return_guard(&lock);
        let (_, observed) = probe_depth(*g);
        assert!(
            observed > 0,
            "caller holding guard returned via become must stay deferred"
        );
        *g += 1;
    }
    assert_eq!(check_poll_boundary_depth(), (0, false));

    // 3. Tail-calling a RETURNS_TLS_ORIGIN callee must propagate the TLS obligation to callers.
    {
        let p = tail_return_tls_ptr();
        let (_, observed) = probe_depth(unsafe { (*p).get() });
        assert!(
            observed > 0,
            "caller holding TLS pointer returned via become must stay deferred"
        );
        let _ = std::hint::black_box(p);
    }
    assert_eq!(check_poll_boundary_depth(), (0, false));
}
