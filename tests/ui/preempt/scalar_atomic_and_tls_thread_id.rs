//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]

use std::cell::{Cell, UnsafeCell};
use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::preempt::depth;

static COUNTER: AtomicUsize = AtomicUsize::new(0);

thread_local! {
    static TLS_KEY: u8 = const { 0 };
    static TLS_ID: usize = const { 7 };
    static TLS_PAIR: Cell<(u64, u64)> = const { Cell::new((1, 2)) };
}

struct SpinMutex<T> {
    locked: AtomicBool,
    data: UnsafeCell<T>,
}

struct SpinGuard<'a, T> {
    lock: &'a SpinMutex<T>,
}

impl<T> SpinMutex<T> {
    const fn new(value: T) -> Self {
        Self { locked: AtomicBool::new(false), data: UnsafeCell::new(value) }
    }

    #[inline(never)]
    fn lock(&self) -> SpinGuard<'_, T> {
        assert!(depth() > 0, "SpinMutex::lock must defer from entry");
        while self.locked.swap(true, Ordering::Acquire) {}
        SpinGuard { lock: self }
    }
}

impl<T> Drop for SpinGuard<'_, T> {
    #[inline(never)]
    fn drop(&mut self) {
        assert!(depth() > 0, "SpinGuard::drop must run while deferred");
        self.lock.locked.store(false, Ordering::Release);
    }
}

impl<T> std::ops::Deref for SpinGuard<'_, T> {
    type Target = T;
    fn deref(&self) -> &T {
        unsafe { &*self.lock.data.get() }
    }
}

impl<T> std::ops::DerefMut for SpinGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        unsafe { &mut *self.lock.data.get() }
    }
}

#[inline(never)]
fn scalar_atomic_loop(iterations: usize) -> (usize, bool) {
    let mut stayed_preemptible = true;
    for _ in 0..iterations {
        COUNTER.fetch_add(1, Ordering::Relaxed);
        let _ = COUNTER.load(Ordering::Relaxed);
        if depth() != 0 {
            stayed_preemptible = false;
        }
    }
    (COUNTER.load(Ordering::Relaxed), stayed_preemptible)
}

#[inline(never)]
fn raw_thread_id_from_tls_addr() -> NonZeroUsize {
    TLS_KEY.with(|x| {
        NonZeroUsize::new(core::ptr::from_ref(x).addr())
            .expect("address of thread-local is never zero")
    })
}

#[inline(never)]
fn branch_on_tls_addr_thread_id(expected: usize) -> usize {
    let tid = raw_thread_id_from_tls_addr();
    if tid.get() == expected {
        assert!(depth() > 0, "branching on TLS-address thread ID must defer");
        1
    } else {
        assert!(depth() > 0, "branching on TLS-address thread ID must defer");
        2
    }
}

#[inline(never)]
fn branch_on_freeze_tls_id() -> usize {
    let tid = TLS_ID.with(|id| *id);
    if tid == 7 {
        assert!(depth() > 0, "branching on immutable TLS thread ID must defer");
        1
    } else {
        assert!(depth() > 0, "branching on immutable TLS thread ID must defer");
        2
    }
}

#[inline(never)]
fn raw_thread_id_from_cell_tls_addr() -> usize {
    TLS_PAIR.with(|c| c.as_ptr().addr())
}

#[inline(never)]
fn branch_on_cell_tls_addr(expected: usize) -> usize {
    let tid = raw_thread_id_from_cell_tls_addr();
    if tid == expected {
        assert!(depth() > 0, "branching on !Freeze TLS address must defer");
        1
    } else {
        assert!(depth() > 0, "branching on !Freeze TLS address must defer");
        2
    }
}

#[inline(never)]
fn read_tls_scalar_tuple_cell() -> (u64, u64) {
    let pair = TLS_PAIR.with(|c| {
        let (a, b) = c.get();
        c.set((a + 1, b + 1));
        (a, b)
    });
    assert_eq!(depth(), 0, "plain scalar-tuple Cell::get should not taint caller");
    if pair.0 == 1 {
        assert_eq!(depth(), 0, "branching on plain Cell<(u64, u64)> must stay preemptible");
    }
    pair
}

fn main() {
    let (count, stayed_preemptible) = scalar_atomic_loop(16);
    assert_eq!(count, 16);
    assert!(stayed_preemptible, "scalar AtomicUsize loop should stay preemptible");
    assert_eq!(depth(), 0);

    let mutex = SpinMutex::new(41u64);
    {
        let mut guard = mutex.lock();
        assert!(depth() > 0, "holding SpinGuard must stay deferred");
        *guard += 1;
        assert_eq!(*guard, 42);
    }
    assert_eq!(depth(), 0, "deferral must exit once SpinGuard drops");

    assert_eq!(branch_on_tls_addr_thread_id(0), 2);
    assert_eq!(depth(), 0);

    assert_eq!(branch_on_freeze_tls_id(), 1);
    assert_eq!(depth(), 0);

    assert_eq!(branch_on_cell_tls_addr(0), 2);
    assert_eq!(depth(), 0);

    assert_eq!(read_tls_scalar_tuple_cell(), (1, 2));
    assert_eq!(depth(), 0);
}
