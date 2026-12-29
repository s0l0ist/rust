//@ edition: 2021
//@ run-pass
//@ compile-flags: -C opt-level=2 -Z preempt-mode=hybrid

#![feature(preempt)]

use std::cell::UnsafeCell;
use std::future::Future;
use std::pin::Pin;
use std::sync::{Arc, mpsc};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::preempt::{check_poll_boundary_depth, depth};
use std::task::{Context, Poll, Waker};

struct ChanState {
    permits: AtomicUsize,
    senders: AtomicUsize,
    slot: AtomicUsize,
}

struct Tx(Arc<ChanState>);
struct Rx(Arc<ChanState>);

impl Tx {
    #[inline(never)]
    fn try_acquire(&self) -> Result<(), ()> {
        let mut p = self.0.permits.load(Ordering::Relaxed);
        loop {
            if p == 0 {
                return Err(());
            }
            match self.0.permits.compare_exchange_weak(
                p,
                p - 1,
                Ordering::Acquire,
                Ordering::Relaxed,
            ) {
                Ok(_) => return Ok(()),
                Err(next) => p = next,
            }
        }
    }

    #[inline(never)]
    fn try_send(&self, v: u64) -> Result<(), u64> {
        self.try_acquire().map_err(|()| v)?;
        self.0.slot.store(v as usize, Ordering::Release);
        Ok(())
    }
}

impl Drop for Tx {
    #[inline(never)]
    fn drop(&mut self) {
        self.0.senders.fetch_sub(1, Ordering::Release);
    }
}

impl Rx {
    #[inline(never)]
    fn recv_ready(&mut self) -> Option<u64> {
        let v = self.0.slot.swap(0, Ordering::AcqRel);
        if v == 0 {
            None
        } else {
            self.0.permits.fetch_add(1, Ordering::Release);
            Some(v as u64)
        }
    }

    fn recv(&mut self) -> RecvFut<'_> {
        RecvFut(self)
    }
}

impl Drop for Rx {
    #[inline(never)]
    fn drop(&mut self) {
        self.0.permits.fetch_add(1, Ordering::Release);
    }
}

struct RecvFut<'a>(&'a mut Rx);

impl Future for RecvFut<'_> {
    type Output = Option<u64>;

    #[inline(never)]
    fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Option<u64>> {
        match self.get_mut().0.recv_ready() {
            Some(v) => Poll::Ready(Some(v)),
            None => Poll::Pending,
        }
    }
}

fn channel(cap: usize) -> (Tx, Rx) {
    let state = Arc::new(ChanState {
        permits: AtomicUsize::new(cap),
        senders: AtomicUsize::new(1),
        slot: AtomicUsize::new(0),
    });
    (Tx(Arc::clone(&state)), Rx(state))
}

#[inline(never)]
fn compute_cpu_work(iters: u64, mut acc: u64) -> (u64, usize) {
    let d = depth();
    for i in 0..iters {
        acc = acc.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(i | 1);
    }
    (acc, d)
}

#[inline(never)]
fn run_std_mpsc_loop() -> usize {
    let (tx, rx) = mpsc::channel::<u64>();
    tx.send(1).unwrap();
    let mut acc = 1_u64;
    let mut max_depth = 0_usize;
    for _ in 0..8 {
        if let Ok(v) = rx.try_recv() {
            tx.send(v.wrapping_add(1)).unwrap();
            let (next, d) = compute_cpu_work(128, acc ^ v);
            acc = next;
            max_depth = max_depth.max(d);
        }
    }
    let _ = std::hint::black_box(acc);
    max_depth
}

struct InlineSpinLock<T> {
    locked: AtomicBool,
    data: UnsafeCell<T>,
}

struct InlineSpinGuard<'a, T>(&'a InlineSpinLock<T>);

impl<T> InlineSpinLock<T> {
    const fn new(v: T) -> Self {
        Self { locked: AtomicBool::new(false), data: UnsafeCell::new(v) }
    }

    #[inline(always)]
    fn lock(&self) -> InlineSpinGuard<'_, T> {
        while self
            .locked
            .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            std::hint::spin_loop();
        }
        InlineSpinGuard(self)
    }
}

impl<T> Drop for InlineSpinGuard<'_, T> {
    #[inline(never)]
    fn drop(&mut self) {
        self.0.locked.store(false, Ordering::Release);
    }
}

fn main() {
    // 1. Lowered `async move` coroutine channel loop stays at depth 0 during CPU work.
    let waker = Waker::noop();
    let mut cx = Context::from_waker(waker);
    let mut consumer = Box::pin(async move {
        let (tx, mut rx) = channel(2);
        let _ = tx.try_send(1);
        let mut acc = 1_u64;
        let mut max_depth = 0_usize;
        for _ in 0..8 {
            if let Some(v) = rx.recv().await {
                let _ = tx.try_send(v.wrapping_add(1));
                let (next, d) = compute_cpu_work(256, acc ^ v);
                acc = next;
                max_depth = max_depth.max(d);
            }
        }
        let _ = std::hint::black_box(acc);
        max_depth
    });
    assert_eq!(consumer.as_mut().poll(&mut cx), Poll::Ready(0));
    assert_eq!(check_poll_boundary_depth(), (0, false));

    // 2. Plain `std::sync::mpsc` loop stays at depth 0 during CPU work before `drop(tx)`.
    assert_eq!(run_std_mpsc_loop(), 0);
    assert_eq!(check_poll_boundary_depth(), (0, false));

    // 3. Real MIR-inlined RAII lock guard inside a coroutine still defers while held.
    let lock = InlineSpinLock::new(7_u64);
    let mut locked_coro = Box::pin(async {
        let g = lock.lock();
        let (_, during_lock) = compute_cpu_work(32, unsafe { *g.0.data.get() });
        drop(g);
        let (_, after_lock) = compute_cpu_work(32, 1);
        (during_lock, after_lock)
    });
    let Poll::Ready((during_lock, after_lock)) = locked_coro.as_mut().poll(&mut cx) else {
        unreachable!();
    };
    assert!(during_lock >= 1, "inlined RAII lock guard in coroutine must still defer");
    assert_eq!(after_lock, 0, "work after dropping RAII lock guard must return to depth 0");
    assert_eq!(check_poll_boundary_depth(), (0, false));
}
