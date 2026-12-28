//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]
#![feature(preempt_uninstrumented)]

use std::cell::Cell;
use std::future::Future;
use std::pin::{Pin, pin};
use std::sync::Mutex;
use std::sync::preempt::{depth, explicit_depth};
use std::task::{Context, Poll, Waker};

thread_local! {
    static TLS_NUM: Cell<usize> = const { Cell::new(9) };
}

#[preempt_uninstrumented]
#[inline(never)]
fn uninstrumented_leaf() -> usize {
    // Body itself is uninstrumented, so it emits no defer calls around TLS/unsafe.
    let d = depth();
    let v = TLS_NUM.with(|c| c.get());
    d + v
}

#[preempt_uninstrumented]
#[inline(never)]
fn uninstrumented_caller() -> (usize, usize) {
    // Uninstrumented caller does not wrap calls to uninstrumented_leaf either.
    let before = depth();
    (before, uninstrumented_leaf())
}

#[inline(never)]
fn normal_caller() -> (usize, usize) {
    // Normal caller must conservatively defer across calls to #[preempt_uninstrumented].
    let before = depth();
    (before, uninstrumented_leaf())
}

#[preempt_uninstrumented(trampoline)]
#[inline(never)]
fn scoped_tls_trampoline<R>(f: impl FnOnce() -> R) -> R {
    let prev = TLS_NUM.with(|c| c.replace(42));
    struct Reset(usize);
    impl Drop for Reset {
        fn drop(&mut self) {
            let _ = TLS_NUM.try_with(|c| c.set(self.0));
        }
    }
    let _reset = Reset(prev);
    f()
}

#[preempt_uninstrumented(trampoline)]
#[inline(never)]
fn poll_future_trampoline<F: Future + ?Sized>(
    future: Pin<&mut F>,
    cx: &mut Context<'_>,
) -> Poll<F::Output> {
    future.poll(cx)
}

#[inline(never)]
fn caller_of_preemptible_trampoline() -> (usize, usize) {
    let before = depth();
    let inside = scoped_tls_trampoline(|| depth());
    (before, inside)
}

#[inline(never)]
fn caller_of_guard_returning_trampoline(m: &Mutex<usize>) -> (usize, usize) {
    let guard = scoped_tls_trampoline(|| m.lock().unwrap());
    let while_held = depth();
    let val = *guard;
    drop(guard);
    (while_held, val)
}

struct PureFuture;

impl Future for PureFuture {
    type Output = usize;
    fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<usize> {
        Poll::Ready(depth())
    }
}

#[inline(never)]
fn caller_of_poll_trampoline() -> (usize, Poll<usize>) {
    let before = depth();
    let waker = Waker::noop();
    let mut cx = Context::from_waker(waker);
    let fut = pin!(PureFuture);
    let res = poll_future_trampoline(fut, &mut cx);
    (before, res)
}

fn main() {
    // From a normal caller, `uninstrumented_leaf` is called with depth() incremented by 1.
    let (before_normal, res_normal) = normal_caller();
    assert_eq!(before_normal, 0);
    assert_eq!(res_normal, 10);
    assert_eq!(depth(), 0);
    assert_eq!(explicit_depth(), 0);

    // Calling `uninstrumented_caller` from `main` defers at `main` (before == 1),
    // and `uninstrumented_caller` does NOT add another defer around `uninstrumented_leaf`.
    let (before_uninst, res_uninst) = uninstrumented_caller();
    assert_eq!(before_uninst, 1);
    assert_eq!(res_uninst, before_uninst + 9);
    assert_eq!(depth(), 0);
    assert_eq!(explicit_depth(), 0);

    // Calling a trampoline with a preemptible closure does not defer the caller or closure.
    let (before_tramp, inside_tramp) = caller_of_preemptible_trampoline();
    assert_eq!(before_tramp, 0);
    assert_eq!(inside_tramp, 0);
    assert_eq!(depth(), 0);

    // Returning a lock guard through a trampoline preserves the caller's deferral obligation.
    let m = Mutex::new(7);
    let (while_held, val) = caller_of_guard_returning_trampoline(&m);
    assert!(while_held >= 1);
    assert_eq!(val, 7);
    assert_eq!(depth(), 0);
    assert_eq!(explicit_depth(), 0);

    // Polling a preemptible future through a trampoline does not defer the caller or future.
    let (before_poll, res_poll) = caller_of_poll_trampoline();
    assert_eq!(before_poll, 0);
    assert_eq!(res_poll, Poll::Ready(0));
    assert_eq!(depth(), 0);
}
