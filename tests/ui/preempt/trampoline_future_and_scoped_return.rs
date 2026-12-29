//@ edition: 2021
//@ run-pass
//@ compile-flags: -C opt-level=2 -Z preempt-mode=hybrid

#![feature(preempt)]
#![feature(preempt_uninstrumented)]

use std::cell::{Cell, UnsafeCell};
use std::future::Future;
use std::pin::Pin;
use std::ptr;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::preempt::{check_poll_boundary_depth, depth};
use std::task::{Context, Poll, Waker};

thread_local! {
    static TLS_SLOT: Cell<*mut u64> = const { Cell::new(ptr::null_mut()) };
    static TLS_DATA: Cell<u64> = const { Cell::new(42) };
}

struct CustomLock<T> {
    locked: AtomicBool,
    data: UnsafeCell<T>,
}

impl<T> CustomLock<T> {
    const fn new(value: T) -> Self {
        Self { locked: AtomicBool::new(false), data: UnsafeCell::new(value) }
    }

    #[inline(never)]
    fn lock(&self) -> CustomLockGuard<'_, T> {
        while self
            .locked
            .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            std::hint::spin_loop();
        }
        CustomLockGuard { lock: self }
    }
}

struct CustomLockGuard<'a, T> {
    lock: &'a CustomLock<T>,
}

impl<T> Drop for CustomLockGuard<'_, T> {
    #[inline(never)]
    fn drop(&mut self) {
        self.lock.locked.store(false, Ordering::Release);
    }
}

#[inline(never)]
fn poll_future_inner<F: Future + ?Sized>(
    future: Pin<&mut F>,
    cx: &mut Context<'_>,
) -> Poll<F::Output> {
    future.poll(cx)
}

#[preempt_uninstrumented(trampoline)]
#[inline(never)]
fn poll_future_trampoline<F: Future + ?Sized>(
    future: Pin<&mut F>,
    cx: &mut Context<'_>,
) -> Poll<F::Output> {
    poll_future_inner(future, cx)
}

struct LockAcrossPending<'a> {
    lock: &'a CustomLock<u64>,
    held: Option<CustomLockGuard<'a, u64>>,
}

impl<'a> Future for LockAcrossPending<'a> {
    type Output = u64;

    #[inline(never)]
    fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<u64> {
        let this = self.get_mut();
        if this.held.is_none() {
            this.held = Some(this.lock.lock());
            Poll::Pending
        } else {
            let guard = this.held.take().unwrap();
            let val = unsafe { *guard.lock.data.get() };
            drop(guard);
            Poll::Ready(val)
        }
    }
}

struct TlsHandle(*mut u64);

struct ReturnTlsFuture;

impl Future for ReturnTlsFuture {
    type Output = TlsHandle;

    #[inline(never)]
    fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<TlsHandle> {
        Poll::Ready(TlsHandle(TLS_DATA.with(|c| c.as_ptr())))
    }
}

struct ScopedExit<S, E: FnOnce(S)> {
    state: Option<(S, E)>,
}

impl<S, E: FnOnce(S)> ScopedExit<S, E> {
    fn finish(&mut self) {
        if let Some((state, exit)) = self.state.take() {
            exit(state);
        }
    }
}

impl<S, E: FnOnce(S)> Drop for ScopedExit<S, E> {
    fn drop(&mut self) {
        self.finish();
    }
}

#[inline(never)]
fn invoke_preemptible<R>(f: impl FnOnce() -> R) -> R {
    f()
}

#[inline(never)]
fn defer_scope<R>(f: impl FnOnce() -> R) -> R {
    let _guard = std::sync::preempt::DeferGuard::new();
    f()
}

#[preempt_uninstrumented(trampoline)]
#[inline(never)]
fn run_scoped_trampoline<S, R>(
    enter: impl FnOnce() -> S,
    exit: impl FnOnce(S),
    f: impl FnOnce() -> R,
) -> R {
    let state = enter();
    let mut guard = ScopedExit { state: Some((state, exit)) };
    let output = invoke_preemptible(f);
    guard.finish();
    output
}

#[preempt_uninstrumented(trampoline)]
#[inline(never)]
fn run_scoped_deferred_trampoline<S, R>(
    enter: impl FnOnce() -> S,
    exit: impl FnOnce(S),
    f: impl FnOnce() -> R,
) -> R {
    let state = defer_scope(enter);
    let mut guard = ScopedExit { state: Some((state, |state| defer_scope(|| exit(state)))) };
    let output = invoke_preemptible(f);
    guard.finish();
    output
}

#[inline(never)]
fn test_poll_future_holds_guard_across_pending() -> (usize, usize) {
    let lock = CustomLock::new(99_u64);
    let mut fut = LockAcrossPending { lock: &lock, held: None };
    let waker = Waker::noop();
    let mut cx = Context::from_waker(waker);

    assert!(poll_future_trampoline(Pin::new(&mut fut), &mut cx).is_pending());
    let while_pending = depth();
    assert_eq!(poll_future_trampoline(Pin::new(&mut fut), &mut cx), Poll::Ready(99));
    drop(fut);
    let after_drop = depth();
    (while_pending, after_drop)
}

#[inline(never)]
fn test_poll_future_returns_tls_handle() -> (usize, usize) {
    let mut fut = ReturnTlsFuture;
    let waker = Waker::noop();
    let mut cx = Context::from_waker(waker);

    let out = poll_future_trampoline(Pin::new(&mut fut), &mut cx);
    let while_live = depth();
    let Poll::Ready(handle) = out else { unreachable!() };
    let _ = std::hint::black_box(handle.0);
    drop(handle);
    let after = depth();
    (while_live, after)
}

#[inline(never)]
fn test_run_scoped_does_not_taint_output_from_enter() -> (u64, usize) {
    let mut local_val = 7_u64;
    let new_ptr: *mut u64 = &raw mut local_val;
    let result = run_scoped_trampoline(
        || TLS_SLOT.with(|c| c.replace(new_ptr)),
        |prev| TLS_SLOT.with(|c| c.set(prev)),
        || 123_u64,
    );
    let depth_while_result_live = depth();
    let _ = std::hint::black_box(result);
    (result, depth_while_result_live)
}

#[inline(never)]
fn test_run_scoped_still_propagates_enter_upvar_escape() -> (usize, usize) {
    let mut leaked: *mut u64 = ptr::null_mut();
    let _ = run_scoped_trampoline(
        || {
            leaked = TLS_DATA.with(|c| c.as_ptr());
            0_u64
        },
        |_| {},
        || 1_u64,
    );
    let while_leaked_live = depth();
    let _ = std::hint::black_box(leaked);
    (while_leaked_live, 0)
}

#[inline(never)]
fn test_run_scoped_deferred_does_not_taint_output_from_enter() -> (u64, usize) {
    let mut local_val = 9_u64;
    let new_ptr: *mut u64 = &raw mut local_val;
    let result = run_scoped_deferred_trampoline(
        || Some(TLS_SLOT.with(|c| c.replace(new_ptr))),
        |prev| {
            if let Some(prev) = prev {
                TLS_SLOT.with(|c| c.set(prev));
            }
        },
        || 456_u64,
    );
    let depth_while_result_live = depth();
    let _ = std::hint::black_box(result);
    (result, depth_while_result_live)
}

#[inline(never)]
fn test_run_scoped_deferred_still_propagates_upvar_escapes() -> (usize, usize, usize) {
    let mut leaked_enter: *mut u64 = ptr::null_mut();
    let _ = run_scoped_deferred_trampoline(
        || {
            leaked_enter = TLS_DATA.with(|c| c.as_ptr());
            0_u64
        },
        |_| {},
        || 1_u64,
    );
    let depth_after_enter_escape = depth();
    let _ = std::hint::black_box(leaked_enter);

    let mut leaked_exit: *mut u64 = ptr::null_mut();
    let _ = run_scoped_deferred_trampoline(
        || TLS_DATA.with(|c| c.as_ptr()),
        |saved| {
            leaked_exit = saved;
        },
        || 2_u64,
    );
    let depth_after_exit_escape = depth();
    let _ = std::hint::black_box(leaked_exit);

    let mut leaked_exit_direct: *mut u64 = ptr::null_mut();
    let _ = run_scoped_deferred_trampoline(
        || 0_u64,
        |_| {
            leaked_exit_direct = TLS_DATA.with(|c| c.as_ptr());
        },
        || 3_u64,
    );
    let depth_after_exit_direct = depth();
    let _ = std::hint::black_box(leaked_exit_direct);
    (depth_after_enter_escape, depth_after_exit_escape, depth_after_exit_direct)
}

struct YieldOnce(bool);
impl Future for YieldOnce {
    type Output = ();
    fn poll(mut self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<()> {
        if self.0 {
            Poll::Ready(())
        } else {
            self.0 = true;
            Poll::Pending
        }
    }
}

struct OwnedHandle(u64);

#[inline(never)]
fn test_run_scoped_deferred_in_async_coroutine_stays_preemptible() -> (u64, usize, usize) {
    let waker = Waker::noop();
    let mut cx = Context::from_waker(waker);
    let mut fut = Box::pin(async move {
        let handle = {
            let mut local_val = 11_u64;
            let new_ptr: *mut u64 = &raw mut local_val;
            run_scoped_deferred_trampoline(
                || Some(TLS_SLOT.with(|c| c.replace(new_ptr))),
                |prev| {
                    if let Some(prev) = prev {
                        TLS_SLOT.with(|c| c.set(prev));
                    }
                },
                || OwnedHandle(789),
            )
        };
        YieldOnce(false).await;
        (handle.0, depth())
    });
    assert!(fut.as_mut().poll(&mut cx).is_pending());
    let depth_between_polls = depth();
    let Poll::Ready((val, depth_after_yield)) = fut.as_mut().poll(&mut cx) else {
        panic!("expected second poll to complete");
    };
    (val, depth_between_polls, depth_after_yield)
}

fn main() {
    let (while_pending, after_drop) = test_poll_future_holds_guard_across_pending();
    assert!(while_pending >= 1, "poll_future trampoline must propagate Pin<&mut F> guard obligation");
    assert_eq!(after_drop, 0);

    let (while_tls_live, after_tls) = test_poll_future_returns_tls_handle();
    assert!(while_tls_live >= 1, "poll_future trampoline must propagate Poll::Ready TLS handle");
    assert_eq!(after_tls, 0);

    let (res, depth_with_res) = test_run_scoped_does_not_taint_output_from_enter();
    assert_eq!(res, 123);
    assert_eq!(
        depth_with_res, 0,
        "enter returning a TLS pointer consumed by exit must not taint run_scoped output"
    );
    assert_eq!(check_poll_boundary_depth(), (0, false));

    let (while_leaked_live, _) = test_run_scoped_still_propagates_enter_upvar_escape();
    assert!(
        while_leaked_live >= 1,
        "enter escaping a TLS pointer into a caller upvar must still defer the caller"
    );
    assert_eq!(check_poll_boundary_depth(), (0, false));

    let (res, depth_with_res) = test_run_scoped_deferred_does_not_taint_output_from_enter();
    assert_eq!(res, 456);
    assert_eq!(
        depth_with_res, 0,
        "run_scoped_deferred enter returning Option<*mut u64> consumed by nested exit closure must not taint output"
    );
    assert_eq!(check_poll_boundary_depth(), (0, false));

    let (enter_escape_depth, exit_escape_depth, exit_direct_depth) =
        test_run_scoped_deferred_still_propagates_upvar_escapes();
    assert!(
        enter_escape_depth >= 1,
        "run_scoped_deferred enter escaping a TLS pointer into a caller upvar must still defer the caller"
    );
    assert!(
        exit_escape_depth >= 1,
        "run_scoped_deferred nested exit closure escaping a TLS pointer into a caller upvar must still defer the caller"
    );
    assert!(
        exit_direct_depth >= 1,
        "run_scoped_deferred nested exit closure directly acquiring TLS into a caller upvar must still defer the caller"
    );
    assert_eq!(check_poll_boundary_depth(), (0, false));

    let (async_val, depth_between_polls, depth_after_yield) =
        test_run_scoped_deferred_in_async_coroutine_stays_preemptible();
    assert_eq!(async_val, 789);
    assert_eq!(
        depth_between_polls, 0,
        "storing run_scoped_deferred output across .await must not taint the coroutine"
    );
    assert_eq!(
        depth_after_yield, 0,
        "async coroutine resuming with run_scoped_deferred output must stay at depth 0"
    );
    assert_eq!(check_poll_boundary_depth(), (0, false));
}
