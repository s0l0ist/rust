//! Unstable preemption-deferral hooks for preemptive runtimes.

#![rustc_preempt_runtime]

#[unstable(feature = "preempt", issue = "none")]
pub use core::sync::preempt::{
    check_poll_boundary_depth, clear_poison, enter_hard_poll, enter_task_domain, explicit_depth,
    is_hard_poll_active, last_cause, load_raw_depth, set_hard_poll_active,
    store_explicit_depth, store_raw_depth, swap_explicit_depth, swap_raw_depth,
    try_enter_task_domain, HardPollGuard, TaskDeferDomain,
};

/// Per-thread preemption deferral state layout.
#[unstable(feature = "preempt", issue = "none")]
pub use sys::{DeferGuard, DeferState, YieldGuard};

use crate::sys::preempt as sys;

/// Enters a preemption-deferred critical section until the returned
/// [`DeferGuard`] is dropped.
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn defer() -> DeferGuard {
    DeferGuard::new()
}

/// Enters a preemption-deferred critical section on the calling thread.
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn enter() {
    sys::enter();
}

/// Exits a preemption-deferred critical section on the calling thread.
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn exit() {
    sys::exit();
}

/// Returns the calling thread's current deferral nesting depth.
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn depth() -> usize {
    sys::depth()
}

/// Returns `true` if a deferred preemption is latched on the calling thread.
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn is_pending() -> bool {
    sys::is_pending()
}

/// Latches a deferred preemption pending on the calling thread.
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn mark_pending() {
    sys::mark_pending();
}

/// Clears any latched pending preemption on the calling thread.
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn clear_pending() {
    sys::clear_pending();
}

/// Registers or clears the process-wide yield hook called on outermost deferral
/// exit when a preemption is pending.
///
/// The registered hook must not unwind. Unwinding out of the hook aborts the
/// process.
#[unstable(feature = "preempt", issue = "none")]
pub fn set_yield_hook(hook: Option<fn(YieldGuard)>) -> Option<fn(YieldGuard)> {
    sys::set_yield_hook(hook)
}

/// Returns a stable pointer to the calling thread's [`DeferState`].
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn current_state() -> *const DeferState {
    sys::current_state()
}

/// Enters a cross-thread-droppable deferral section and returns an opaque token.
#[unstable(feature = "preempt", issue = "none")]
#[inline]
pub fn enter_send() -> *mut () {
    sys::enter_send()
}

/// Exits a cross-thread-droppable deferral section identified by `token`.
///
/// # Safety
///
/// `token` must either be null or a pointer returned by [`enter_send`] that has
/// not yet been passed to `exit_send`.
#[unstable(feature = "preempt", issue = "none")]
#[inline]
pub unsafe fn exit_send(token: *mut ()) {
    unsafe { sys::exit_send(token) };
}
