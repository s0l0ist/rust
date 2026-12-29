//! Unstable preemption-deferral primitives for preemptive runtimes.

#![rustc_diagnostic_item = "preempt_internal_runtime"]
#![rustc_preempt_runtime]

use crate::marker::PhantomData;
#[cfg(all(
    preempt_compiler,
    target_thread_local,
    target_has_atomic = "ptr",
    target_has_atomic = "8"
))]
use crate::ptr;
#[cfg(all(
    preempt_compiler,
    target_thread_local,
    target_has_atomic = "ptr",
    target_has_atomic = "8"
))]
use crate::sync::atomic::{Atomic, AtomicBool, AtomicPtr, AtomicUsize, Ordering, compiler_fence};
use crate::{fmt, mem};

#[cfg(all(
    preempt_compiler,
    target_thread_local,
    target_has_atomic = "ptr",
    target_has_atomic = "8"
))]
const POISON_BIT: usize = 1usize << (usize::BITS - 1);
#[cfg(all(
    preempt_compiler,
    target_thread_local,
    target_has_atomic = "ptr",
    target_has_atomic = "8"
))]
const DEPTH_MASK: usize = !POISON_BIT;
#[cfg(all(
    preempt_compiler,
    target_thread_local,
    target_has_atomic = "ptr",
    target_has_atomic = "8"
))]
const HARD_POLL_ACTIVE_BIT: usize = 1usize << (usize::BITS - 1);
#[cfg(all(
    preempt_compiler,
    target_thread_local,
    target_has_atomic = "ptr",
    target_has_atomic = "8"
))]
const EXPLICIT_MASK: usize = !HARD_POLL_ACTIVE_BIT;

/// Per-thread preemption deferral state.
///
/// `depth` and `pending` are stored as separate atomics so a Unix signal
/// handler setting `pending` between the owning thread's load and store of
/// `depth` can never be clobbered.
#[cfg(all(
    preempt_compiler,
    target_thread_local,
    target_has_atomic = "ptr",
    target_has_atomic = "8"
))]
#[repr(C)]
#[unstable(feature = "preempt", issue = "none")]
pub struct DeferState {
    /// Nesting depth of active thread-local deferral sections.
    depth: Atomic<usize>,
    /// Latched when a preemption arrives while this thread is deferred.
    pending: Atomic<bool>,
    /// Explicit deferral depth and the current hard-poll state.
    explicit_state: Atomic<usize>,
    /// Pointer to this thread's lazily allocated `Send`-guard deferral depth
    /// counter, or null if no `Send` guard has deferred on this thread.
    send_state: AtomicPtr<Atomic<usize>>,
}

#[cfg(all(
    preempt_compiler,
    target_thread_local,
    target_has_atomic = "ptr",
    target_has_atomic = "8"
))]
#[unstable(feature = "preempt", issue = "none")]
impl fmt::Debug for DeferState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DeferState")
            .field("depth", &self.depth.load(Ordering::Relaxed))
            .field("pending", &self.pending.load(Ordering::Relaxed))
            .field("explicit_depth", &self.explicit_depth())
            .field("hard_poll_active", &self.is_hard_poll_active())
            .finish_non_exhaustive()
    }
}

#[cfg(all(
    preempt_compiler,
    target_thread_local,
    target_has_atomic = "ptr",
    target_has_atomic = "8"
))]
impl DeferState {
    #[allow(dead_code)]
    const fn new() -> Self {
        Self {
            depth: AtomicUsize::new(0),
            pending: AtomicBool::new(false),
            explicit_state: AtomicUsize::new(0),
            send_state: AtomicPtr::new(ptr::null_mut()),
        }
    }

    /// Checks whether the thread owning `self` is currently deferred, and if so
    /// latches `pending = true` and returns `true`.
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn mark_pending_if_deferred(&self) -> bool {
        let deferred = self.depth.load(Ordering::Acquire) > 0 || {
            let send_ptr = self.send_state.load(Ordering::Acquire);
            // SAFETY: `send_ptr` is either null or points to a live `Atomic<usize>`
            // owned by the thread's `SendDepthSlot` while the thread is active.
            !send_ptr.is_null() && unsafe { (*send_ptr).load(Ordering::Acquire) > 0 }
        };
        if deferred {
            self.pending.store(true, Ordering::Release);
            true
        } else {
            false
        }
    }

    /// Clears any latched `pending` flag on `self`.
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn clear_pending(&self) {
        self.pending.store(false, Ordering::Release);
    }

    /// Returns the current deferral nesting depth recorded in `self`.
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn depth(&self) -> usize {
        let local = self.depth.load(Ordering::Relaxed) & DEPTH_MASK;
        let send_ptr = self.send_state.load(Ordering::Relaxed);
        if send_ptr.is_null() {
            local
        } else {
            // SAFETY: `send_ptr` points to the owning thread's live `Atomic<usize>`.
            local.saturating_add(unsafe { (*send_ptr).load(Ordering::Relaxed) })
        }
    }

    /// Returns whether the calling thread is inside a hard-poll window.
    #[unstable(feature = "preempt", issue = "none")]
    #[inline(always)]
    pub fn is_hard_poll_active(&self) -> bool {
        self.explicit_state.load(Ordering::Relaxed) & HARD_POLL_ACTIVE_BIT != 0
    }

    /// Sets the hard-poll state and returns its previous value.
    #[unstable(feature = "preempt", issue = "none")]
    #[inline(always)]
    pub fn set_hard_poll_active(&self, active: bool) -> bool {
        compiler_fence(Ordering::SeqCst);
        let cur = self.explicit_state.load(Ordering::Relaxed);
        let prev = cur & HARD_POLL_ACTIVE_BIT != 0;
        let next = (cur & EXPLICIT_MASK) | if active { HARD_POLL_ACTIVE_BIT } else { 0 };
        self.explicit_state.store(next, Ordering::Relaxed);
        compiler_fence(Ordering::SeqCst);
        prev
    }

    /// Returns the explicit deferral depth, including cross-thread `Send` guards.
    #[unstable(feature = "preempt", issue = "none")]
    #[inline(always)]
    pub fn explicit_depth(&self) -> usize {
        let local = self.explicit_state.load(Ordering::Relaxed) & EXPLICIT_MASK;
        let send_ptr = self.send_state.load(Ordering::Relaxed);
        if send_ptr.is_null() {
            local
        } else {
            // SAFETY: `send_ptr` points to the owning thread's live `Atomic<usize>`.
            local.saturating_add(unsafe { (*send_ptr).load(Ordering::Acquire) })
        }
    }

    /// Stores the explicit thread-local deferral depth.
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline(always)]
    pub fn store_explicit_depth(&self, depth: usize) {
        compiler_fence(Ordering::SeqCst);
        let cur = self.explicit_state.load(Ordering::Relaxed);
        self.explicit_state
            .store((cur & HARD_POLL_ACTIVE_BIT) | depth.min(EXPLICIT_MASK), Ordering::Relaxed);
        compiler_fence(Ordering::SeqCst);
    }

    /// Replaces the explicit thread-local deferral depth and returns its old value.
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline(always)]
    pub fn swap_explicit_depth(&self, depth: usize) -> usize {
        compiler_fence(Ordering::SeqCst);
        let cur = self.explicit_state.load(Ordering::Relaxed);
        self.explicit_state
            .store((cur & HARD_POLL_ACTIVE_BIT) | depth.min(EXPLICIT_MASK), Ordering::Relaxed);
        compiler_fence(Ordering::SeqCst);
        cur & EXPLICIT_MASK
    }

    /// Replaces the explicit deferral depth and hard-poll state, returning both old values.
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline(always)]
    pub fn swap_explicit_state(
        &self,
        explicit_depth: usize,
        hard_poll_active: bool,
    ) -> (usize, bool) {
        compiler_fence(Ordering::SeqCst);
        let cur = self.explicit_state.load(Ordering::Relaxed);
        let next = explicit_depth.min(EXPLICIT_MASK)
            | if hard_poll_active { HARD_POLL_ACTIVE_BIT } else { 0 };
        self.explicit_state.store(next, Ordering::Relaxed);
        compiler_fence(Ordering::SeqCst);
        (cur & EXPLICIT_MASK, cur & HARD_POLL_ACTIVE_BIT != 0)
    }

    /// Returns `true` if a deferred preemption is currently latched in `self`.
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn is_pending(&self) -> bool {
        self.pending.load(Ordering::Acquire)
    }

    /// Loads the thread-local deferral nesting depth using `order`.
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn load_depth(&self, order: Ordering) -> usize {
        self.depth.load(order)
    }

    /// Loads the `Send`-guard deferral counter pointer using `order`.
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn load_send_state(&self, order: Ordering) -> *mut Atomic<usize> {
        self.send_state.load(order)
    }

    /// Stores the `Send`-guard deferral counter pointer using `order`.
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn store_send_state(&self, ptr: *mut Atomic<usize>, order: Ordering) {
        self.send_state.store(ptr, order);
    }

    /// Latches `pending = true` on `self`.
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn mark_pending(&self) {
        self.pending.store(true, Ordering::Release);
    }

    /// Atomically clears `pending` and returns its previous value.
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn take_pending(&self) -> bool {
        self.pending.swap(false, Ordering::AcqRel)
    }

    /// Increments `depth` to hold deferral across `exit_slow` and the yield hook.
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn enter_yield_hold(&self) {
        let d = self.depth.load(Ordering::Relaxed);
        let count = d & DEPTH_MASK;
        let next = (d & POISON_BIT) | count.saturating_add(1).min(DEPTH_MASK);
        self.depth.store(next, Ordering::Release);
        compiler_fence(Ordering::SeqCst);
    }

    /// Releases `exit_slow`'s temporary deferral hold without re-entering the yield hook.
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn release_yield_hold(&self) {
        compiler_fence(Ordering::SeqCst);
        let d = self.depth.load(Ordering::Relaxed);
        let count = d & DEPTH_MASK;
        let next = (d & POISON_BIT) | count.saturating_sub(1);
        self.depth.store(next, Ordering::Release);
        compiler_fence(Ordering::SeqCst);
    }

    /// Loads the raw thread-local deferral depth word, including the poison bit.
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn load_raw_depth(&self) -> usize {
        self.depth.load(Ordering::Acquire)
    }

    /// Stores the raw thread-local deferral depth word, including the poison bit.
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn store_raw_depth(&self, raw: usize) {
        compiler_fence(Ordering::SeqCst);
        self.depth.store(raw, Ordering::Release);
        compiler_fence(Ordering::SeqCst);
    }

    /// Swaps the raw thread-local deferral depth word, including the poison bit,
    /// returning the previous raw word.
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn swap_raw_depth(&self, raw: usize) -> usize {
        compiler_fence(Ordering::SeqCst);
        let prev = self.depth.swap(raw, Ordering::AcqRel);
        compiler_fence(Ordering::SeqCst);
        prev
    }
}

/// No-op fallback state when compiler support or target facilities are unavailable.
#[cfg(not(all(
    preempt_compiler,
    target_thread_local,
    target_has_atomic = "ptr",
    target_has_atomic = "8"
)))]
#[repr(C)]
#[unstable(feature = "preempt", issue = "none")]
pub struct DeferState {
    _private: (),
}

#[cfg(not(all(
    preempt_compiler,
    target_thread_local,
    target_has_atomic = "ptr",
    target_has_atomic = "8"
)))]
#[unstable(feature = "preempt", issue = "none")]
impl fmt::Debug for DeferState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DeferState").finish_non_exhaustive()
    }
}

#[cfg(not(all(
    preempt_compiler,
    target_thread_local,
    target_has_atomic = "ptr",
    target_has_atomic = "8"
)))]
impl DeferState {
    #[allow(dead_code)]
    const fn new() -> Self {
        Self { _private: () }
    }

    /// Checks whether the thread owning `self` is currently deferred.
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn mark_pending_if_deferred(&self) -> bool {
        false
    }

    /// Latches `pending = true` on `self`.
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn mark_pending(&self) {}

    /// Clears any latched `pending` flag on `self`.
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn clear_pending(&self) {}

    /// Returns the current deferral nesting depth recorded in `self`.
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn depth(&self) -> usize {
        0
    }

    /// Returns whether the calling thread is inside a hard-poll window.
    #[unstable(feature = "preempt", issue = "none")]
    #[inline(always)]
    pub fn is_hard_poll_active(&self) -> bool {
        false
    }

    /// Sets the hard-poll state and returns its previous value.
    #[unstable(feature = "preempt", issue = "none")]
    #[inline(always)]
    pub fn set_hard_poll_active(&self, _active: bool) -> bool {
        false
    }

    /// Returns the explicit deferral depth, including cross-thread `Send` guards.
    #[unstable(feature = "preempt", issue = "none")]
    #[inline(always)]
    pub fn explicit_depth(&self) -> usize {
        0
    }

    /// Stores the explicit thread-local deferral depth.
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline(always)]
    pub fn store_explicit_depth(&self, _depth: usize) {}

    /// Replaces the explicit thread-local deferral depth and returns its old value.
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline(always)]
    pub fn swap_explicit_depth(&self, _depth: usize) -> usize {
        0
    }

    /// Replaces the explicit deferral depth and hard-poll state, returning both old values.
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline(always)]
    pub fn swap_explicit_state(
        &self,
        _explicit_depth: usize,
        _hard_poll_active: bool,
    ) -> (usize, bool) {
        (0, false)
    }

    /// Returns `true` if a deferred preemption is currently latched in `self`.
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn is_pending(&self) -> bool {
        false
    }

    /// Loads the raw thread-local deferral depth word, including the poison bit.
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn load_raw_depth(&self) -> usize {
        0
    }

    /// Stores the raw thread-local deferral depth word, including the poison bit.
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn store_raw_depth(&self, _raw: usize) {}

    /// Swaps the raw thread-local deferral depth word, including the poison bit.
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn swap_raw_depth(&self, _raw: usize) -> usize {
        0
    }

    #[cfg(all(target_has_atomic = "ptr", target_has_atomic = "8"))]
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn load_depth(&self, _order: crate::sync::atomic::Ordering) -> usize {
        0
    }

    #[cfg(all(target_has_atomic = "ptr", target_has_atomic = "8"))]
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn load_send_state(
        &self,
        _order: crate::sync::atomic::Ordering,
    ) -> *mut crate::sync::atomic::Atomic<usize> {
        crate::ptr::null_mut()
    }

    #[cfg(all(target_has_atomic = "ptr", target_has_atomic = "8"))]
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn store_send_state(
        &self,
        _ptr: *mut crate::sync::atomic::Atomic<usize>,
        _order: crate::sync::atomic::Ordering,
    ) {
    }

    #[cfg(all(target_has_atomic = "ptr", target_has_atomic = "8"))]
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn take_pending(&self) -> bool {
        false
    }

    #[cfg(all(target_has_atomic = "ptr", target_has_atomic = "8"))]
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn enter_yield_hold(&self) {}

    #[cfg(all(target_has_atomic = "ptr", target_has_atomic = "8"))]
    #[doc(hidden)]
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn release_yield_hold(&self) {}
}

#[cfg(all(
    preempt_compiler,
    target_thread_local,
    target_has_atomic = "ptr",
    target_has_atomic = "8"
))]
mod imp {
    use super::DeferState;
    #[cfg(target_has_atomic = "32")]
    use crate::sync::atomic::AtomicU32;
    use crate::sync::atomic::{Ordering, compiler_fence};

    #[thread_local]
    static DEFER_STATE: DeferState = DeferState::new();

    #[cfg(target_has_atomic = "32")]
    #[thread_local]
    static LAST_CAUSE: AtomicU32 = AtomicU32::new(0);

    #[cfg(not(target_has_atomic = "32"))]
    #[thread_local]
    static LAST_CAUSE: crate::cell::Cell<u32> = crate::cell::Cell::new(0);

    #[inline(always)]
    pub(super) fn current_state() -> *const DeferState {
        &raw const DEFER_STATE
    }

    #[inline(always)]
    pub(super) fn state_ref() -> &'static DeferState {
        &DEFER_STATE
    }

    #[inline(always)]
    pub(super) fn enter() {
        let state = &DEFER_STATE;
        let d = state.depth.load(Ordering::Relaxed);
        let count = d & super::DEPTH_MASK;
        let next = (d & super::POISON_BIT) | count.saturating_add(1).min(super::DEPTH_MASK);
        state.depth.store(next, Ordering::Relaxed);
        compiler_fence(Ordering::SeqCst);
        let explicit = state.explicit_state.load(Ordering::Relaxed);
        let count = explicit & super::EXPLICIT_MASK;
        let next = (explicit & super::HARD_POLL_ACTIVE_BIT)
            | count.saturating_add(1).min(super::EXPLICIT_MASK);
        state.explicit_state.store(next, Ordering::Relaxed);
    }

    #[inline(always)]
    pub(super) fn enter_fast() -> *const DeferState {
        let state = &DEFER_STATE;
        let d = state.depth.load(Ordering::Relaxed);
        let count = d & super::DEPTH_MASK;
        let next = (d & super::POISON_BIT) | count.saturating_add(1).min(super::DEPTH_MASK);
        state.depth.store(next, Ordering::Relaxed);
        compiler_fence(Ordering::SeqCst);
        state as *const DeferState
    }

    #[cold]
    #[inline(never)]
    fn record_enter_cause(cause_id: u32) {
        let send_ptr = DEFER_STATE.send_state.load(Ordering::Acquire);
        let send_zero = if send_ptr.is_null() {
            true
        } else {
            // SAFETY: `send_ptr` points to the owning thread's live counter when non-null.
            unsafe { (*send_ptr).load(Ordering::Acquire) == 0 }
        };
        if send_zero {
            set_last_cause(cause_id);
        }
    }

    #[inline(always)]
    pub(super) fn enter_with_cause(cause_id: u32) -> *const DeferState {
        let state = &DEFER_STATE;
        let d = state.depth.load(Ordering::Relaxed);
        let count = d & super::DEPTH_MASK;
        let next = (d & super::POISON_BIT) | count.saturating_add(1).min(super::DEPTH_MASK);
        state.depth.store(next, Ordering::Relaxed);
        compiler_fence(Ordering::SeqCst);
        if d == 0 {
            record_enter_cause(cause_id);
        }
        state as *const DeferState
    }

    #[inline(always)]
    pub(super) fn exit() {
        let state = &DEFER_STATE;
        compiler_fence(Ordering::SeqCst);
        let explicit = state.explicit_state.load(Ordering::Relaxed);
        let count = explicit & super::EXPLICIT_MASK;
        let next = (explicit & super::HARD_POLL_ACTIVE_BIT) | count.saturating_sub(1);
        state.explicit_state.store(next, Ordering::Relaxed);
        compiler_exit_state(state);
    }

    #[inline(always)]
    fn compiler_exit_state(state: &DeferState) {
        compiler_fence(Ordering::SeqCst);
        let d = state.depth.load(Ordering::Relaxed);
        let count = d & super::DEPTH_MASK;
        if count == 0 {
            return;
        }
        let next = (d & super::POISON_BIT) | count.saturating_sub(1);
        state.depth.store(next, Ordering::Relaxed);
        compiler_fence(Ordering::SeqCst);
        if next == 0 && state.pending.load(Ordering::Relaxed) {
            exit_slow();
        }
    }

    #[inline(always)]
    pub(super) fn compiler_exit() {
        compiler_exit_state(&DEFER_STATE);
    }

    #[inline(always)]
    pub(super) unsafe fn compiler_exit_with(state: *const DeferState) {
        if crate::intrinsics::unlikely(state.is_null()) {
            compiler_exit_null();
            return;
        }
        compiler_exit_state(unsafe { &*state });
    }

    #[cold]
    #[inline(never)]
    fn compiler_exit_null() {
        compiler_exit_state(&DEFER_STATE);
    }

    #[cold]
    #[inline(never)]
    fn exit_slow() {
        unsafe extern "C" {
            safe fn __rust_preempt_defer_exit_slow();
        }
        crate::sync::atomic::fence(Ordering::Acquire);
        __rust_preempt_defer_exit_slow();
    }

    #[inline(always)]
    pub(super) fn depth() -> usize {
        DEFER_STATE.depth()
    }

    #[inline(always)]
    pub(super) fn is_pending() -> bool {
        DEFER_STATE.is_pending()
    }

    #[inline(always)]
    pub(super) fn mark_pending() {
        DEFER_STATE.mark_pending();
    }

    #[inline(always)]
    pub(super) fn clear_pending() {
        DEFER_STATE.clear_pending();
    }

    #[inline(always)]
    fn set_last_cause(cause_id: u32) {
        #[cfg(target_has_atomic = "32")]
        LAST_CAUSE.store(cause_id, Ordering::Relaxed);
        #[cfg(not(target_has_atomic = "32"))]
        LAST_CAUSE.set(cause_id);
    }

    #[inline(always)]
    pub(super) fn last_cause() -> u32 {
        #[cfg(target_has_atomic = "32")]
        return LAST_CAUSE.load(Ordering::Relaxed);
        #[cfg(not(target_has_atomic = "32"))]
        LAST_CAUSE.get()
    }

    #[inline(always)]
    pub(super) fn poison() {
        DEFER_STATE.depth.fetch_or(super::POISON_BIT, Ordering::AcqRel);
    }

    #[inline(always)]
    pub(super) fn clear_poison() -> bool {
        DEFER_STATE.depth.fetch_and(super::DEPTH_MASK, Ordering::AcqRel) & super::POISON_BIT != 0
    }

    #[inline(always)]
    pub(super) fn check_poll_boundary_depth() -> (usize, bool) {
        let depth = DEFER_STATE.depth.load(Ordering::Acquire);
        let send_ptr = DEFER_STATE.send_state.load(Ordering::Acquire);
        let send_depth = if send_ptr.is_null() {
            0
        } else {
            // SAFETY: `send_ptr` points to the owning thread's live counter.
            unsafe { (*send_ptr).load(Ordering::Acquire) }
        };
        (
            (depth & super::DEPTH_MASK).saturating_add(send_depth).min(super::DEPTH_MASK),
            depth & super::POISON_BIT != 0,
        )
    }

    #[inline(always)]
    pub(super) fn load_raw_depth() -> usize {
        DEFER_STATE.load_raw_depth()
    }

    #[inline(always)]
    pub(super) fn store_raw_depth(raw: usize) {
        DEFER_STATE.store_raw_depth(raw);
    }

    #[inline(always)]
    pub(super) fn swap_raw_depth(raw: usize) -> usize {
        DEFER_STATE.swap_raw_depth(raw)
    }

    #[inline(always)]
    pub(super) fn explicit_depth() -> usize {
        DEFER_STATE.explicit_depth()
    }

    #[inline(always)]
    pub(super) fn store_explicit_depth(depth: usize) {
        DEFER_STATE.store_explicit_depth(depth);
    }

    #[inline(always)]
    pub(super) fn swap_explicit_depth(depth: usize) -> usize {
        DEFER_STATE.swap_explicit_depth(depth)
    }

    #[inline(always)]
    pub(super) fn is_hard_poll_active() -> bool {
        DEFER_STATE.is_hard_poll_active()
    }

    #[inline(always)]
    pub(super) fn set_hard_poll_active(active: bool) -> bool {
        DEFER_STATE.set_hard_poll_active(active)
    }
}

#[cfg(not(all(
    preempt_compiler,
    target_thread_local,
    target_has_atomic = "ptr",
    target_has_atomic = "8"
)))]
mod imp {
    use super::DeferState;

    #[inline(always)]
    pub(super) fn current_state() -> *const DeferState {
        crate::ptr::NonNull::<DeferState>::dangling().as_ptr()
    }

    #[inline(always)]
    pub(super) fn enter() {}

    #[inline(always)]
    pub(super) fn enter_with_cause(_cause_id: u32) -> *const DeferState {
        crate::ptr::null()
    }

    #[inline(always)]
    pub(super) fn enter_fast() -> *const DeferState {
        crate::ptr::null()
    }

    #[inline(always)]
    pub(super) fn exit() {}

    #[inline(always)]
    pub(super) fn compiler_exit() {}

    #[inline(always)]
    pub(super) unsafe fn compiler_exit_with(_state: *const DeferState) {}

    #[inline(always)]
    pub(super) fn depth() -> usize {
        0
    }

    #[inline(always)]
    pub(super) fn is_pending() -> bool {
        false
    }

    #[inline(always)]
    pub(super) fn mark_pending() {}

    #[inline(always)]
    pub(super) fn clear_pending() {}

    #[inline(always)]
    pub(super) fn last_cause() -> u32 {
        0
    }

    #[inline(always)]
    pub(super) fn poison() {}

    #[inline(always)]
    pub(super) fn clear_poison() -> bool {
        false
    }

    #[inline(always)]
    pub(super) fn check_poll_boundary_depth() -> (usize, bool) {
        (0, false)
    }

    #[inline(always)]
    pub(super) fn load_raw_depth() -> usize {
        0
    }

    #[inline(always)]
    pub(super) fn store_raw_depth(_raw: usize) {}

    #[inline(always)]
    pub(super) fn swap_raw_depth(_raw: usize) -> usize {
        0
    }

    #[inline(always)]
    pub(super) fn explicit_depth() -> usize {
        0
    }

    #[inline(always)]
    pub(super) fn store_explicit_depth(_depth: usize) {}

    #[inline(always)]
    pub(super) fn swap_explicit_depth(_depth: usize) -> usize {
        0
    }

    #[inline(always)]
    pub(super) fn is_hard_poll_active() -> bool {
        false
    }

    #[inline(always)]
    pub(super) fn set_hard_poll_active(_active: bool) -> bool {
        false
    }
}

/// Enters a preemption-deferred critical section on the calling thread.
#[unstable(feature = "preempt", issue = "none")]
#[rustc_allow_const_fn_unstable(const_eval_select)]
#[inline]
pub const fn enter() {
    #[inline(always)]
    const fn ct() {}
    #[inline]
    fn rt() {
        imp::enter();
    }
    crate::intrinsics::const_eval_select((), ct, rt);
}

/// Enters a compiler-inserted deferral section and records its outermost cause.
#[doc(hidden)]
#[unstable(feature = "preempt", issue = "none")]
#[rustc_diagnostic_item = "preempt_compiler_enter"]
#[cfg_attr(preempt_compiler, inline(never))]
#[cfg_attr(not(preempt_compiler), inline(always))]
pub fn compiler_enter(cause_id: u32) -> *const DeferState {
    imp::enter_with_cause(cause_id)
}

/// Enters a compiler-inserted deferral section without recording a cause ID.
#[doc(hidden)]
#[unstable(feature = "preempt", issue = "none")]
#[rustc_diagnostic_item = "preempt_compiler_enter_fast"]
#[cfg_attr(preempt_compiler, inline(never))]
#[cfg_attr(not(preempt_compiler), inline(always))]
pub fn compiler_enter_fast() -> *const DeferState {
    imp::enter_fast()
}

/// Exits a compiler-inserted deferral section.
#[doc(hidden)]
#[unstable(feature = "preempt", issue = "none")]
#[rustc_diagnostic_item = "preempt_compiler_exit"]
#[cfg_attr(preempt_compiler, inline(never))]
#[cfg_attr(not(preempt_compiler), inline(always))]
pub fn compiler_exit() {
    imp::compiler_exit();
}

/// Exits a compiler-inserted deferral section using its state token.
#[doc(hidden)]
#[unstable(feature = "preempt", issue = "none")]
#[rustc_diagnostic_item = "preempt_compiler_exit_with"]
#[cfg_attr(preempt_compiler, inline(never))]
#[cfg_attr(not(preempt_compiler), inline(always))]
pub unsafe fn compiler_exit_with(state: *const DeferState) {
    unsafe { imp::compiler_exit_with(state) };
}

/// Poisons the current deferral depth until a runtime poll boundary clears it.
#[doc(hidden)]
#[unstable(feature = "preempt", issue = "none")]
#[rustc_diagnostic_item = "preempt_compiler_poison"]
#[cfg_attr(preempt_compiler, inline(never))]
#[cfg_attr(not(preempt_compiler), inline(always))]
pub fn compiler_poison() {
    imp::poison();
}

/// Polls the runtime when no deferral or poison is active and a preemption is pending.
#[doc(hidden)]
#[unstable(feature = "preempt", issue = "none")]
#[rustc_diagnostic_item = "preempt_compiler_poll_point"]
#[cfg_attr(preempt_compiler, inline(never))]
#[cfg_attr(not(preempt_compiler), inline(always))]
pub fn compiler_poll_point() {
    #[cfg(preempt_compiler)]
    if imp::is_pending() {
        let (count, poisoned) = imp::check_poll_boundary_depth();
        if count == 0 && !poisoned {
            poll_point_slow();
        }
    }
}

#[cfg(preempt_compiler)]
#[cold]
#[inline(never)]
fn poll_point_slow() {
    unsafe extern "C" {
        safe fn __rust_preempt_poll_point();
    }
    __rust_preempt_poll_point();
}

/// A token for a task-local compiler deferral domain.
#[unstable(feature = "preempt", issue = "none")]
#[derive(Debug)]
pub struct TaskDeferDomain {
    #[cfg(all(
        preempt_compiler,
        target_thread_local,
        target_has_atomic = "ptr",
        target_has_atomic = "8"
    ))]
    saved_compiler_depth: usize,
    _not_send: PhantomData<*const ()>,
}

/// Guard that restores the previous hard-poll state when dropped.
#[unstable(feature = "preempt", issue = "none")]
#[derive(Debug)]
pub struct HardPollGuard {
    #[cfg(all(
        preempt_compiler,
        target_thread_local,
        target_has_atomic = "ptr",
        target_has_atomic = "8"
    ))]
    prev_active: bool,
    _not_send: PhantomData<*const ()>,
}

#[cfg(all(
    preempt_compiler,
    target_thread_local,
    target_has_atomic = "ptr",
    target_has_atomic = "8"
))]
#[unstable(feature = "preempt", issue = "none")]
impl Drop for HardPollGuard {
    #[inline(always)]
    fn drop(&mut self) {
        let _ = imp::set_hard_poll_active(self.prev_active);
    }
}

#[unstable(feature = "preempt", issue = "none")]
impl !crate::marker::PreemptValue for TaskDeferDomain {}

/// Enters a clean compiler-deferral domain for a task poll.
#[unstable(feature = "preempt", issue = "none")]
#[inline]
pub fn enter_task_domain() -> TaskDeferDomain {
    #[cfg(all(
        preempt_compiler,
        target_thread_local,
        target_has_atomic = "ptr",
        target_has_atomic = "8"
    ))]
    {
        let state = imp::state_ref();
        let explicit_depth = state.explicit_depth();
        assert!(explicit_depth == 0, "task boundary entered with an active explicit deferral");
        compiler_fence(Ordering::SeqCst);
        let saved_compiler_depth = state.depth.load(Ordering::Relaxed);
        state.depth.store(saved_compiler_depth & POISON_BIT, Ordering::Relaxed);
        compiler_fence(Ordering::SeqCst);
        TaskDeferDomain { saved_compiler_depth, _not_send: PhantomData }
    }
    #[cfg(not(all(
        preempt_compiler,
        target_thread_local,
        target_has_atomic = "ptr",
        target_has_atomic = "8"
    )))]
    {
        TaskDeferDomain { _not_send: PhantomData }
    }
}

/// Attempts to enter a task compiler-deferral domain inside an active hard-poll window.
///
/// Returns `None` when the window is inactive or an explicit deferral is active.
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn try_enter_task_domain() -> Option<TaskDeferDomain> {
    #[cfg(all(
        preempt_compiler,
        target_thread_local,
        target_has_atomic = "ptr",
        target_has_atomic = "8"
    ))]
    {
        let state = imp::state_ref();
        if state.explicit_state.load(Ordering::Relaxed) != HARD_POLL_ACTIVE_BIT {
            return None;
        }
        let send_ptr = state.send_state.load(Ordering::Relaxed);
        if !send_ptr.is_null() {
            // SAFETY: `send_ptr` points to this thread's live `Atomic<usize>`.
            if unsafe { (*send_ptr).load(Ordering::Acquire) } != 0 {
                return None;
            }
        }
        compiler_fence(Ordering::SeqCst);
        let saved_compiler_depth = state.depth.load(Ordering::Relaxed);
        state.depth.store(saved_compiler_depth & POISON_BIT, Ordering::Relaxed);
        compiler_fence(Ordering::SeqCst);
        Some(TaskDeferDomain { saved_compiler_depth, _not_send: PhantomData })
    }
    #[cfg(not(all(
        preempt_compiler,
        target_thread_local,
        target_has_atomic = "ptr",
        target_has_atomic = "8"
    )))]
    {
        None
    }
}

#[cfg(all(
    preempt_compiler,
    target_thread_local,
    target_has_atomic = "ptr",
    target_has_atomic = "8"
))]
impl Drop for TaskDeferDomain {
    #[inline(always)]
    fn drop(&mut self) {
        let state = imp::state_ref();
        compiler_fence(Ordering::SeqCst);
        let returned_depth = state.depth.load(Ordering::Relaxed);
        let saved_count = self.saved_compiler_depth & DEPTH_MASK;
        let returned_count = returned_depth & DEPTH_MASK;
        let count = saved_count.saturating_add(returned_count).min(DEPTH_MASK);
        let poison = (self.saved_compiler_depth | returned_depth) & POISON_BIT;
        state.depth.store(count | poison, Ordering::Relaxed);
        compiler_fence(Ordering::SeqCst);
    }
}

/// Returns whether the calling thread is inside a hard-poll window.
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn is_hard_poll_active() -> bool {
    imp::is_hard_poll_active()
}

/// Sets the hard-poll state and returns its previous value.
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn set_hard_poll_active(active: bool) -> bool {
    imp::set_hard_poll_active(active)
}

/// Enters a hard-poll window that restores the previous state when dropped.
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn enter_hard_poll() -> HardPollGuard {
    #[cfg(all(
        preempt_compiler,
        target_thread_local,
        target_has_atomic = "ptr",
        target_has_atomic = "8"
    ))]
    {
        let prev_active = imp::set_hard_poll_active(true);
        HardPollGuard { prev_active, _not_send: PhantomData }
    }
    #[cfg(not(all(
        preempt_compiler,
        target_thread_local,
        target_has_atomic = "ptr",
        target_has_atomic = "8"
    )))]
    {
        HardPollGuard { _not_send: PhantomData }
    }
}

/// Exits a preemption-deferred critical section on the calling thread, invoking
/// the registered yield hook if outermost exit observes a pending preemption.
#[unstable(feature = "preempt", issue = "none")]
#[rustc_diagnostic_item = "preempt_releases_deferral"]
#[rustc_allow_const_fn_unstable(const_eval_select)]
#[inline]
pub const fn exit() {
    #[inline(always)]
    const fn ct() {}
    #[inline]
    fn rt() {
        imp::exit();
    }
    crate::intrinsics::const_eval_select((), ct, rt);
}

/// Returns a stable pointer to the calling thread's [`DeferState`].
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn current_state() -> *const DeferState {
    imp::current_state()
}

/// Returns the calling thread's current deferral nesting depth.
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn depth() -> usize {
    imp::depth()
}

/// Returns `true` if a deferred preemption is currently latched on the calling thread.
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn is_pending() -> bool {
    imp::is_pending()
}

/// Latches a deferred preemption pending on the calling thread.
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn mark_pending() {
    imp::mark_pending();
}

/// Clears any latched pending preemption on the calling thread.
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn clear_pending() {
    imp::clear_pending();
}

/// Returns the cause recorded for the outermost compiler-inserted deferral.
#[doc(hidden)]
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn last_cause() -> u32 {
    imp::last_cause()
}

/// Clears the deferral poison flag and returns whether it was set.
#[doc(hidden)]
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn clear_poison() -> bool {
    imp::clear_poison()
}

/// Returns the non-poisoned depth and whether compiler poison is active.
#[doc(hidden)]
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn check_poll_boundary_depth() -> (usize, bool) {
    imp::check_poll_boundary_depth()
}

/// Loads the calling thread's raw deferral depth word, including the poison bit.
#[doc(hidden)]
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn load_raw_depth() -> usize {
    imp::load_raw_depth()
}

/// Stores the calling thread's raw deferral depth word, including the poison bit.
#[doc(hidden)]
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn store_raw_depth(raw: usize) {
    imp::store_raw_depth(raw);
}

/// Swaps the calling thread's raw deferral depth word, including the poison bit,
/// returning the previous raw word.
#[doc(hidden)]
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn swap_raw_depth(raw: usize) -> usize {
    imp::swap_raw_depth(raw)
}

/// Returns the calling thread's explicit (non-compiler-inserted) deferral
/// nesting depth, including cross-thread `Send` deferral guards.
#[doc(hidden)]
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn explicit_depth() -> usize {
    imp::explicit_depth()
}

/// Stores the calling thread's explicit thread-local deferral depth counter.
#[doc(hidden)]
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn store_explicit_depth(depth: usize) {
    imp::store_explicit_depth(depth);
}

/// Swaps the calling thread's explicit thread-local deferral depth counter,
/// returning the previous value.
#[doc(hidden)]
#[unstable(feature = "preempt", issue = "none")]
#[inline(always)]
pub fn swap_explicit_depth(depth: usize) -> usize {
    imp::swap_explicit_depth(depth)
}

/// Zero-sized RAII guard keeping preemption deferred on the current thread
/// until dropped.
#[must_use = "dropping DeferGuard immediately exits the preemption deferral section"]
#[unstable(feature = "preempt", issue = "none")]
pub struct DeferGuard {
    _not_send: PhantomData<*mut ()>,
}

#[unstable(feature = "preempt", issue = "none")]
impl !crate::marker::PreemptGuardFree for DeferGuard {}
#[unstable(feature = "preempt", issue = "none")]
impl !crate::marker::PreemptValue for DeferGuard {}

// SAFETY: Sharing `&DeferGuard` across threads cannot move or drop it off its
// originating OS thread.
#[unstable(feature = "preempt", issue = "none")]
unsafe impl Sync for DeferGuard {}

#[unstable(feature = "preempt", issue = "none")]
impl fmt::Debug for DeferGuard {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DeferGuard").finish_non_exhaustive()
    }
}

impl DeferGuard {
    /// Enters a preemption-deferred critical section and returns an RAII guard.
    #[unstable(feature = "preempt", issue = "none")]
    #[rustc_diagnostic_item = "preempt_acquires_deferral"]
    #[inline(always)]
    pub fn new() -> Self {
        enter();
        Self { _not_send: PhantomData }
    }

    /// Consumes the guard without exiting the preemption-deferred critical section.
    #[unstable(feature = "preempt", issue = "none")]
    #[inline(always)]
    pub fn disarm(self) {
        mem::forget(self);
    }
}

#[unstable(feature = "preempt", issue = "none")]
impl Drop for DeferGuard {
    #[inline(always)]
    fn drop(&mut self) {
        exit();
    }
}
