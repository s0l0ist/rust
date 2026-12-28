#![deny(unsafe_op_in_unsafe_fn)]
#![rustc_preempt_runtime]

#[unstable(feature = "preempt", issue = "none")]
pub use core::sync::preempt::{
    DeferGuard, DeferState, clear_pending, current_state, depth, enter, exit, is_pending,
    mark_pending,
};

#[cfg(all(preempt_compiler, target_thread_local, target_has_atomic = "ptr", target_has_atomic = "8"))]
use crate::ptr;
#[cfg(all(preempt_compiler, target_thread_local, target_has_atomic = "ptr", target_has_atomic = "8"))]
use crate::sync::atomic::{AtomicPtr, Ordering};

/// Guard representing `exit_slow`'s temporary deferral hold while the
/// registered yield hook executes.
///
/// Call [`YieldGuard::suspend`] after disabling asynchronous preemption on the
/// worker thread to release the hold around a synchronous context switch.
/// Dropping the guard without calling `suspend` releases the hold without
/// re-entering the yield hook.
#[unstable(feature = "preempt", issue = "none")]
pub struct YieldGuard {
    _private: crate::marker::PhantomData<*mut ()>,
}

#[unstable(feature = "preempt", issue = "none")]
impl !crate::marker::PreemptGuardFree for YieldGuard {}
#[unstable(feature = "preempt", issue = "none")]
impl !crate::marker::PreemptValue for YieldGuard {}

#[unstable(feature = "preempt", issue = "none")]
impl crate::fmt::Debug for YieldGuard {
    fn fmt(&self, f: &mut crate::fmt::Formatter<'_>) -> crate::fmt::Result {
        f.debug_struct("YieldGuard").finish_non_exhaustive()
    }
}

impl YieldGuard {
    /// Releases `exit_slow`'s temporary deferral hold and clears any stray
    /// pending flag around `f` (typically a synchronous context switch).
    #[unstable(feature = "preempt", issue = "none")]
    #[inline]
    pub fn suspend<R>(self, f: impl FnOnce() -> R) -> R {
        crate::mem::forget(self);
        clear_pending();
        imp::release_yield_hold();
        f()
    }
}

#[unstable(feature = "preempt", issue = "none")]
impl Drop for YieldGuard {
    #[inline(always)]
    fn drop(&mut self) {
        imp::release_yield_hold();
    }
}

/// Process-wide cold yield hook invoked when outermost deferral exits with
/// `pending == true` and the thread is not unwinding.
#[cfg(all(preempt_compiler, target_thread_local, target_has_atomic = "ptr", target_has_atomic = "8"))]
static ON_DEFER_EXIT: AtomicPtr<()> = AtomicPtr::new(ptr::null_mut());

/// Registers or clears (`None`) the process-wide deferral-exit yield hook and
/// returns the previously registered hook.
pub fn set_yield_hook(hook: Option<fn(YieldGuard)>) -> Option<fn(YieldGuard)> {
    #[cfg(all(preempt_compiler, target_thread_local, target_has_atomic = "ptr", target_has_atomic = "8"))]
    {
    let new_ptr = match hook {
        Some(f) => f as *mut (),
        None => ptr::null_mut(),
    };
    let prev = ON_DEFER_EXIT.swap(new_ptr, Ordering::AcqRel);
    if prev.is_null() {
        None
    } else {
        // SAFETY: `ON_DEFER_EXIT` only ever stores null or a `fn(YieldGuard)`
        // pointer written by `set_yield_hook`.
        Some(unsafe { crate::mem::transmute::<*mut (), fn(YieldGuard)>(prev) })
    }
    }
    #[cfg(not(all(preempt_compiler, target_thread_local, target_has_atomic = "ptr", target_has_atomic = "8")))]
    {
        let _ = hook;
        None
    }
}

#[cfg(all(preempt_compiler, target_thread_local, target_has_atomic = "ptr", target_has_atomic = "8"))]
#[inline(always)]
fn has_yield_hook() -> bool {
    !ON_DEFER_EXIT.load(Ordering::Relaxed).is_null()
}

#[cfg(all(preempt_compiler, target_thread_local, target_has_atomic = "ptr", target_has_atomic = "8"))]
mod imp {
    use super::{ON_DEFER_EXIT, YieldGuard, has_yield_hook};
    use crate::ptr;
    use crate::sync::Arc;
    use crate::sync::atomic::{Atomic, AtomicBool, AtomicUsize, Ordering, compiler_fence};

    #[thread_local]
    static SEND_INIT_GUARD: AtomicBool = AtomicBool::new(false);

    struct ResetInitGuard;
    impl Drop for ResetInitGuard {
        fn drop(&mut self) {
            SEND_INIT_GUARD.store(false, Ordering::Relaxed);
        }
    }

    struct SendDepthSlot(Arc<Atomic<usize>>);

    impl Drop for SendDepthSlot {
        fn drop(&mut self) {
            // SAFETY: Accessed on the owning thread while its TLS is live.
            let state = unsafe { &*core::sync::preempt::current_state() };
            state.store_send_state(ptr::null_mut(), Ordering::Release);
        }
    }

    thread_local! {
        static SEND_DEPTH: SendDepthSlot = {
            let counter = Arc::new(AtomicUsize::new(0));
            let raw = Arc::as_ptr(&counter).cast_mut();
            // SAFETY: Accessed on the owning thread while its TLS is live.
            let state = unsafe { &*core::sync::preempt::current_state() };
            state.store_send_state(raw, Ordering::Release);
            SendDepthSlot(counter)
        };
    }

    #[inline(always)]
    pub(super) fn release_yield_hold() {
        // SAFETY: Accessed on the calling thread.
        let state = unsafe { &*core::sync::preempt::current_state() };
        state.release_yield_hold();
    }

    #[inline]
    pub(super) fn enter_send() -> *mut () {
        if !has_yield_hook() {
            return ptr::null_mut();
        }
        // SAFETY: Accessed on the calling thread.
        let state = unsafe { &*core::sync::preempt::current_state() };
        if state.load_send_state(Ordering::Relaxed).is_null() {
            return enter_send_init();
        }
        SEND_DEPTH
            .try_with(|slot| {
                slot.0.fetch_add(1, Ordering::AcqRel);
                compiler_fence(Ordering::SeqCst);
                Arc::into_raw(Arc::clone(&slot.0)).cast_mut().cast::<()>()
            })
            .unwrap_or(ptr::null_mut())
    }

    #[cold]
    #[inline(never)]
    fn enter_send_init() -> *mut () {
        let _local = super::DeferGuard::new();
        if SEND_INIT_GUARD.load(Ordering::Relaxed) {
            return ptr::null_mut();
        }
        SEND_INIT_GUARD.store(true, Ordering::Relaxed);
        let _reset = ResetInitGuard;
        SEND_DEPTH
            .try_with(|slot| {
                slot.0.fetch_add(1, Ordering::AcqRel);
                compiler_fence(Ordering::SeqCst);
                Arc::into_raw(Arc::clone(&slot.0)).cast_mut().cast::<()>()
            })
            .unwrap_or(ptr::null_mut())
    }

    #[inline]
    pub(super) unsafe fn exit_send(token: *mut ()) {
        if token.is_null() {
            return;
        }
        compiler_fence(Ordering::SeqCst);
        let ptr = token.cast::<Atomic<usize>>().cast_const();
        // SAFETY: By caller contract, non-null tokens were produced by
        // `enter_send` (via `Arc::into_raw`) and are passed to `exit_send`
        // at most once.
        let arc = unsafe { Arc::from_raw(ptr) };
        let prev = arc.fetch_sub(1, Ordering::Release);
        compiler_fence(Ordering::SeqCst);
        // SAFETY: Accessed on the calling thread.
        let state = unsafe { &*core::sync::preempt::current_state() };
        let same_thread = state.load_send_state(Ordering::Relaxed).cast_const() == ptr;
        if same_thread {
            drop(arc);
            if prev == 1 && state.load_depth(Ordering::Relaxed) == 0 && state.is_pending() {
                exit_slow();
            }
        } else {
            // If the originating thread already exited, dropping the final
            // `Arc` deallocates via the global allocator; stay deferred on the
            // dropping thread across `drop(arc)`.
            let _defer = super::DeferGuard::new();
            drop(arc);
        }
    }

    #[cold]
    #[inline(never)]
    pub(super) fn exit_slow() {
        // SAFETY: Accessed on the calling thread.
        let state = unsafe { &*core::sync::preempt::current_state() };
        // Re-arm `depth = 1` across `exit_slow()` so a second signal cannot
        // asynchronously preempt us inside `exit_slow()` or the yield hook
        // before the runtime transitions `poll_state` out of `HardPolling`.
        state.enter_yield_hold();

        let guard = YieldGuard { _private: crate::marker::PhantomData };

        let send_ptr = state.load_send_state(Ordering::Acquire);
        // SAFETY: Accessed on the owning thread while `SEND_DEPTH` is live.
        if !send_ptr.is_null() && unsafe { (*send_ptr).load(Ordering::Acquire) > 0 } {
            return;
        }
        // If an async preemption already captured and resumed between
        // `depth.store(0)` in `exit()` and `enter_yield_hold()` above, it cleared
        // `pending` to `false`; bail out so we do not double-suspend.
        if !state.take_pending() {
            return;
        }
        let hook = ON_DEFER_EXIT.load(Ordering::Acquire);
        if !hook.is_null() && !crate::panicking::panicking() {
            struct YieldHookUnwindGuard;
            impl Drop for YieldHookUnwindGuard {
                fn drop(&mut self) {
                    rtabort!("preemption yield hook panicked");
                }
            }
            // SAFETY: `ON_DEFER_EXIT` only stores a `fn(YieldGuard)` written by
            // `set_yield_hook`.
            let f: fn(YieldGuard) =
                unsafe { crate::mem::transmute::<*mut (), fn(YieldGuard)>(hook) };
            let unwind_guard = YieldHookUnwindGuard;
            f(guard);
            crate::mem::forget(unwind_guard);
        }
    }

    #[cfg(not(test))]
    #[inline]
    pub(super) fn poll_point() {
        let (depth, poisoned) = core::sync::preempt::check_poll_boundary_depth();
        // SAFETY: Accessed on the calling thread.
        let state = unsafe { &*core::sync::preempt::current_state() };
        if depth == 0 && !poisoned && state.is_pending() {
            exit_slow();
        }
    }
}

#[cfg(not(all(preempt_compiler, target_thread_local, target_has_atomic = "ptr", target_has_atomic = "8")))]
mod imp {
    use crate::ptr;

    #[inline(always)]
    pub(super) fn release_yield_hold() {}

    #[inline(always)]
    pub(super) fn enter_send() -> *mut () {
        ptr::null_mut()
    }

    #[inline(always)]
    pub(super) unsafe fn exit_send(_token: *mut ()) {}

    #[cfg(all(preempt_compiler, not(test)))]
    #[inline(always)]
    pub(super) fn exit_slow() {}

    #[cfg(all(preempt_compiler, not(test)))]
    #[inline(always)]
    pub(super) fn poll_point() {}
}

/// Enters a cross-thread-droppable deferral section and returns an opaque
/// pointer token to pass to [`exit_send`].
#[inline]
pub fn enter_send() -> *mut () {
    imp::enter_send()
}

/// Exits a cross-thread-droppable deferral section identified by `token`.
///
/// # Safety
///
/// `token` must either be null or a pointer returned by [`enter_send`] that has
/// not yet been passed to `exit_send`.
#[inline]
pub unsafe fn exit_send(token: *mut ()) {
    unsafe { imp::exit_send(token) };
}

#[cfg(all(preempt_compiler, not(test)))]
#[unsafe(no_mangle)]
pub extern "C" fn __rust_preempt_defer_enter() {
    enter();
}

#[cfg(all(preempt_compiler, not(test)))]
#[unsafe(no_mangle)]
pub extern "C" fn __rust_preempt_defer_exit() {
    exit();
}

#[cfg(all(preempt_compiler, not(test)))]
#[unsafe(no_mangle)]
pub extern "C" fn __rust_preempt_defer_exit_slow() {
    imp::exit_slow();
}

#[cfg(all(preempt_compiler, not(test)))]
#[unsafe(no_mangle)]
pub extern "C" fn __rust_preempt_defer_enter_send() -> *mut () {
    enter_send()
}

#[cfg(all(preempt_compiler, not(test)))]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn __rust_preempt_defer_exit_send(token: *mut ()) {
    unsafe { exit_send(token) };
}

#[cfg(all(preempt_compiler, not(test)))]
#[unsafe(no_mangle)]
pub extern "C" fn __rust_preempt_poll_point() {
    imp::poll_point();
}

#[cfg(all(preempt_compiler, not(test)))]
#[unsafe(no_mangle)]
pub extern "C" fn __rust_preempt_defer_is_pending() -> bool {
    is_pending()
}
