#[cfg(preempt_compiler)]
use crate::sys::preempt;

cfg_select! {
    any(
        all(target_os = "windows", not(target_vendor = "win7")),
        target_os = "linux",
        target_os = "android",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "motor",
        target_os = "dragonfly",
        all(target_family = "wasm", target_feature = "atomics"),
        target_os = "hermit",
        all(target_os = "wasi", target_env = "p3"),
    ) => {
        mod futex;
        #[cfg(preempt_compiler)]
        use futex::Mutex as Imp;
        #[cfg(not(preempt_compiler))]
        pub use futex::Mutex;
    }
    target_os = "fuchsia" => {
        mod fuchsia;
        #[cfg(preempt_compiler)]
        use fuchsia::Mutex as Imp;
        #[cfg(not(preempt_compiler))]
        pub use fuchsia::Mutex;
    }
    any(target_family = "unix", target_os = "teeos") => {
        mod pthread;
        #[cfg(preempt_compiler)]
        use pthread::Mutex as Imp;
        #[cfg(not(preempt_compiler))]
        pub use pthread::Mutex;
    }
    all(target_os = "windows", target_vendor = "win7") => {
        mod windows7;
        #[cfg(preempt_compiler)]
        use windows7::Mutex as Imp;
        #[cfg(not(preempt_compiler))]
        pub use windows7::{Mutex, raw};
        #[cfg(preempt_compiler)]
        #[inline]
        pub unsafe fn raw(m: &Mutex) -> *mut crate::sys::c::SRWLOCK {
            unsafe { windows7::raw(&m.inner) }
        }
    }
    all(target_vendor = "fortanix", target_env = "sgx") => {
        mod sgx;
        #[cfg(preempt_compiler)]
        use sgx::Mutex as Imp;
        #[cfg(not(preempt_compiler))]
        pub use sgx::Mutex;
    }
    target_os = "solid_asp3" => {
        mod itron;
        #[cfg(preempt_compiler)]
        use itron::Mutex as Imp;
        #[cfg(not(preempt_compiler))]
        pub use itron::Mutex;
    }
    target_os = "xous" => {
        mod xous;
        #[cfg(preempt_compiler)]
        use xous::Mutex as Imp;
        #[cfg(not(preempt_compiler))]
        pub use xous::Mutex;
    }
    _ => {
        mod no_threads;
        #[cfg(preempt_compiler)]
        use no_threads::Mutex as Imp;
        #[cfg(not(preempt_compiler))]
        pub use no_threads::Mutex;
    }
}

#[cfg(preempt_compiler)]
pub struct Mutex {
    pub(in crate::sys::sync) inner: Imp,
}

#[cfg(preempt_compiler)]
impl Mutex {
    #[inline]
    pub const fn new() -> Self {
        Self { inner: Imp::new() }
    }

    #[inline]
    pub fn lock(&self) {
        let defer = preempt::DeferGuard::new();
        self.lock_no_defer();
        defer.disarm();
    }

    #[inline]
    pub fn try_lock(&self) -> bool {
        let defer = preempt::DeferGuard::new();
        #[allow(unused_unsafe)]
        if unsafe { self.inner.try_lock() } {
            defer.disarm();
            true
        } else {
            false
        }
    }

    #[inline]
    pub unsafe fn unlock(&self) {
        unsafe { self.unlock_no_defer() };
        preempt::exit();
    }

    #[inline]
    pub(in crate::sys::sync) fn lock_no_defer(&self) {
        #[allow(unused_unsafe)]
        unsafe {
            self.inner.lock();
        }
    }

    #[inline]
    pub(in crate::sys::sync) unsafe fn unlock_no_defer(&self) {
        unsafe { self.inner.unlock() };
    }
}
