#[cfg(preempt_compiler)]
use crate::sys::preempt;

cfg_select! {
    any(
        all(target_os = "windows", not(target_vendor = "win7")),
        target_os = "linux",
        target_os = "android",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "dragonfly",
        target_os = "fuchsia",
        all(target_family = "wasm", target_feature = "atomics"),
        target_os = "hermit",
        target_os = "motor",
        all(target_os = "wasi", target_env = "p3"),
    ) => {
        mod futex;
        #[cfg(preempt_compiler)]
        use futex::RwLock as Imp;
        #[cfg(not(preempt_compiler))]
        pub use futex::RwLock;
    }
    any(
        target_family = "unix",
        all(target_os = "windows", target_vendor = "win7"),
        all(target_vendor = "fortanix", target_env = "sgx"),
        target_os = "xous",
        target_os = "teeos",
    ) => {
        mod queue;
        #[cfg(preempt_compiler)]
        use queue::RwLock as Imp;
        #[cfg(not(preempt_compiler))]
        pub use queue::RwLock;
    }
    target_os = "solid_asp3" => {
        mod solid;
        #[cfg(preempt_compiler)]
        use solid::RwLock as Imp;
        #[cfg(not(preempt_compiler))]
        pub use solid::RwLock;
    }
    _ => {
        mod no_threads;
        #[cfg(preempt_compiler)]
        use no_threads::RwLock as Imp;
        #[cfg(not(preempt_compiler))]
        pub use no_threads::RwLock;
    }
}

#[cfg(preempt_compiler)]
pub struct RwLock {
    inner: Imp,
}

#[cfg(preempt_compiler)]
impl RwLock {
    #[inline]
    pub const fn new() -> Self {
        Self { inner: Imp::new() }
    }

    #[inline]
    pub fn read(&self) {
        let defer = preempt::DeferGuard::new();
        self.inner.read();
        defer.disarm();
    }

    #[inline]
    pub fn try_read(&self) -> bool {
        let defer = preempt::DeferGuard::new();
        if self.inner.try_read() {
            defer.disarm();
            true
        } else {
            false
        }
    }

    #[inline]
    pub fn write(&self) {
        let defer = preempt::DeferGuard::new();
        self.inner.write();
        defer.disarm();
    }

    #[inline]
    pub fn try_write(&self) -> bool {
        let defer = preempt::DeferGuard::new();
        if self.inner.try_write() {
            defer.disarm();
            true
        } else {
            false
        }
    }

    #[inline]
    pub unsafe fn read_unlock(&self) {
        unsafe { self.inner.read_unlock() };
        preempt::exit();
    }

    #[inline]
    pub unsafe fn write_unlock(&self) {
        unsafe { self.inner.write_unlock() };
        preempt::exit();
    }

    #[inline]
    pub unsafe fn downgrade(&self) {
        unsafe { self.inner.downgrade() };
    }
}
