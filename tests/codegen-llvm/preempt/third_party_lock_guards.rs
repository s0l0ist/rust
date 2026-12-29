//@ edition: 2021
//@ compile-flags: -C opt-level=3 -Z preempt-mode=hybrid

#![feature(preempt)]
#![crate_type = "lib"]

use std::cell::UnsafeCell;
use std::collections::VecDeque;
use std::marker::PhantomData;
use std::ops::{Deref, DerefMut};
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};

#[repr(align(64))]
pub struct CachePadded<T>(T);

pub struct MyRwLock<T> {
    state: AtomicU8,
    value: UnsafeCell<T>,
}

impl<T> MyRwLock<T> {
    pub fn new(value: T) -> Self {
        Self { state: AtomicU8::new(0), value: UnsafeCell::new(value) }
    }

    #[inline]
    fn acquire_write(&self) {
        while self.state.compare_exchange_weak(0, 1, Ordering::Acquire, Ordering::Relaxed).is_err() {
            std::hint::spin_loop();
        }
    }

    fn release_write(&self) {
        rwlock_release_write_hook(&self.state);
    }

    #[inline]
    fn write(&self) -> MyRwLockWriteGuard<'_, T> {
        self.acquire_write();
        MyRwLockWriteGuard { lock: self, _not_send: PhantomData }
    }
}

#[no_mangle]
#[inline(never)]
pub fn rwlock_release_write_hook(state: &AtomicU8) {
    state.store(0, Ordering::Release);
}

pub struct MyRwLockWriteGuard<'a, T> {
    lock: &'a MyRwLock<T>,
    _not_send: PhantomData<*mut ()>,
}

impl<T> Deref for MyRwLockWriteGuard<'_, T> {
    type Target = T;

    fn deref(&self) -> &T {
        unsafe { &*self.lock.value.get() }
    }
}

impl<T> DerefMut for MyRwLockWriteGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        unsafe { &mut *self.lock.value.get() }
    }
}

impl<T> Drop for MyRwLockWriteGuard<'_, T> {
    fn drop(&mut self) {
        self.lock.release_write();
    }
}

#[inline(never)]
#[no_mangle]
pub fn sharded_write_guard(
    shards: &Box<[CachePadded<MyRwLock<Vec<u64>>>]>,
    index: usize,
) -> MyRwLockWriteGuard<'_, Vec<u64>> {
    shards[index].0.write()
}

// Caller of out-of-line `sharded_write_guard` receives `ReturnObligation::TiedToReturn`
// and holds deferral across `sharded_write_guard`, `push_one`, and `rwlock_release_write_hook`.
// CHECK-LABEL: define{{.*}}@caller_uses_sharded_guard(
// CHECK-NOT: section "{{.*}}preempt_safe"
// CHECK: {{(tail )?}}call {{.*}}ptr @{{.*}}compiler_enter_fast{{.*}}()
// CHECK-NOT: compiler_exit
// CHECK: {{call|invoke}}{{.*}}@sharded_write_guard(
// CHECK: {{call|invoke}}{{.*}}push_one(
// CHECK-NOT: compiler_exit
// CHECK: call void @{{(rwlock_release_write_hook|raw_mutex_unlock_hook)}}(
// CHECK: {{(tail )?}}call void @{{.*}}compiler_exit_with{{.*}}(ptr {{.*}})
// CHECK: ret void
#[no_mangle]
pub fn caller_uses_sharded_guard(
    shards: &Box<[CachePadded<MyRwLock<Vec<u64>>>]>,
    index: usize,
    value: u64,
) {
    let mut guard = sharded_write_guard(shards, index);
    push_one(&mut guard, value);
    drop(guard);
}

pub struct MyMutex<T> {
    locked: AtomicBool,
    value: UnsafeCell<T>,
}

impl<T> MyMutex<T> {
    pub fn new(value: T) -> Self {
        Self { locked: AtomicBool::new(false), value: UnsafeCell::new(value) }
    }

    #[inline]
    pub fn lock(&self) -> MyMutexGuard<'_, T> {
        while self.locked.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed).is_err() {
            std::hint::spin_loop();
        }
        MyMutexGuard { lock: self, _not_send: PhantomData }
    }
}

pub struct MyMutexGuard<'a, T> {
    lock: &'a MyMutex<T>,
    _not_send: PhantomData<*mut ()>,
}

impl<T> Deref for MyMutexGuard<'_, T> {
    type Target = T;

    fn deref(&self) -> &T {
        unsafe { &*self.lock.value.get() }
    }
}

impl<T> DerefMut for MyMutexGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        unsafe { &mut *self.lock.value.get() }
    }
}

#[no_mangle]
#[inline(never)]
pub fn raw_mutex_unlock_hook(locked: &AtomicBool) {
    locked.store(false, Ordering::Release);
}

impl<T> Drop for MyMutexGuard<'_, T> {
    fn drop(&mut self) {
        raw_mutex_unlock_hook(&self.lock.locked);
    }
}

#[inline(never)]
fn push_one(values: &mut Vec<u64>, value: u64) {
    values.push(value);
}

// CHECK-LABEL: define{{.*}}@inlined_mutex_push_then_drop(
// CHECK-NOT: section "{{.*}}preempt_safe"
// CHECK: {{(tail )?}}call {{.*}}ptr @{{.*}}compiler_enter_fast{{.*}}()
// CHECK: {{call|invoke}}{{.*}}push_one(
// CHECK-NOT: compiler_exit
// CHECK: call void @raw_mutex_unlock_hook
// CHECK: {{(tail )?}}call void @{{.*}}compiler_exit_with{{.*}}(ptr {{.*}})
// CHECK: ret
#[no_mangle]
pub fn inlined_mutex_push_then_drop(lock: &MyMutex<Vec<u64>>, value: u64) {
    let mut guard = lock.lock();
    push_one(&mut guard, value);
    drop(guard);
}

// CHECK-LABEL: define{{.*}}@nested_inlined_mutex_push(
// CHECK-NOT: section "{{.*}}preempt_safe"
// CHECK: {{(tail )?}}call {{.*}}ptr @{{.*}}compiler_enter_fast{{.*}}()
// CHECK-COUNT-2: call void @raw_mutex_unlock_hook
// CHECK: {{(tail )?}}call void @{{.*}}compiler_exit_with{{.*}}(ptr {{.*}})
// CHECK: ret
#[no_mangle]
pub fn nested_inlined_mutex_push(
    outer: &MyMutex<VecDeque<u64>>,
    inner: &MyMutex<u64>,
    take_inner: bool,
    value: u64,
) {
    let mut g_outer = outer.lock();
    if take_inner {
        let g_inner = inner.lock();
        drop(g_inner);
    }
    g_outer.push_back(value);
    drop(g_outer);
}
