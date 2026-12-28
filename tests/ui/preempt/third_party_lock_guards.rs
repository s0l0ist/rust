//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]

use std::cell::UnsafeCell;
use std::collections::VecDeque;
use std::future::Future;
use std::marker::PhantomData;
use std::mem::{self, ManuallyDrop};
use std::ops::{Deref, DerefMut};
use std::panic::{self, AssertUnwindSafe};
use std::pin::Pin;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU8, AtomicUsize, Ordering};
use std::sync::preempt::{check_poll_boundary_depth, clear_poison, depth};
use std::sync::{mpsc, Arc};
use std::task::{Context, Poll, Waker};

#[repr(align(64))]
struct CachePadded<T>(T);

struct MyRwLock<T> {
    state: AtomicU8,
    value: UnsafeCell<T>,
}

impl<T> MyRwLock<T> {
    fn new(value: T) -> Self {
        Self { state: AtomicU8::new(0), value: UnsafeCell::new(value) }
    }

    fn acquire_write(&self) {
        while self.state.compare_exchange_weak(0, 1, Ordering::Acquire, Ordering::Relaxed).is_err() {
            std::hint::spin_loop();
        }
    }

    fn release_write(&self) {
        self.state.store(0, Ordering::Release);
    }

    fn write(&self) -> MyRwLockWriteGuard<'_, T> {
        self.acquire_write();
        MyRwLockWriteGuard { lock: self, _not_send: PhantomData }
    }
}

struct MyRwLockWriteGuard<'a, T> {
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
        assert!(depth() > 0);
        self.lock.release_write();
    }
}

#[inline(never)]
fn box_shard_write<'a, T>(
    shards: &'a Box<[CachePadded<MyRwLock<T>>]>,
    index: usize,
) -> MyRwLockWriteGuard<'a, T> {
    shards[index].0.write()
}

#[inline(never)]
fn box_shard_ref_mut<'a, T>(
    shards: &'a Box<[CachePadded<MyRwLock<T>>]>,
    index: usize,
) -> MyRefMut<'a, T> {
    let lock = &shards[index].0;
    lock.acquire_write();
    MyRefMut { lock, value: lock.value.get(), _not_send: PhantomData }
}

struct MyRefMut<'a, T> {
    lock: &'a MyRwLock<T>,
    value: *mut T,
    _not_send: PhantomData<*mut ()>,
}

unsafe impl<T> Send for MyRefMut<'_, T> {}

impl<T> Deref for MyRefMut<'_, T> {
    type Target = T;

    fn deref(&self) -> &T {
        unsafe { &*self.value }
    }
}

impl<T> DerefMut for MyRefMut<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        unsafe { &mut *self.value }
    }
}

impl<T> Drop for MyRefMut<'_, T> {
    fn drop(&mut self) {
        assert!(depth() > 0);
        self.lock.release_write();
    }
}

#[inline(never)]
fn arc_shard_write<'a, T>(
    shards: &'a Arc<[MyRwLock<T>]>,
    index: usize,
) -> MyRwLockWriteGuard<'a, T> {
    shards[index].write()
}

#[inline(never)]
fn vec_shard_write<'a, T>(
    shards: &'a Vec<MyRwLock<T>>,
    index: usize,
) -> MyRwLockWriteGuard<'a, T> {
    shards[index].write()
}

#[inline(never)]
fn slice_shard_write<'a, T>(
    shards: &'a [MyRwLock<T>],
    index: usize,
) -> MyRwLockWriteGuard<'a, T> {
    shards[index].write()
}

#[inline(never)]
fn array_shard_write<'a, T>(
    shards: &'a [MyRwLock<T>; 4],
    index: usize,
) -> MyRwLockWriteGuard<'a, T> {
    shards[index].write()
}

struct MyRawMutex {
    locked: AtomicBool,
}

impl MyRawMutex {
    fn new() -> Self {
        Self { locked: AtomicBool::new(false) }
    }

    fn lock(&self) {
        while self.locked.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed).is_err() {
            std::hint::spin_loop();
        }
    }

    fn unlock(&self) {
        self.locked.store(false, Ordering::Release);
    }
}

struct MappedGuard<'a, T> {
    lock: &'a MyRawMutex,
    value: *mut T,
    _borrow: PhantomData<&'a mut T>,
    _not_send: PhantomData<*mut ()>,
}

impl<T> Deref for MappedGuard<'_, T> {
    type Target = T;

    fn deref(&self) -> &T {
        unsafe { &*self.value }
    }
}

impl<T> DerefMut for MappedGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        unsafe { &mut *self.value }
    }
}

impl<T> Drop for MappedGuard<'_, T> {
    fn drop(&mut self) {
        assert!(depth() > 0);
        self.lock.unlock();
    }
}

#[inline(never)]
fn mapped_guard<'a, T>(lock: &'a MyRawMutex, value: &'a mut T) -> MappedGuard<'a, T> {
    lock.lock();
    MappedGuard { lock, value, _borrow: PhantomData, _not_send: PhantomData }
}

struct MyMutex<T> {
    locked: AtomicBool,
    value: UnsafeCell<T>,
}

impl<T> MyMutex<T> {
    fn new(value: T) -> Self {
        Self { locked: AtomicBool::new(false), value: UnsafeCell::new(value) }
    }

    #[inline]
    fn lock(&self) -> MyMutexGuard<'_, T> {
        while self.locked.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed).is_err() {
            std::hint::spin_loop();
        }
        MyMutexGuard { lock: self, _not_send: PhantomData }
    }

    fn unlock(&self) {
        self.locked.store(false, Ordering::Release);
    }

    fn arc_guard(lock: Arc<Self>) -> ArcGuard<T> {
        while lock.locked.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed).is_err() {
            std::hint::spin_loop();
        }
        ArcGuard { lock, _not_send: PhantomData }
    }
}

struct MyMutexGuard<'a, T> {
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

impl<T> Drop for MyMutexGuard<'_, T> {
    fn drop(&mut self) {
        assert!(depth() > 0);
        self.lock.unlock();
    }
}

struct ArcGuard<T> {
    lock: Arc<MyMutex<T>>,
    _not_send: PhantomData<*mut ()>,
}

impl<T> Deref for ArcGuard<T> {
    type Target = T;

    fn deref(&self) -> &T {
        unsafe { &*self.lock.value.get() }
    }
}

impl<T> DerefMut for ArcGuard<T> {
    fn deref_mut(&mut self) -> &mut T {
        unsafe { &mut *self.lock.value.get() }
    }
}

impl<T> Drop for ArcGuard<T> {
    fn drop(&mut self) {
        assert!(depth() > 0);
        self.lock.unlock();
    }
}

struct SpinMutex<T> {
    locked: AtomicBool,
    value: UnsafeCell<T>,
}

impl<T> SpinMutex<T> {
    fn new(value: T) -> Self {
        Self { locked: AtomicBool::new(false), value: UnsafeCell::new(value) }
    }

    #[inline(always)]
    fn lock(&self) -> SpinGuard<'_, T> {
        while self.locked.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed).is_err() {
            std::hint::spin_loop();
        }
        SpinGuard {
            locked: &self.locked,
            value: self.value.get(),
            _borrow: PhantomData,
            _not_send: PhantomData,
        }
    }
}

struct SpinGuard<'a, T> {
    locked: &'a AtomicBool,
    value: *mut T,
    _borrow: PhantomData<&'a mut T>,
    _not_send: PhantomData<*mut ()>,
}

impl<T> Deref for SpinGuard<'_, T> {
    type Target = T;

    fn deref(&self) -> &T {
        unsafe { &*self.value }
    }
}

impl<T> DerefMut for SpinGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        unsafe { &mut *self.value }
    }
}

impl<T> Drop for SpinGuard<'_, T> {
    fn drop(&mut self) {
        assert!(depth() > 0);
        self.locked.store(false, Ordering::Release);
    }
}

struct DisjointMetrics {
    started: AtomicUsize,
    finished: AtomicUsize,
}

fn assert_clean() {
    assert_eq!(depth(), 0);
    assert!(!check_poll_boundary_depth().1);
}

#[inline(never)]
fn disjoint_fields_stay_preemptible(metrics: &DisjointMetrics) {
    metrics.started.fetch_add(1, Ordering::AcqRel);
    for i in 0..8 {
        assert_eq!(depth(), 0);
        std::hint::black_box(i);
    }
    metrics.finished.fetch_add(1, Ordering::Release);
}

#[inline(never)]
fn arc_operations_stay_preemptible(shared: &Arc<u64>) {
    let weak = Arc::downgrade(shared);
    assert_clean();
    let upgraded = weak.upgrade().unwrap();
    assert_clean();
    let cloned = Arc::clone(&upgraded);
    assert_clean();
    drop(cloned);
    drop(upgraded);
    drop(weak);
    assert_clean();
}

struct ArcSliceGuard<T> {
    shards: Arc<[MyRwLock<T>]>,
    idx: usize,
}

impl<T> Drop for ArcSliceGuard<T> {
    fn drop(&mut self) {
        assert!(depth() > 0);
        self.shards[self.idx].release_write();
    }
}

#[inline(never)]
fn arc_slice_guard_write<T>(shards: &Arc<[MyRwLock<T>]>, idx: usize) -> ArcSliceGuard<T> {
    shards[idx].acquire_write();
    ArcSliceGuard { shards: Arc::clone(shards), idx }
}

struct SharedBuildData {
    rows: AtomicUsize,
    _inner: MyMutex<u64>,
}

struct SharedInner<O> {
    state: AtomicUsize,
    output: UnsafeCell<Option<O>>,
}

unsafe impl<O: Send + Sync> Sync for SharedInner<O> {}

struct MockSharedFuture<O> {
    inner: Option<Arc<SharedInner<O>>>,
}

impl<O: Clone + Unpin> Future for MockSharedFuture<O> {
    type Output = O;

    #[inline(never)]
    fn poll(mut self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Self::Output> {
        let inner = self.inner.take().expect("polled twice");
        if inner.state.load(Ordering::Acquire) == 1 {
            let out = unsafe { (*inner.output.get()).as_ref().unwrap().clone() };
            return Poll::Ready(out);
        }
        self.inner = Some(inner);
        Poll::Pending
    }
}

#[derive(Clone)]
struct DropErr(#[allow(dead_code)] String);

struct OwnedAtomicBytes {
    ptr: *const u8,
    data: AtomicPtr<()>,
}

#[inline(never)]
fn shallow_clone_owned_atomic(atom: &AtomicPtr<()>, buf: *const u8) -> OwnedAtomicBytes {
    let cur = atom.load(Ordering::Acquire);
    OwnedAtomicBytes { ptr: buf, data: AtomicPtr::new(cur) }
}

fn poll_and_owned_atomic_false_positives() {
    let waker = Waker::noop();
    let mut cx = Context::from_waker(&waker);

    let data = Arc::new(SharedBuildData { rows: AtomicUsize::new(7), _inner: MyMutex::new(11) });
    let shared_arc_err: MockSharedFuture<Result<Arc<SharedBuildData>, Arc<String>>> =
        MockSharedFuture {
            inner: Some(Arc::new(SharedInner {
                state: AtomicUsize::new(1),
                output: UnsafeCell::new(Some(Ok(Arc::clone(&data)))),
            })),
        };
    let mut dyn_fut: Pin<Box<dyn Future<Output = Result<Arc<SharedBuildData>, Arc<String>>>>> =
        Box::pin(shared_arc_err);
    let polled = dyn_fut.as_mut().poll(&mut cx);
    assert_clean();
    match polled {
        Poll::Ready(Ok(val)) => {
            assert_eq!(val.rows.load(Ordering::Relaxed), 7);
            assert_clean();
        }
        _ => panic!("expected ready"),
    }
    assert_clean();

    let shared_drop_err: MockSharedFuture<Result<Arc<SharedBuildData>, DropErr>> =
        MockSharedFuture {
            inner: Some(Arc::new(SharedInner {
                state: AtomicUsize::new(1),
                output: UnsafeCell::new(Some(Ok(Arc::clone(&data)))),
            })),
        };
    let mut dyn_fut_drop: Pin<Box<dyn Future<Output = Result<Arc<SharedBuildData>, DropErr>>>> =
        Box::pin(shared_drop_err);
    let polled_drop = dyn_fut_drop.as_mut().poll(&mut cx);
    assert_clean();
    match polled_drop {
        Poll::Ready(Ok(val)) => {
            assert_eq!(val.rows.load(Ordering::Relaxed), 7);
            assert_clean();
        }
        Poll::Ready(Err(err)) => {
            let _ = std::hint::black_box(err);
            panic!("unexpected err");
        }
        Poll::Pending => panic!("expected ready"),
    }
    assert_clean();

    let atom = AtomicPtr::new(std::ptr::null_mut());
    let owned = shallow_clone_owned_atomic(&atom, std::ptr::null());
    assert_clean();
    let _ = std::hint::black_box((owned.ptr, owned.data.load(Ordering::Relaxed)));
    assert_clean();
}

fn third_party_guard_shapes() {
    let boxed: Box<[CachePadded<MyRwLock<Vec<u64>>>]> =
        vec![CachePadded(MyRwLock::new(vec![]))].into_boxed_slice();
    {
        let mut guard = box_shard_write(&boxed, 0);
        assert!(depth() > 0);
        guard.push(1);
        let transient = Arc::new(2_u64);
        drop(Arc::clone(&transient));
        assert!(depth() > 0);
        drop(transient);
        assert!(depth() > 0);
    }
    assert_clean();
    {
        let mut guard = box_shard_ref_mut(&boxed, 0);
        assert!(depth() > 0);
        guard.push(3);
        assert!(depth() > 0);
    }
    assert_clean();

    let arc: Arc<[MyRwLock<Vec<u64>>]> =
        Arc::from(vec![MyRwLock::new(vec![])].into_boxed_slice());
    {
        let mut guard = arc_shard_write(&arc, 0);
        assert!(depth() > 0);
        guard.push(4);
    }
    assert_clean();
    {
        let guard = arc_slice_guard_write(&arc, 0);
        assert!(depth() > 0);
        let _ = std::hint::black_box(&guard.shards);
        assert!(depth() > 0);
    }
    assert_clean();

    let vector = vec![MyRwLock::new(vec![])];
    {
        let mut guard = vec_shard_write(&vector, 0);
        assert!(depth() > 0);
        guard.push(5);
    }
    assert_clean();

    let slice_locks = [MyRwLock::new(6_u64)];
    {
        let mut guard = slice_shard_write(&slice_locks, 0);
        assert!(depth() > 0);
        *guard += 1;
    }
    assert_clean();

    let array = std::array::from_fn(|i| MyRwLock::new(i as u64));
    {
        let mut guard = array_shard_write(&array, 3);
        assert!(depth() > 0);
        *guard += 1;
    }
    assert_clean();

    let raw = MyRawMutex::new();
    let mut mapped_value = 7_u64;
    {
        let mut guard = mapped_guard(&raw, &mut mapped_value);
        assert!(depth() > 0);
        *guard += 1;
    }
    assert_clean();
    assert_eq!(mapped_value, 8);

    let arc_mutex = Arc::new(MyMutex::new(vec![8_u64]));
    {
        let mut guard = MyMutex::arc_guard(Arc::clone(&arc_mutex));
        assert!(depth() > 0);
        guard.push(9);
    }
    assert_clean();

    let spin = SpinMutex::new(vec![10_u64]);
    {
        let mut guard = spin.lock();
        assert!(depth() > 0);
        guard.push(11);
    }
    assert_clean();
}

fn inlined_mutex_growth_and_nesting() {
    let deque_lock = MyMutex::new(VecDeque::new());
    {
        let mut guard = deque_lock.lock();
        assert_eq!(guard.capacity(), 0);
        assert!(depth() > 0);
        for value in 0..64 {
            guard.push_back(value);
        }
        assert!(guard.capacity() >= 64);
        assert!(depth() > 0);
    }
    assert_clean();

    let vector_lock = MyMutex::new(Vec::new());
    {
        let mut guard = vector_lock.lock();
        assert_eq!(guard.capacity(), 0);
        assert!(depth() > 0);
        guard.push(2);
        assert!(guard.capacity() > 0);
        assert!(depth() > 0);
    }
    assert_clean();

    let outer = MyMutex::new(VecDeque::new());
    let inner = MyMutex::new(0_u64);
    {
        let mut g_outer = outer.lock();
        assert!(depth() > 0);
        {
            let g_inner = inner.lock();
            assert!(depth() > 0);
            drop(g_inner);
        }
        assert!(depth() > 0);
        g_outer.push_back(3);
        assert!(depth() > 0);
        drop(g_outer);
    }
    assert_clean();

    let spin = SpinMutex::new(Vec::new());
    {
        let mut guard = spin.lock();
        assert!(depth() > 0);
        guard.push(4);
        assert!(depth() > 0);
    }
    assert_clean();
}

fn early_returns_drop_guards() {
    fn return_while_locked(
        outer: &MyMutex<VecDeque<u64>>,
        inner: &MyMutex<u64>,
        return_outer: bool,
        return_inner: bool,
    ) -> bool {
        let mut g_outer = outer.lock();
        if return_outer {
            assert!(depth() > 0);
            return true;
        }
        {
            let g_inner = inner.lock();
            if return_inner {
                assert!(depth() > 0);
                return false;
            }
            drop(g_inner);
        }
        assert!(depth() > 0);
        g_outer.push_back(12);
        false
    }

    let outer = MyMutex::new(VecDeque::new());
    let inner = MyMutex::new(0);
    assert!(return_while_locked(&outer, &inner, true, false));
    assert_clean();
    assert!(!return_while_locked(&outer, &inner, false, true));
    assert_clean();
    assert!(!return_while_locked(&outer, &inner, false, false));
    assert_clean();
}

fn unwind_drops_nested_guards() {
    let outer = MyMutex::new(VecDeque::<u64>::new());
    let inner = MyMutex::new(0_u64);
    let result = panic::catch_unwind(AssertUnwindSafe(|| {
        let _g_outer = outer.lock();
        assert!(depth() > 0);
        let _g_inner = inner.lock();
        assert!(depth() > 0);
        panic!();
    }));
    assert!(result.is_err());
    assert_clean();
}

fn forgotten_guards_poison_and_manual_unlock() {
    let forgotten = MyMutex::new(());
    mem::forget(forgotten.lock());
    assert!(check_poll_boundary_depth().1);
    assert!(clear_poison());
    forgotten.unlock();
    assert_clean();

    let manually_dropped = MyMutex::new(());
    let guard = ManuallyDrop::new(manually_dropped.lock());
    assert!(check_poll_boundary_depth().1);
    assert!(clear_poison());
    manually_dropped.unlock();
    let _ = std::hint::black_box(guard);
    assert_clean();
}

fn standard_library_false_positives() {
    let shared = Arc::new(13_u64);
    arc_operations_stay_preemptible(&shared);
    assert_clean();

    let (_sender, receiver) = mpsc::channel::<u64>();
    assert_clean();
    drop(receiver);
    assert_clean();

    let metrics = DisjointMetrics {
        started: AtomicUsize::new(0),
        finished: AtomicUsize::new(0),
    };
    disjoint_fields_stay_preemptible(&metrics);
    assert_clean();
}

fn main() {
    third_party_guard_shapes();
    inlined_mutex_growth_and_nesting();
    early_returns_drop_guards();
    unwind_drops_nested_guards();
    forgotten_guards_poison_and_manual_unlock();
    standard_library_false_positives();
    poll_and_owned_atomic_false_positives();
}
