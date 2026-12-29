#![feature(preempt, preempt_uninstrumented, cell_leak, mapped_lock_guards)]

use std::any::Any;
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, VecDeque};
use std::future::Future;
use std::mem::{self, ManuallyDrop};
use std::ops::{Deref, DerefMut};
use std::pin::Pin;
use std::ptr;
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, LazyLock, Mutex, OnceLock, RwLock};
use std::sync::preempt::{check_poll_boundary_depth, clear_poison, depth, DeferGuard};
use std::task::{Context, Poll, RawWaker, RawWakerVTable, Waker};

const MODE: &str = match option_env!("MATRIX_MODE") { Some(value) => value, None => "hybrid" };

thread_local! {
    static TLS_CELL: Cell<u64> = const { Cell::new(11) };
    static TLS_REF: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) };
    static TLS_RC: Rc<u64> = Rc::new(17);
    static THREAD_SLOT: Cell<Option<CopyThreadSlot>> = const { Cell::new(None) };
}
static CALLBACK_DEPTH: AtomicUsize = AtomicUsize::new(0);
static mut RAW_COPY_SOURCE: u64 = 0x51;

#[derive(Clone, Copy)]
enum RawDiscriminant { First(u64), Second(u64) }
static mut RAW_DISCRIMINANT: RawDiscriminant = RawDiscriminant::Second(7);

#[derive(Clone, Copy)]
struct CopyThreadSlot { index: usize }

#[inline(never)]
fn current_slot() -> CopyThreadSlot {
    THREAD_SLOT.with(|cell| {
        if let Some(slot) = cell.get() {
            slot
        } else {
            let slot = CopyThreadSlot { index: 0 };
            cell.set(Some(slot));
            slot
        }
    })
}

fn deferred() -> bool { MODE != "off" }
fn expect_live() { if deferred() { assert!(depth() > 0, "expected active deferral"); } }
fn expect_clean() { assert_eq!(check_poll_boundary_depth(), (0, false)); }
fn expect_poison() { if deferred() { assert!(check_poll_boundary_depth().1, "expected poison"); } }

struct FakeThreadLocal<T> { slots: Vec<T> }
unsafe impl<T: Send> Sync for FakeThreadLocal<T> {}

#[inline(never)]
fn get_slot<T>(pool: &FakeThreadLocal<T>) -> &T {
    let slot = current_slot();
    &pool.slots[slot.index]
}

#[inline(always)]
fn get_slot_inline<T>(pool: &FakeThreadLocal<T>) -> &T {
    let slot = current_slot();
    &pool.slots[slot.index]
}

#[inline(never)]
fn pool_push(pool: &FakeThreadLocal<RefCell<Vec<u64>>>, value: u64, observed: &mut usize) {
    let mut borrow = get_slot(pool).borrow_mut();
    *observed = depth();
    borrow.push(value);
}

#[inline(never)]
fn pool_push_inline(pool: &FakeThreadLocal<RefCell<Vec<u64>>>, value: u64, observed: &mut usize) {
    let mut borrow = get_slot_inline(pool).borrow_mut();
    *observed = depth();
    borrow.push(value);
}

#[inline(never)]
fn cell_pool_touch(pool: &FakeThreadLocal<Cell<u64>>, observed: &mut usize) {
    let cell = get_slot(pool);
    *observed = depth();
    cell.set(cell.get() + 1);
}

#[inline(never)]
fn cell_pool_touch_inline(pool: &FakeThreadLocal<Cell<u64>>, observed: &mut usize) {
    let cell = get_slot_inline(pool);
    *observed = depth();
    cell.set(cell.get() + 1);
}

struct MyMutex<T> { locked: AtomicBool, value: std::cell::UnsafeCell<T> }
unsafe impl<T: Send> Sync for MyMutex<T> {}
impl<T> MyMutex<T> {
    fn new(value: T) -> Self { Self { locked: AtomicBool::new(false), value: std::cell::UnsafeCell::new(value) } }
    #[inline]
    fn lock(&self) -> MyMutexGuard<'_, T> {
        while self.locked.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed).is_err() { std::hint::spin_loop(); }
        MyMutexGuard { lock: self, _not_send: std::marker::PhantomData }
    }
}
struct MyMutexGuard<'a, T> { lock: &'a MyMutex<T>, _not_send: std::marker::PhantomData<*mut ()> }
impl<T> Deref for MyMutexGuard<'_, T> { type Target = T; fn deref(&self) -> &T { unsafe { &*self.lock.value.get() } } }
impl<T> DerefMut for MyMutexGuard<'_, T> { fn deref_mut(&mut self) -> &mut T { unsafe { &mut *self.lock.value.get() } } }
impl<T> Drop for MyMutexGuard<'_, T> { fn drop(&mut self) { self.lock.locked.store(false, Ordering::Release); } }

struct MyRwLock<T> { locked: AtomicBool, value: std::cell::UnsafeCell<T> }
unsafe impl<T: Send> Sync for MyRwLock<T> {}
impl<T> MyRwLock<T> {
    fn new(value: T) -> Self { Self { locked: AtomicBool::new(false), value: std::cell::UnsafeCell::new(value) } }
    #[inline]
    fn write(&self) -> MyRwGuard<'_, T> {
        while self.locked.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed).is_err() { std::hint::spin_loop(); }
        MyRwGuard { lock: self, _not_send: std::marker::PhantomData }
    }
}
struct MyRwGuard<'a, T> { lock: &'a MyRwLock<T>, _not_send: std::marker::PhantomData<*mut ()> }
impl<T> Deref for MyRwGuard<'_, T> { type Target = T; fn deref(&self) -> &T { unsafe { &*self.lock.value.get() } } }
impl<T> DerefMut for MyRwGuard<'_, T> { fn deref_mut(&mut self) -> &mut T { unsafe { &mut *self.lock.value.get() } } }
impl<T> Drop for MyRwGuard<'_, T> { fn drop(&mut self) { self.lock.locked.store(false, Ordering::Release); } }

struct GuardPair<'a> { guard: MyMutexGuard<'a, u64>, unrelated: u64 }
struct Inner { a: MyMutex<Vec<u64>>, b: MyMutex<u64> }
struct Outer { inner: Inner }
struct InternalLockDrop<'a> { lock: &'a MyMutex<u64> }
impl Drop for InternalLockDrop<'_> {
    fn drop(&mut self) { let guard = self.lock.lock(); expect_live(); drop(guard); expect_clean(); }
}

#[inline(never)]
fn guard_return(lock: &MyMutex<u64>) -> MyMutexGuard<'_, u64> { lock.lock() }
#[inline(never)]
fn recursive_guard(lock: &MyMutex<u64>, n: u8) -> Option<MyMutexGuard<'_, u64>> {
    if n == 0 { Some(lock.lock()) } else { recursive_guard(lock, n - 1) }
}
#[inline(never)]
fn recursive_even(lock: &MyMutex<u64>, n: u8) -> Option<MyMutexGuard<'_, u64>> {
    if n == 0 { Some(lock.lock()) } else { recursive_odd(lock, n - 1) }
}
#[inline(never)]
fn recursive_odd(lock: &MyMutex<u64>, n: u8) -> Option<MyMutexGuard<'_, u64>> {
    if n == 0 { Some(lock.lock()) } else { recursive_even(lock, n - 1) }
}
#[inline(never)]
fn scc6_0(lock: &MyMutex<u64>, n: u8) -> Option<MyMutexGuard<'_, u64>> { if n == 0 { Some(lock.lock()) } else { scc6_1(lock, n - 1) } }
#[inline(never)]
fn scc6_1(lock: &MyMutex<u64>, n: u8) -> Option<MyMutexGuard<'_, u64>> { if n == 0 { Some(lock.lock()) } else { scc6_2(lock, n - 1) } }
#[inline(never)]
fn scc6_2(lock: &MyMutex<u64>, n: u8) -> Option<MyMutexGuard<'_, u64>> { if n == 0 { Some(lock.lock()) } else { scc6_3(lock, n - 1) } }
#[inline(never)]
fn scc6_3(lock: &MyMutex<u64>, n: u8) -> Option<MyMutexGuard<'_, u64>> { if n == 0 { Some(lock.lock()) } else { scc6_4(lock, n - 1) } }
#[inline(never)]
fn scc6_4(lock: &MyMutex<u64>, n: u8) -> Option<MyMutexGuard<'_, u64>> { if n == 0 { Some(lock.lock()) } else { scc6_5(lock, n - 1) } }
#[inline(never)]
fn scc6_5(lock: &MyMutex<u64>, n: u8) -> Option<MyMutexGuard<'_, u64>> { if n == 0 { Some(lock.lock()) } else { scc6_0(lock, n - 1) } }

#[inline(never)]
fn scc8_0(lock: &MyMutex<u64>, n: u8) -> MyMutexGuard<'_, u64> { scc8_1(lock, n) }
#[inline(never)]
fn scc8_1(lock: &MyMutex<u64>, n: u8) -> MyMutexGuard<'_, u64> { scc8_2(lock, n) }
#[inline(never)]
fn scc8_2(lock: &MyMutex<u64>, n: u8) -> MyMutexGuard<'_, u64> { scc8_3(lock, n) }
#[inline(never)]
fn scc8_3(lock: &MyMutex<u64>, n: u8) -> MyMutexGuard<'_, u64> { scc8_4(lock, n) }
#[inline(never)]
fn scc8_4(lock: &MyMutex<u64>, n: u8) -> MyMutexGuard<'_, u64> { scc8_5(lock, n) }
#[inline(never)]
fn scc8_5(lock: &MyMutex<u64>, n: u8) -> MyMutexGuard<'_, u64> { scc8_6(lock, n) }
#[inline(never)]
fn scc8_6(lock: &MyMutex<u64>, n: u8) -> MyMutexGuard<'_, u64> { scc8_7(lock, n) }
#[inline(never)]
fn scc8_7(lock: &MyMutex<u64>, n: u8) -> MyMutexGuard<'_, u64> {
    if n == 0 { lock.lock() } else { scc8_0(lock, n - 1) }
}

struct HoldingFuture<'a> {
    lock: &'a MyMutex<u64>,
    guard: Option<MyMutexGuard<'a, u64>>,
    step: u8,
}
impl Future for HoldingFuture<'_> {
    type Output = u64;
    fn poll(mut self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Self::Output> {
        let this = self.as_mut().get_mut();
        if this.step == 0 {
            this.guard = Some(this.lock.lock());
            this.step = 1;
            Poll::Pending
        } else {
            this.guard = None;
            Poll::Ready(77)
        }
    }
}

unsafe fn noop_waker_clone(_: *const ()) -> RawWaker {
    RawWaker::new(ptr::null(), &NOOP_WAKER_VTABLE)
}
unsafe fn noop_waker_wake(_: *const ()) {}
static NOOP_WAKER_VTABLE: RawWakerVTable = RawWakerVTable::new(
    noop_waker_clone, noop_waker_wake, noop_waker_wake, noop_waker_wake,
);
fn noop_waker() -> Waker {
    unsafe { Waker::from_raw(RawWaker::new(ptr::null(), &NOOP_WAKER_VTABLE)) }
}
fn clear_poison_if_set() {
    if check_poll_boundary_depth().1 { let _ = clear_poison(); }
}
#[inline]
fn inline_acquire(lock: &MyMutex<Vec<u64>>) -> MyMutexGuard<'_, Vec<u64>> { lock.lock() }

fn m1_tls_aliasing() {
    let escaped = TLS_CELL.with(|cell| cell as *const Cell<u64>);
    expect_live();
    unsafe { assert_eq!((*escaped).get(), 11); }
    drop(escaped);
    expect_clean();
    let optional = TLS_CELL.with(|cell| Some(cell as *const Cell<u64>));
    expect_live();
    std::hint::black_box(optional);
    drop(optional);
    expect_clean();
    struct Holder(*const Cell<u64>);
    let holder = TLS_CELL.with(|cell| Holder(cell as *const Cell<u64>));
    expect_live();
    std::hint::black_box(holder.0);
    drop(holder);
    expect_clean();
    let mut out = ptr::null();
    TLS_CELL.with(|cell| out = cell as *const Cell<u64>);
    expect_live();
    std::hint::black_box(out);
    out = ptr::null();
    std::hint::black_box(out);
    expect_clean();
    let mut left = ptr::null();
    let mut right = ptr::null();
    let selected = if std::hint::black_box(true) { &mut left } else { &mut right };
    TLS_CELL.with(|cell| *selected = cell as *const Cell<u64>);
    expect_live();
    std::hint::black_box((left, right));
    left = ptr::null(); right = ptr::null();
    std::hint::black_box((left, right));
    expect_clean();
    let closure = TLS_CELL.with(|cell| { let raw = cell as *const Cell<u64>; move || unsafe { (*raw).get() } });
    expect_live();
    assert_eq!(closure(), 11);
    drop(closure);
    expect_clean();
    TLS_REF.with(|cell| { expect_live(); let borrow = cell.borrow(); assert!(borrow.is_empty()); drop(borrow); });
    expect_clean();
    let cloned = TLS_RC.with(Rc::clone);
    expect_live(); assert_eq!(*cloned, 17); drop(cloned); expect_clean();
    TLS_RC.with(|value| { expect_live(); let cloned = Rc::clone(value); assert_eq!(*cloned, 17); drop(cloned); });
    expect_clean();
}

fn m2_tls_indexed_pool_baseline() {
    let refs = FakeThreadLocal { slots: vec![RefCell::new(Vec::new())] };
    let mut seen = 0;
    pool_push(&refs, 3, &mut seen);
    assert_eq!(seen > 0, deferred());
    expect_clean();
    pool_push_inline(&refs, 5, &mut seen);
    assert_eq!(seen > 0, deferred());
    expect_clean();
    let cells = FakeThreadLocal { slots: vec![Cell::new(7)] };
    cell_pool_touch(&cells, &mut seen);
    assert_eq!(seen > 0, deferred());
    expect_clean();
    let plain = TLS_CELL.with(Cell::get);
    assert_eq!(plain, 11);
    assert_eq!(depth(), 0);
}

fn m2_inlined_tls_indexed_cell_pool() {
    let cells = FakeThreadLocal { slots: vec![Cell::new(7)] };
    let mut seen = 0;
    cell_pool_touch_inline(&cells, &mut seen);
    assert_eq!(seen > 0, deferred());
    expect_clean();
}

fn m2_task_private_refcell_borrow() {
    let local = RefCell::new(vec![1_u64]);
    let borrowed = local.borrow();
    assert_eq!(depth(), 0);
    assert!(!check_poll_boundary_depth().1);
    drop(borrowed);
    expect_clean();
}
fn m2_task_private_refcell_borrow_mut() {
    let local = RefCell::new(vec![1_u64]);
    let mut borrowed = local.borrow_mut();
    assert_eq!(depth(), 0);
    borrowed.push(2);
    drop(borrowed);
    expect_clean();
}
fn m2_task_private_map_split() {
    let local = RefCell::new((1_u64, 2_u64));
    let guard = local.borrow();
    let (a, b) = std::cell::Ref::map_split(guard, |pair| (&pair.0, &pair.1));
    assert_eq!(depth(), 0);
    assert_eq!((*a, *b), (1, 2));
    drop((a, b));
    expect_clean();
}
fn m2_task_private_ref_leak() {
    let local = RefCell::new(9_u64);
    let guard = local.borrow();
    let leaked = std::cell::Ref::leak(guard);
    assert_eq!(depth(), 0);
    assert!(!check_poll_boundary_depth().1);
    assert_eq!(*leaked, 9);
}

fn m3_stack_slice_raw_loop() {
    let data = [2_u64, 3, 5, 7];
    let raw = data.as_ptr();
    let mut sum = 0;
    for i in 0..data.len() { unsafe { sum += *raw.add(i); } }
    assert_eq!(sum, 17);
    assert_eq!(depth(), 0);
}
fn m3_null_sentinel() {
    let sentinel = 4096usize as *const u64;
    assert!(!sentinel.is_null());
    std::hint::black_box(sentinel);
    assert_eq!(depth(), 0);
}
fn m3_unknown_raw_deref_defers() {
    let local = 99_u64;
    let addr = std::hint::black_box(&local as *const u64 as usize);
    let ptr = addr as *const u64;
    let mut observed = 0;
    #[inline(never)]
    unsafe fn read_unknown(p: *const u64, seen: &mut usize) -> u64 {
        let v = unsafe { *p };
        *seen = depth();
        v
    }
    let val = unsafe { read_unknown(ptr, &mut observed) };
    assert_eq!(val, 99);
    assert_eq!(observed > 0, deferred());
    expect_clean();
}
fn m3_static_mut_and_owned_send() {
    static mut VALUE: u64 = 4;
    unsafe { let value = ptr::addr_of_mut!(VALUE); let old = *value; *value = old.wrapping_add(1); assert_eq!(*value, 5); }
    let owned = vec![1_u64, 2, 3];
    let moved = std::thread::spawn(move || owned.into_iter().sum::<u64>()).join().unwrap();
    assert_eq!(moved, 6);
    expect_clean();
}
fn m3_evil_send_tls_pointer() {
    struct EvilSendPtr(*mut u64);
    unsafe impl Send for EvilSendPtr {}
    let evil = TLS_CELL.with(|cell| EvilSendPtr(cell.as_ptr()));
    expect_live();
    std::hint::black_box(evil.0);
    drop(evil);
    expect_clean();
}

fn s1_std_mutex_rwlock() {
    let mutex = Mutex::new(3_u64);
    let mut guard = mutex.lock().unwrap(); expect_live(); *guard += 1; drop(guard); expect_clean();
    let rw = RwLock::new(5_u64);
    let read = rw.read().unwrap(); expect_live(); assert_eq!(*read, 5); drop(read); expect_clean();
    let mut write = rw.write().unwrap(); expect_live(); *write += 1; drop(write); expect_clean();
}
fn s1_custom_direct_option_result_struct_tuple() {
    let lock = MyMutex::new(7_u64);
    let direct = guard_return(&lock); expect_live(); drop(direct); expect_clean();
    let before = depth(); let option = Some(lock.lock()); let during = depth();
    assert_eq!(before, 0); assert_eq!(during > 0, deferred()); drop(option); expect_clean();
    let result: Result<MyMutexGuard<'_, u64>, ()> = Ok(lock.lock()); expect_live(); drop(result); expect_clean();
    let pair = GuardPair { guard: lock.lock(), unrelated: 13 };
    expect_live(); assert_eq!(pair.unrelated, 13);
    let GuardPair { guard, unrelated } = pair;
    assert_eq!(unrelated, 13); drop(guard); expect_clean();
    let tuple = (lock.lock(), 19_u64); expect_live(); assert_eq!(tuple.1, 19); drop(tuple); expect_clean();
}
fn s1_option_none_and_partial_drop() {
    let lock = MyMutex::new(1_u64);
    let mut slot: Option<MyMutexGuard<'_, u64>> = None;
    assert_eq!(depth(), 0);
    assert!(slot.is_none()); expect_clean();
    slot = Some(lock.lock()); expect_live();
    slot = None; assert!(slot.is_none()); assert_eq!(depth(), 0); expect_clean();
    let pair = (lock.lock(), 23_u64); expect_live();
    let value = pair.1; assert_eq!(value, 23); drop(pair.0); expect_clean();
}
fn s1_collections_and_outparams() {
    let boxed = vec![MyRwLock::new(1_u64), MyRwLock::new(2)].into_boxed_slice();
    let guard = boxed[0].write(); expect_live(); drop(guard); expect_clean();
    let mut map = HashMap::new(); map.insert(4_u64, MyRwLock::new(8_u64));
    let guard = map.get(&4).unwrap().write(); expect_live(); drop(guard); expect_clean();
    let lock = MyMutex::new(9_u64);
    let mut out: Option<MyMutexGuard<'_, u64>> = None;
    fn fill<'a>(lock: &'a MyMutex<u64>, out: &mut Option<MyMutexGuard<'a, u64>>) { *out = Some(lock.lock()); }
    fill(&lock, &mut out); expect_live(); out = None; expect_clean();
    let mut a = None; let mut b = None;
    let selected = if std::hint::black_box(true) { &mut a } else { &mut b };
    *selected = Some(lock.lock()); expect_live(); a = None; b = None; expect_clean();
}
fn s1_closure_inline_nested_scc() {
    let lock = MyMutex::new(vec![1_u64]);
    let closure = || lock.lock(); let guard = closure(); expect_live(); drop(guard); expect_clean();
    let mut guard = inline_acquire(&lock); expect_live(); guard.push(2); drop(guard); expect_clean();
    let outer = Outer { inner: Inner { a: MyMutex::new(Vec::new()), b: MyMutex::new(3) } };
    let mut a = outer.inner.a.lock(); let b = outer.inner.b.lock(); expect_live(); drop(b);
    a.push(5); expect_live(); drop(a); expect_clean();
    let recursive = recursive_guard(&outer.inner.b, 3); expect_live(); drop(recursive); expect_clean();
    let mutual = recursive_even(&outer.inner.b, 4); expect_live(); drop(mutual); expect_clean();
}
fn s2_custom_rwlock_shapes() {
    let lock = MyRwLock::new(vec![2_u64]);
    let mut guard = lock.write(); expect_live(); guard.push(3); drop(guard); expect_clean();
    let pair = (lock.write(), 29_u64); expect_live(); assert_eq!(pair.1, 29); drop(pair.0); expect_clean();
}
fn s3_thread_id_critical_section() {
    #[inline(never)]
    fn run_thread_id_branch() {
        let id = std::thread::current().id();
        std::hint::black_box(&id);
        expect_live();
        if id == std::thread::current().id() {
            expect_live();
        }
    }
    run_thread_id_branch();
    expect_clean();
}
fn s4_refcounts_and_internal_drop() {
    let arc = Arc::new(31_u64); let cloned = Arc::clone(&arc); assert_eq!(Arc::strong_count(&arc), 2); assert_eq!(depth(), 0); drop(cloned); assert_eq!(depth(), 0); expect_clean();
    let lock = MyMutex::new(1_u64); let resource = InternalLockDrop { lock: &lock };
    assert_eq!(depth(), 0); drop(resource); expect_clean();
}

struct DepthDrop;
impl Drop for DepthDrop { fn drop(&mut self) { if deferred() { assert!(depth() >= 1); } } }
fn c1_early_return_and_unwind() {
    fn early(lock: &MyMutex<u64>, leave: bool) { let guard = lock.lock(); if leave { drop(guard); return; } drop(guard); }
    let lock = MyMutex::new(1_u64); early(&lock, true); expect_clean();
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let _guard = lock.lock(); let _drop = DepthDrop; expect_live(); panic!("matrix unwind"); }));
    assert!(result.is_err()); expect_clean();
}
fn c1_forget_guard_and_tls_pointer_poison() {
    let lock = MyMutex::new(1_u64); mem::forget(lock.lock());
    if deferred() { expect_poison(); }
}
fn c1_forget_tls_pointer_poison() {
    let ptr = TLS_CELL.with(|cell| cell.as_ptr());
    std::hint::black_box(ptr);
    mem::forget(ptr);
    if deferred() { expect_poison(); }
}
fn c1_tls_pointer_addr_poison() {
    let ptr = TLS_CELL.with(|cell| cell.as_ptr());
    let _ = std::hint::black_box(ptr.addr());
    if deferred() { expect_poison(); }
}
fn c1_manuallydrop_guard_and_addr_poison() {
    let lock = MyMutex::new(1_u64); let _guard = ManuallyDrop::new(lock.lock());
    if deferred() { expect_poison(); }
    let ptr = TLS_CELL.with(|cell| cell.as_ptr());
    let _ = std::hint::black_box(ptr.addr());
    if deferred() { expect_poison(); }
}
fn c1_cold_poison_hot_paths_orthogonal() {
    #[inline(never)] fn cold(poison: bool) { if poison { mem::forget(DeferGuard::new()); } }
    #[inline(never)] fn cold_guard(lock: &MyMutex<u64>, poison: bool) -> MyMutexGuard<'_, u64> { cold(poison); lock.lock() }
    #[inline(never)] fn cold_out(slot: &mut *mut u64, poison: bool) { cold(poison); TLS_CELL.with(|cell| *slot = cell.as_ptr()); }
    cold(false); assert_eq!(depth(), 0); assert!(!check_poll_boundary_depth().1);
    let lock = MyMutex::new(3_u64); let guard = cold_guard(&lock, false); expect_live(); assert!(!check_poll_boundary_depth().1); drop(guard);
    let mut out = ptr::null_mut(); cold_out(&mut out, false); expect_live(); assert!(!check_poll_boundary_depth().1);
    std::hint::black_box(out);
    out = ptr::null_mut(); std::hint::black_box(out); expect_clean();
    cold(true); if deferred() { expect_poison(); }
}

trait Dispatch { fn value(&self) -> u64; fn stash(&self, out: &mut *const Cell<u64>); }
struct PlainDispatch;
impl Dispatch for PlainDispatch {
    fn value(&self) -> u64 { 41 }
    fn stash(&self, out: &mut *const Cell<u64>) { TLS_CELL.with(|cell| *out = cell as *const Cell<u64>); }
}
#[inline(never)] fn dyn_call(value: &dyn Dispatch) -> u64 { value.value() }
#[inline(never)] fn dyn_stash(value: &dyn Dispatch, out: &mut *const Cell<u64>) { value.stash(out); }
fn plain_fn() -> u64 { 43 }
fn c2_dyn_and_function_pointer() {
    let value = PlainDispatch; assert_eq!(dyn_call(&value), 41); assert_eq!(depth(), 0); expect_clean();
    let call: fn() -> u64 = plain_fn; assert_eq!(call(), 43); assert_eq!(depth(), 0); expect_clean();
    let mut out = ptr::null(); dyn_stash(&value, &mut out); expect_poison();
    if deferred() { assert!(clear_poison()); } else { let _ = clear_poison(); }
    out = ptr::null(); let _ = out;
    #[inline(never)]
    fn cold_poison(cold: bool) -> (usize, bool) {
        if cold { mem::forget(DeferGuard::new()); }
        check_poll_boundary_depth()
    }
    let indirect: fn(bool) -> (usize, bool) = cold_poison;
    assert_eq!(indirect(false), (0, false));
    assert_eq!(indirect(true).1, deferred());
}
fn c2_return_and_args_obligations() {
    let std_lock = Mutex::new(1_u64);
    #[inline(never)] fn std_guard_return(lock: &Mutex<u64>) -> std::sync::MutexGuard<'_, u64> { lock.lock().unwrap() }
    let std_call: fn(&Mutex<u64>) -> std::sync::MutexGuard<'_, u64> = std_guard_return;
    let std_guard = std_call(&std_lock); expect_live(); assert!(!check_poll_boundary_depth().1); drop(std_guard); expect_clean();
    let lock = MyMutex::new(1_u64); let call: fn(&MyMutex<u64>) -> MyMutexGuard<'_, u64> = guard_return;
    let guard = call(&lock);
    if deferred() { assert!(depth() > 0 || check_poll_boundary_depth().1); }
    drop(guard);
    if deferred() { assert!(clear_poison()); }
    expect_clean();
    let mut out = ptr::null(); TLS_CELL.with(|cell| out = cell as *const Cell<u64>); expect_live();
    std::hint::black_box(out);
    out = ptr::null(); std::hint::black_box(out); expect_clean();
}
#[preempt_uninstrumented(trampoline)]
#[inline(never)]
fn run_trampoline<R>(f: impl FnOnce() -> R) -> R { f() }
fn c3_trampoline_propagation() {
    let lock = MyMutex::new(1_u64);
    let guard = run_trampoline(|| lock.lock());
    expect_live(); drop(guard); expect_clean();
    let mut out = ptr::null();
    run_trampoline(|| { out = TLS_CELL.with(|cell| cell as *const Cell<u64>); });
    expect_live(); std::hint::black_box(out); out = ptr::null(); std::hint::black_box(out); expect_clean();
    run_trampoline(|| { mem::forget(DeferGuard::new()); });
    if deferred() { expect_poison(); }
}
#[inline(never)]
extern "C" fn ffi_requires_caller_deferral_target(callback: extern "C" fn()) { callback(); }
extern "C" fn ffi_noop() { CALLBACK_DEPTH.store(depth(), Ordering::Relaxed); }
#[unsafe(no_mangle)]
extern "C" fn matrix_ffi_requires_caller_deferral(callback: extern "C" fn()) { ffi_requires_caller_deferral_target(callback); }
#[repr(C)] struct CallbackBox { cb: fn() }
#[allow(improper_ctypes_definitions)]
#[unsafe(no_mangle)]
extern "C" fn matrix_ffi_return_callback_box() -> CallbackBox { CallbackBox { cb: ffi_callback_target } }
fn ffi_callback_target() { CALLBACK_DEPTH.store(depth(), Ordering::Relaxed); }
#[allow(improper_ctypes)]
unsafe extern "C" {
    #[link_name = "matrix_ffi_requires_caller_deferral"]
    fn ffi_requires_caller_deferral(callback: extern "C" fn());
    #[link_name = "matrix_ffi_return_callback_box"]
    fn ffi_return_callback_box() -> CallbackBox;
}
fn c4_ffi_callback_deferral() {
    CALLBACK_DEPTH.store(0, Ordering::Relaxed);
    unsafe { ffi_requires_caller_deferral(ffi_noop); }
    assert_eq!(CALLBACK_DEPTH.load(Ordering::Relaxed) > 0, deferred()); expect_clean();
    CALLBACK_DEPTH.store(0, Ordering::Relaxed);
    let callback = unsafe { ffi_return_callback_box() };
    (callback.cb)(); assert_eq!(CALLBACK_DEPTH.load(Ordering::Relaxed) > 0, deferred()); expect_clean();
}

fn c5_copy_nonoverlapping_tls_and_private() {
    let left = [3_u64, 5, 8];
    let mut right = [0_u64; 3];
    unsafe { ptr::copy_nonoverlapping(left.as_ptr(), right.as_mut_ptr(), left.len()); }
    assert_eq!(right, left);
    assert_eq!(depth(), 0);

    let mut source = TLS_CELL.with(|cell| cell as *const Cell<u64>);
    let mut dst = ptr::null();
    unsafe { ptr::copy_nonoverlapping(&source, &mut dst, 1); }
    source = ptr::null();
    std::hint::black_box(source);
    expect_live();
    std::hint::black_box(dst);
    dst = ptr::null();
    std::hint::black_box(dst);
    expect_clean();

    let source = ptr::addr_of!(RAW_COPY_SOURCE);
    let mut copied = 0_u64;
    unsafe { ptr::copy_nonoverlapping(source, &mut copied, 1); }
    std::hint::black_box(copied);
    assert_eq!(copied, 0x51);
    expect_clean();
}

#[inline(never)]
fn read_raw_discriminant(source: *const RawDiscriminant) -> usize {
    let value = unsafe { mem::discriminant(&*source) };
    let observed = depth();
    std::hint::black_box(value);
    observed
}
fn c5_raw_discriminant_assert_and_box_guard() {
    let source = ptr::addr_of!(RAW_DISCRIMINANT);
    let observed = read_raw_discriminant(source);
    let state = check_poll_boundary_depth();
    assert!(observed > 0 || state == (0, false));
    expect_clean();

    let result = std::panic::catch_unwind(|| {
        let _drop = DepthDrop;
        let slice = [4_u64, 6];
        std::hint::black_box(slice[std::hint::black_box(99)]);
    });
    assert!(result.is_err());
    expect_clean();

    let lock = MyMutex::new(13_u64);
    let boxed = Box::new(lock.lock());
    expect_live();
    drop(boxed);
    expect_clean();
}

fn c6_mutual_scc_six_node_guard() {
    let lock = MyMutex::new(23_u64);
    let guard = scc6_0(&lock, 5).expect("six-node SCC returned no guard");
    expect_live();
    drop(guard);
    expect_clean();
}

fn c6_nonconverged_scc_eight_node_fail_closed() {
    let lock = MyMutex::new(29_u64);
    let guard = scc8_0(&lock, 0);
    if deferred() { assert!(depth() > 0 || check_poll_boundary_depth().1); }
    drop(guard);
    clear_poison_if_set();
    expect_clean();
}

fn r4_defer_state_pending_and_nested_balance() {
    use std::sync::preempt::{clear_pending, is_pending, mark_pending};

    clear_pending();
    let outer = DeferGuard::new();
    let inner = DeferGuard::new();
    assert!(depth() >= 1);
    mark_pending();
    assert!(is_pending());
    clear_pending();
    assert!(!is_pending());
    drop(inner);
    assert!(depth() >= 1);
    drop(outer);
    clear_pending();
    assert_eq!(depth(), 0);
    assert!(!is_pending());
    expect_clean();
}

#[inline(never)]
fn safe_function_that_unwinds() {
    let _drop = DepthDrop;
    panic!("matrix safe-function unwind");
}
fn r5_mixed_safe_deferred_unwind_and_memcpy() {
    let source = [2_u64, 3, 5, 7];
    let mut destination = [0_u64; 4];
    for _ in 0..4 {
        destination.copy_from_slice(&source);
        assert_eq!(depth(), 0);
    }
    assert_eq!(destination, source);
    expect_clean();

    let lock = MyMutex::new(31_u64);
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _guard = lock.lock();
        safe_function_that_unwinds();
    }));
    assert!(result.is_err());
    expect_clean();
}

fn poll_dyn(future: Pin<&mut dyn Future<Output = u64>>, cx: &mut Context<'_>) -> Poll<u64> {
    future.poll(cx)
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

struct TrampolineTlsHandle(*const Cell<u64>);

struct ReturnTlsFuture;
impl Future for ReturnTlsFuture {
    type Output = TrampolineTlsHandle;

    #[inline(never)]
    fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<TrampolineTlsHandle> {
        Poll::Ready(TrampolineTlsHandle(TLS_CELL.with(|cell| cell as *const Cell<u64>)))
    }
}

fn r6_trampoline_poll_future_obligations() {
    let waker = noop_waker();
    let mut cx = Context::from_waker(&waker);

    let lock = MyMutex::new(43_u64);
    let mut fut = HoldingFuture { lock: &lock, guard: None, step: 0 };
    assert!(matches!(poll_future_trampoline(Pin::new(&mut fut), &mut cx), Poll::Pending));
    if deferred() { assert!(depth() > 0 || check_poll_boundary_depth().1); }
    assert!(matches!(poll_future_trampoline(Pin::new(&mut fut), &mut cx), Poll::Ready(77)));
    drop(fut);
    clear_poison_if_set();
    expect_clean();

    let mut tls_fut = ReturnTlsFuture;
    let out = poll_future_trampoline(Pin::new(&mut tls_fut), &mut cx);
    expect_live();
    let Poll::Ready(handle) = out else { unreachable!() };
    let _ = std::hint::black_box(handle.0);
    drop(handle);
    expect_clean();
}

struct MatrixScopedExit<S, E: FnOnce(S)> {
    state: Option<(S, E)>,
}

impl<S, E: FnOnce(S)> MatrixScopedExit<S, E> {
    #[inline(never)]
    fn finish(&mut self) {
        if let Some((state, exit)) = self.state.take() {
            exit(state);
        }
    }
}

impl<S, E: FnOnce(S)> Drop for MatrixScopedExit<S, E> {
    fn drop(&mut self) {
        self.finish();
    }
}

#[inline(never)]
fn invoke_scoped_preemptible<R>(f: impl FnOnce() -> R) -> R {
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
    let mut guard = MatrixScopedExit { state: Some((state, exit)) };
    let output = invoke_scoped_preemptible(f);
    guard.finish();
    output
}

fn l1_trampoline_run_scoped_return_flow() {
    let result = run_scoped_trampoline(
        || TLS_CELL.with(|cell| cell as *const Cell<u64>),
        |prev| { let _ = std::hint::black_box(prev); },
        || 55_u64,
    );
    assert_eq!(depth(), 0);
    assert_eq!(std::hint::black_box(result), 55);
    expect_clean();

    let mut leaked: *const Cell<u64> = ptr::null();
    let _ = run_scoped_trampoline(
        || {
            leaked = TLS_CELL.with(|cell| cell as *const Cell<u64>);
            0_u64
        },
        |_| {},
        || 1_u64,
    );
    expect_live();
    let _ = std::hint::black_box(leaked);
    leaked = ptr::null();
    let _ = std::hint::black_box(leaked);
    expect_clean();
}
fn r6_cross_poll_future_holding_guard() {
    let waker = noop_waker();
    let mut cx = Context::from_waker(&waker);

    let direct_lock = MyMutex::new(37_u64);
    let mut direct = HoldingFuture { lock: &direct_lock, guard: None, step: 0 };
    assert!(matches!(Pin::new(&mut direct).poll(&mut cx), Poll::Pending));
    if deferred() { assert!(depth() > 0 || check_poll_boundary_depth().1); }
    assert!(matches!(Pin::new(&mut direct).poll(&mut cx), Poll::Ready(77)));
    drop(direct);
    clear_poison_if_set();
    expect_clean();

    let dyn_lock = MyMutex::new(41_u64);
    {
        let mut erased_future = HoldingFuture { lock: &dyn_lock, guard: None, step: 0 };
        let mut erased_pin = Pin::new(&mut erased_future);
        assert!(matches!(poll_dyn(erased_pin.as_mut(), &mut cx), Poll::Pending));
        if deferred() { assert!(depth() > 0 || check_poll_boundary_depth().1); }
        assert!(matches!(poll_dyn(erased_pin.as_mut(), &mut cx), Poll::Ready(77)));
    }
    clear_poison_if_set();
    expect_clean();
}

type Case = (&'static str, &'static str, &'static str, &'static str, fn());
const CASES: &[Case] = &[
    ("baseline", "Phase-A", "INV-M1", "tls-alias-and-escape-shapes", m1_tls_aliasing),
    ("baseline", "Phase-A", "INV-M2", "tls-indexed-pools-and-plain-localkey", m2_tls_indexed_pool_baseline),
    ("target", "Phase-C", "INV-M2", "task-private-refcell-borrow", m2_task_private_refcell_borrow),
    ("target", "Phase-C", "INV-M2", "task-private-refcell-borrow-mut", m2_task_private_refcell_borrow_mut),
    ("target", "Phase-C", "INV-M2", "task-private-ref-map-split", m2_task_private_map_split),
    ("target", "Phase-C", "INV-M2", "task-private-ref-leak", m2_task_private_ref_leak),
    ("target", "Phase-C", "INV-M2", "inlined-tls-indexed-cell-pool", m2_inlined_tls_indexed_cell_pool),
    ("baseline", "Phase-A", "INV-M3", "stack-slice-raw-compute", m3_stack_slice_raw_loop),
    ("baseline", "Phase-A", "INV-M3", "null-page-sentinel", m3_null_sentinel),
    ("baseline", "Phase-A", "INV-M3", "arbitrary-int-pointer-deref-defers", m3_unknown_raw_deref_defers),
    ("baseline", "Phase-A", "INV-M3", "static-mut-and-owned-send", m3_static_mut_and_owned_send),
    ("baseline", "Phase-A", "INV-M3", "tls-evil-send-pointer", m3_evil_send_tls_pointer),
    ("baseline", "Phase-A", "INV-S1", "std-mutex-and-rwlock", s1_std_mutex_rwlock),
    ("baseline", "Phase-A", "INV-S1", "custom-lock-return-container-shapes", s1_custom_direct_option_result_struct_tuple),
    ("baseline", "Phase-A", "INV-S1", "option-none-and-partial-drop", s1_option_none_and_partial_drop),
    ("baseline", "Phase-A", "INV-S2", "boxed-locks-map-and-outparams", s1_collections_and_outparams),
    ("baseline", "Phase-A", "INV-S2", "closure-inline-nested-and-recursive", s1_closure_inline_nested_scc),
    ("baseline", "Phase-A", "INV-S2", "custom-rwlock-shapes", s2_custom_rwlock_shapes),
    ("baseline", "Phase-A", "INV-S3", "threadid-critical-section", s3_thread_id_critical_section),
    ("baseline", "Phase-A", "INV-S4", "arc-refcounts-and-internal-lock-drop", s4_refcounts_and_internal_drop),
    ("baseline", "Phase-A", "INV-C1", "early-return-and-unwind-cleanup", c1_early_return_and_unwind),
    ("baseline", "Phase-A", "INV-C1", "forgotten-guard-poison", c1_forget_guard_and_tls_pointer_poison),
    ("baseline", "Phase-A", "INV-C1", "forgotten-tls-pointer-poison", c1_forget_tls_pointer_poison),
    ("baseline", "Phase-A", "INV-C1", "manuallydrop-and-address-poison", c1_manuallydrop_guard_and_addr_poison),
    ("baseline", "Phase-A", "INV-C1", "tls-pointer-address-poison", c1_tls_pointer_addr_poison),
    ("baseline", "Phase-A", "INV-C2", "cold-poison-hot-lock-and-tls", c1_cold_poison_hot_paths_orthogonal),
    ("baseline", "Phase-A", "INV-C3", "dyn-vtable-and-fn-pointer", c2_dyn_and_function_pointer),
    ("baseline", "Phase-A", "INV-C3", "indirect-return-and-args-obligations", c2_return_and_args_obligations),
    ("baseline", "Phase-A", "INV-C4", "trampoline-return-args-poison", c3_trampoline_propagation),
    ("baseline", "Phase-A", "INV-C4", "ffi-and-callbackbox-deferral", c4_ffi_callback_deferral),
    ("target", "Phase-B", "INV-C5", "copy-nonoverlapping-tls-and-private", c5_copy_nonoverlapping_tls_and_private),
    ("baseline", "Phase-A", "INV-C5", "raw-discriminant-assert-and-box-guard", c5_raw_discriminant_assert_and_box_guard),
    ("baseline", "Phase-A", "INV-C6", "mutual-scc-6node-guard", c6_mutual_scc_six_node_guard),
    ("target", "Phase-B", "INV-C6", "nonconverged-scc-8node-fail-closed", c6_nonconverged_scc_eight_node_fail_closed),
    ("baseline", "Phase-A", "INV-R4", "defer-state-pending-and-nested-balance", r4_defer_state_pending_and_nested_balance),
    ("baseline", "Phase-A", "INV-R5", "mixed-safe-deferred-unwind-and-memcpy", r5_mixed_safe_deferred_unwind_and_memcpy),
    ("target", "Phase-B", "INV-R6", "cross-poll-future-holding-guard", r6_cross_poll_future_holding_guard),
    ("baseline", "Phase-B", "INV-R6", "trampoline-poll-future-obligations", r6_trampoline_poll_future_obligations),
    ("baseline", "Phase-C", "INV-L1", "trampoline-run-scoped-return-flow", l1_trampoline_run_scoped_return_flow),
    ("baseline", "Phase-C", "INV-L1", "channel-drop-handle-loop-preemptible", l1_channel_drop_handle_loop_stays_preemptible),
    ("baseline", "Phase-C", "INV-L1", "async-coroutine-mpsc-loop-preemptible", l1_async_coroutine_mpsc_loop_stays_preemptible),
    ("target", "Phase-B", "INV-S2", "projected-mut-outparam-guard-and-tls", s2_projected_mut_outparam_guard_and_tls),
    ("target", "Phase-B", "INV-M1", "compound-const-static-mut-and-fnptr", m1_compound_const_static_mut_and_fnptr),
    ("target", "Phase-B", "INV-C3", "shim-kind-dyn-closure-coroutine-clone-fnptr", c3_shim_kind_dyn_closure_coroutine_clone_fnptr),
    ("target", "Phase-B", "INV-C3", "async-closure-coroutine-upvar-and-vtable", c3_async_closure_coroutine_upvar_and_vtable),
    ("target", "Phase-B", "INV-C1", "catch-unwind-inside-deferred-region", c1_catch_unwind_inside_deferred_region),
    ("target", "Phase-C", "INV-L1", "oncelock-lazylock-loop-preemptible", l1_oncelock_lazylock_loop_preemptible),
    ("target", "Phase-C", "INV-L1", "pure-mutual-recursion-converges-preemptible", l1_pure_mutual_recursion_converges_preemptible),
    ("target", "Phase-B", "INV-S2", "custom-guard-and-tls-in-generic-containers", s2_custom_guard_and_tls_in_generic_containers),
    ("target", "Phase-B", "INV-S2", "mem-swap-replace-take-and-ptr-replace-guard", s2_mem_swap_replace_take_and_ptr_replace_guard),
    ("target", "Phase-B", "INV-C1", "forget-closure-coroutine-capturing-dyn-any", c1_forget_closure_coroutine_capturing_dyn_any),
    ("target", "Phase-C", "INV-L2", "mapped-mutex-rwlock-and-custom-guard-no-false-poison", l2_mapped_mutex_rwlock_and_custom_guard_no_false_poison),
    ("target", "Phase-B", "INV-R6", "cancelled-async-coroutine-guard-drop", r6_cancelled_async_coroutine_guard_drop),
];

fn main() {
    let strict = std::env::args().any(|arg| arg == "--strict-targets");
    let mut baseline_failures = 0usize;
    let mut target_failures = 0usize;
    for &(tier, phase, inv_id, case_id, test) in CASES {
        let outcome = std::thread::spawn(move || {
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(test));
            let detail = match result {
                Ok(()) => None,
                Err(payload) => Some(if let Some(s) = payload.downcast_ref::<String>() { s.clone() } else if let Some(s) = payload.downcast_ref::<&str>() { (*s).to_owned() } else { "non-string panic".to_owned() }),
            };
            if check_poll_boundary_depth().1 { let _ = clear_poison(); }
            detail
        }).join();
        let detail = match outcome {
            Ok(None) => "ok".to_owned(),
            Ok(Some(detail)) => detail.replace('\t', " ").replace('\n', " "),
            Err(_) => "case-thread-panicked".to_owned(),
        };
        let status = if detail == "ok" { "PASS" } else { "FAIL" };
        if status == "FAIL" { if tier == "baseline" { baseline_failures += 1; } else { target_failures += 1; } }
        println!("MATRIX_CASE\t{}\t{}\t{}\t{}\t{}\t{}", tier, phase, inv_id, case_id, status, detail);
    }
    if baseline_failures != 0 || (strict && target_failures != 0) { std::process::exit(1); }
}
struct SimChannelState {
    permits: AtomicUsize,
    senders: AtomicUsize,
    value: AtomicUsize,
}

struct SimSender(Arc<SimChannelState>);
struct SimReceiver(Arc<SimChannelState>);

impl SimSender {
    #[inline(never)]
    fn try_acquire_permit(&self) -> Result<(), ()> {
        let mut cur = self.0.permits.load(Ordering::Relaxed);
        loop {
            if cur == 0 {
                return Err(());
            }
            match self.0.permits.compare_exchange_weak(
                cur,
                cur - 1,
                Ordering::Acquire,
                Ordering::Relaxed,
            ) {
                Ok(_) => return Ok(()),
                Err(next) => cur = next,
            }
        }
    }

    #[inline(never)]
    fn try_send(&self, val: u64) -> Result<(), u64> {
        if self.try_acquire_permit().is_err() {
            return Err(val);
        }
        self.0.value.store(val as usize, Ordering::Release);
        Ok(())
    }
}

impl Drop for SimSender {
    #[inline(never)]
    fn drop(&mut self) {
        self.0.senders.fetch_sub(1, Ordering::Release);
    }
}

impl SimReceiver {
    #[inline(never)]
    fn try_recv(&mut self) -> Option<u64> {
        let v = self.0.value.swap(0, Ordering::AcqRel);
        if v == 0 {
            None
        } else {
            self.0.permits.fetch_add(1, Ordering::Release);
            Some(v as u64)
        }
    }

    fn recv(&mut self) -> SimRecvFuture<'_> {
        SimRecvFuture { rx: self }
    }
}

impl Drop for SimReceiver {
    #[inline(never)]
    fn drop(&mut self) {
        self.0.permits.fetch_add(1, Ordering::Release);
    }
}

struct SimRecvFuture<'a> {
    rx: &'a mut SimReceiver,
}

impl Future for SimRecvFuture<'_> {
    type Output = Option<u64>;

    #[inline(never)]
    fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Option<u64>> {
        let this = self.get_mut();
        match this.rx.try_recv() {
            Some(v) => Poll::Ready(Some(v)),
            None => Poll::Pending,
        }
    }
}

fn sim_channel(capacity: usize) -> (SimSender, SimReceiver) {
    let state = Arc::new(SimChannelState {
        permits: AtomicUsize::new(capacity),
        senders: AtomicUsize::new(1),
        value: AtomicUsize::new(0),
    });
    (SimSender(Arc::clone(&state)), SimReceiver(state))
}

#[inline(never)]
fn sim_compute_cpu_work(iters: u64, mut acc: u64) -> (u64, usize) {
    let observed = depth();
    for i in 0..iters {
        acc = acc.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(i | 1);
    }
    (acc, observed)
}

#[inline(never)]
fn run_plain_channel_loop() -> (u64, usize) {
    let (tx, mut rx) = sim_channel(2);
    let _ = tx.try_send(1);
    let mut acc = 1_u64;
    let mut max_depth = 0_usize;
    for _ in 0..8 {
        if let Some(v) = rx.try_recv() {
            let _ = tx.try_send(v.wrapping_add(1));
            let (next, d) = sim_compute_cpu_work(64, acc ^ v);
            acc = next;
            max_depth = max_depth.max(d);
        }
    }
    (acc, max_depth)
}

fn l1_channel_drop_handle_loop_stays_preemptible() {
    let (acc, max_depth) = run_plain_channel_loop();
    let _ = std::hint::black_box(acc);
    assert_eq!(max_depth, 0, "plain channel loop must stay at depth 0 during CPU work");
    expect_clean();
}

fn l1_async_coroutine_mpsc_loop_stays_preemptible() {
    let waker = noop_waker();
    let mut cx = Context::from_waker(&waker);
    let mut fut = Box::pin(async move {
        let (tx, mut rx) = sim_channel(2);
        let _ = tx.try_send(1);
        let mut acc = 1_u64;
        let mut max_depth = 0_usize;
        for _ in 0..8 {
            if let Some(v) = rx.recv().await {
                let _ = tx.try_send(v.wrapping_add(1));
                let (next, d) = sim_compute_cpu_work(64, acc ^ v);
                acc = next;
                max_depth = max_depth.max(d);
            }
        }
        (acc, max_depth)
    });
    let Poll::Ready((acc, max_depth)) = fut.as_mut().poll(&mut cx) else {
        panic!("expected simulated async channel coroutine to complete");
    };
    let _ = std::hint::black_box(acc);
    assert_eq!(
        max_depth, 0,
        "async coroutine channel loop must stay at depth 0 during CPU work"
    );
    expect_clean();
}

// ---------------------------------------------------------------------------
// Holistic Wave-0 expansion cases (projected out-params, compound constants,
// uncovered ShimKind/Closure/Coroutine vtables, async closures, catch_unwind,
// OnceLock/LazyLock liveness, and pure mutual recursion SCC convergence).
// ---------------------------------------------------------------------------

struct ProjectedHolder<'a> {
    tag: u64,
    slot: Option<MyMutexGuard<'a, u64>>,
    tls_slot: Option<*const Cell<u64>>,
}

#[inline(never)]
fn write_guard_into_slot<'a>(out: &mut Option<MyMutexGuard<'a, u64>>, lock: &'a MyMutex<u64>) {
    *out = Some(lock.lock());
}

#[inline(never)]
fn write_tls_into_slot(out: &mut Option<*const Cell<u64>>) {
    *out = Some(TLS_CELL.with(|cell| cell as *const Cell<u64>));
}

#[inline(never)]
fn fill_guard_via_holder_ref<'a>(holder: &mut ProjectedHolder<'a>, lock: &'a MyMutex<u64>) {
    write_guard_into_slot(&mut holder.slot, lock);
}

#[inline(never)]
fn fill_tls_via_holder_ref(holder: &mut ProjectedHolder<'_>) {
    write_tls_into_slot(&mut holder.tls_slot);
}

#[inline(never)]
fn probe_depth_unrelated(seed: u64) -> (u64, usize) {
    (seed.wrapping_mul(3).wrapping_add(1), depth())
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

#[inline(never)]
fn s2_projected_mut_outparam_guard_and_tls() {
    let lock = MyMutex::new(10_u64);
    {
        let mut holder = ProjectedHolder { tag: 1, slot: None, tls_slot: None };
        write_guard_into_slot(&mut holder.slot, &lock);
        let (_, observed) = probe_depth_unrelated(holder.tag);
        if deferred() {
            assert!(observed > 0, "direct &mut holder.slot guard write must defer caller");
        }
        drop(holder);
        expect_clean();
    }
    {
        let mut holder = ProjectedHolder { tag: 2, slot: None, tls_slot: None };
        write_tls_into_slot(&mut holder.tls_slot);
        let (_, observed) = probe_depth_unrelated(holder.tag);
        if deferred() {
            assert!(observed > 0, "direct &mut holder.tls_slot write must defer caller");
        }
        let _ = std::hint::black_box(holder.tls_slot);
        drop(holder);
        expect_clean();
    }
    {
        let mut holder = ProjectedHolder { tag: 3, slot: None, tls_slot: None };
        fill_guard_via_holder_ref(&mut holder, &lock);
        let (_, observed) = probe_depth_unrelated(holder.tag);
        if deferred() {
            assert!(observed > 0, "nested &mut (*holder).slot guard write must defer caller");
        }
        drop(holder);
        expect_clean();
    }
    {
        let mut holder = ProjectedHolder { tag: 4, slot: None, tls_slot: None };
        fill_tls_via_holder_ref(&mut holder);
        let (_, observed) = probe_depth_unrelated(holder.tag);
        if deferred() {
            assert!(observed > 0, "nested &mut (*holder).tls_slot write must defer caller");
        }
        let _ = std::hint::black_box(holder.tls_slot);
        drop(holder);
        expect_clean();
    }
    {
        let waker = noop_waker();
        let mut cx = Context::from_waker(&waker);
        let mut fut = Box::pin(async {
            let mut holder = ProjectedHolder { tag: 5, slot: None, tls_slot: None };
            write_guard_into_slot(&mut holder.slot, &lock);
            YieldOnce(false).await;
            let (_, observed) = probe_depth_unrelated(holder.tag);
            drop(holder);
            observed
        });
        assert!(matches!(fut.as_mut().poll(&mut cx), Poll::Pending));
        let (_, between_polls) = probe_depth_unrelated(6);
        if deferred() {
            assert!(
                between_polls > 0,
                "coroutine holding guard written via &mut holder.slot must defer across Pending"
            );
        }
        let Poll::Ready(after_yield) = fut.as_mut().poll(&mut cx) else {
            panic!("expected second poll to complete");
        };
        if deferred() {
            assert!(after_yield > 0, "coroutine must remain deferred until projected guard drops");
        }
        drop(fut);
        expect_clean();
    }
}

struct SendTlsPtr(*const Cell<u64>);
unsafe impl Send for SendTlsPtr {}

struct ConstStaticHolder {
    ptr: *mut u64,
    tag: u64,
}
unsafe impl Sync for ConstStaticHolder {}

static mut COMPOUND_CONST_STATIC: u64 = 99;
const INDIRECT_STATIC_HOLDER: ConstStaticHolder = ConstStaticHolder {
    ptr: ptr::addr_of_mut!(COMPOUND_CONST_STATIC),
    tag: 7,
};
const SLICE_STATIC_HOLDER: &[*mut u64] = &[ptr::addr_of_mut!(COMPOUND_CONST_STATIC)];

#[inline(never)]
fn make_send_tls_ptr() -> SendTlsPtr {
    SendTlsPtr(TLS_CELL.with(|cell| cell as *const Cell<u64>))
}

struct ConstFnTable {
    tag: u64,
    func: fn() -> SendTlsPtr,
}
const INDIRECT_FN_TABLE: ConstFnTable = ConstFnTable { tag: 9, func: make_send_tls_ptr };

#[inline(never)]
fn observe_const_static_ptr(p: *mut u64, delta: u64) -> (u64, usize) {
    let observed = depth();
    unsafe {
        *p = (*p).wrapping_add(delta);
        (*p, observed)
    }
}

#[inline(never)]
fn touch_indirect_const_static() -> (u64, usize) {
    let holder = INDIRECT_STATIC_HOLDER;
    let p = holder.ptr;
    observe_const_static_ptr(p, holder.tag)
}

#[inline(never)]
fn touch_slice_const_static(idx: usize) -> (u64, usize) {
    let slice = SLICE_STATIC_HOLDER;
    let p = slice[idx];
    observe_const_static_ptr(p, 3)
}

fn m1_compound_const_static_mut_and_fnptr() {
    let (v1, d1) = touch_indirect_const_static();
    let _ = std::hint::black_box(v1);
    if deferred() {
        assert!(d1 > 0, "ConstValue::Indirect holding static mut pointer must defer");
    }
    expect_clean();

    let (v2, d2) = touch_slice_const_static(std::hint::black_box(0));
    let _ = std::hint::black_box(v2);
    if deferred() {
        assert!(d2 > 0, "ConstValue::Slice holding static mut pointer must defer");
    }
    expect_clean();

    let table = std::hint::black_box(INDIRECT_FN_TABLE);
    let leaked = (table.func)();
    let _ = std::hint::black_box((table.tag, leaked.0));
    expect_poison();
    let _ = clear_poison();
    expect_clean();
}

struct ClonedTls(SendTlsPtr);
impl Clone for ClonedTls {
    #[inline(never)]
    fn clone(&self) -> Self {
        ClonedTls(make_send_tls_ptr())
    }
}

#[inline(never)]
fn call_dyn_fn_send_tls(f: &dyn Fn() -> SendTlsPtr) -> SendTlsPtr {
    f()
}

#[inline(never)]
fn poll_dyn_future_send_tls<'a>(
    mut fut: Pin<Box<dyn Future<Output = SendTlsPtr> + 'a>>,
) -> SendTlsPtr {
    let waker = noop_waker();
    let mut cx = Context::from_waker(&waker);
    match fut.as_mut().poll(&mut cx) {
        Poll::Ready(val) => val,
        Poll::Pending => panic!("unexpected Pending"),
    }
}

#[inline(never)]
fn invoke_async_fn_once<F: AsyncFnOnce() -> SendTlsPtr>(f: F) -> SendTlsPtr {
    poll_dyn_future_send_tls(Box::pin(f()))
}

#[inline(never)]
fn call_dyn_fn_once_fnptr(f: Box<dyn FnOnce() -> SendTlsPtr>) -> SendTlsPtr {
    f()
}

fn c3_shim_kind_dyn_closure_coroutine_clone_fnptr() {
    // 1. VtblEntry::Method(InstanceKind::Item(DefKind::Closure))
    let seed = std::hint::black_box(1_u64);
    let closure = move || {
        let p = make_send_tls_ptr();
        let _ = std::hint::black_box(seed);
        p
    };
    let leaked1 = call_dyn_fn_send_tls(&closure);
    let _ = std::hint::black_box(leaked1.0);
    expect_poison();
    let _ = clear_poison();
    expect_clean();

    // 2. VtblEntry::Method(InstanceKind::Item(coroutine DefId))
    let leaked2 = poll_dyn_future_send_tls(Box::pin(async move {
        let _ = std::hint::black_box(seed);
        make_send_tls_ptr()
    }));
    let _ = std::hint::black_box(leaked2.0);
    expect_poison();
    let _ = clear_poison();
    expect_clean();

    // 3. ShimKind::FnPtr (`<fn() as FnOnce>::call_once` in vtable)
    let fp: fn() -> SendTlsPtr = make_send_tls_ptr;
    let leaked3 = call_dyn_fn_once_fnptr(Box::new(fp));
    let _ = std::hint::black_box(leaked3.0);
    expect_poison();
    let _ = clear_poison();
    expect_clean();

    // 4. ShimKind::Clone (reified `<closure as Clone>::clone` fn pointer)
    let payload = ClonedTls(SendTlsPtr(ptr::null()));
    let cloneable = move || {
        let _ = &payload;
        payload.0.0 as usize
    };
    let clone_fn: fn(&_) -> _ = std::hint::black_box(Clone::clone);
    let cloned = clone_fn(&cloneable);
    let _ = std::hint::black_box(cloned());
    expect_poison();
    let _ = clear_poison();
    expect_clean();
}

fn c3_async_closure_coroutine_upvar_and_vtable() {
    let waker = noop_waker();
    let mut cx = Context::from_waker(&waker);

    // 1. Direct async closure (`AggregateKind::CoroutineClosure`) capturing &mut Option<guard>
    let lock = MyMutex::new(55_u64);
    let mut guard_slot: Option<MyMutexGuard<'_, u64>> = None;
    let mut fill_async = async || {
        guard_slot = Some(lock.lock());
    };
    {
        let mut fut = std::pin::pin!(fill_async());
        assert!(matches!(fut.as_mut().poll(&mut cx), Poll::Ready(())));
    }
    let (_, observed) = probe_depth_unrelated(77);
    if deferred() {
        assert!(observed > 0, "async closure storing guard into captured &mut must defer caller");
    }
    drop(guard_slot);
    expect_clean();

    // 2. Async closure coerced via `ConstructCoroutineInClosure` + `dyn Future` vtable
    let seed = std::hint::black_box(3_u64);
    let make_fut = async move || {
        let _ = std::hint::black_box(seed);
        make_send_tls_ptr()
    };
    let leaked = invoke_async_fn_once(make_fut);
    let _ = std::hint::black_box(leaked.0);
    expect_poison();
    let _ = clear_poison();
    expect_clean();
}

struct UnwindDepthProbe<'a>(&'a AtomicUsize);
impl Drop for UnwindDepthProbe<'_> {
    fn drop(&mut self) {
        self.0.store(depth(), Ordering::Relaxed);
    }
}

#[inline(never)]
fn panic_inside_lock_and_tls(lock: &MyMutex<u64>, probe_depth: &AtomicUsize) {
    let _guard = lock.lock();
    TLS_CELL.with(|cell| {
        let _probe = UnwindDepthProbe(probe_depth);
        cell.set(cell.get().wrapping_add(1));
        panic!("expected unwind inside deferred region");
    });
}

fn c1_catch_unwind_inside_deferred_region() {
    let lock = MyMutex::new(1_u64);
    let probe_depth = AtomicUsize::new(0);
    let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        panic_inside_lock_and_tls(&lock, &probe_depth);
    }));
    assert!(caught.is_err(), "expected panic to be caught");
    if deferred() {
        assert!(
            probe_depth.load(Ordering::Relaxed) > 0,
            "deferral must stay active during unwind cleanup inside deferred region"
        );
    }
    expect_clean();
    let (_, post_depth) = sim_compute_cpu_work(32, 9);
    assert_eq!(post_depth, 0, "pure work after catch_unwind must run at depth 0");
}

static INIT_ONCE_VAL: OnceLock<u64> = OnceLock::new();
static INIT_LAZY_VAL: LazyLock<u64> = LazyLock::new(|| 42);

#[inline(never)]
fn run_oncelock_lazylock_loop(iters: u64) -> (u64, usize) {
    let mut acc = 1_u64;
    let mut max_depth = 0_usize;
    for i in 0..iters {
        let a = INIT_ONCE_VAL.get().copied().unwrap_or(0);
        let b = *INIT_LAZY_VAL;
        let (next, d) = sim_compute_cpu_work(32, acc ^ a ^ b ^ i);
        acc = next;
        max_depth = max_depth.max(d);
    }
    (acc, max_depth)
}

fn l1_oncelock_lazylock_loop_preemptible() {
    let _ = INIT_ONCE_VAL.get_or_init(|| 13);
    let _ = *INIT_LAZY_VAL;
    let (acc, max_depth) = run_oncelock_lazylock_loop(16);
    let _ = std::hint::black_box(acc);
    assert_eq!(
        max_depth, 0,
        "OnceLock::get and LazyLock::deref loop must stay at depth 0 during CPU work"
    );
    expect_clean();
}

macro_rules! define_pure_scc_ring {
    ($($name:ident => $next:ident),+ $(,)?) => {
        $(
            #[inline(never)]
            fn $name(steps: usize, acc: u64, max_depth: &mut usize) -> u64 {
                *max_depth = (*max_depth).max(depth());
                let next_acc = acc.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(steps as u64 | 1);
                if steps == 0 {
                    next_acc
                } else {
                    $next(steps - 1, next_acc, max_depth)
                }
            }
        )+
    };
}

define_pure_scc_ring!(
    pure_scc_0 => pure_scc_1,
    pure_scc_1 => pure_scc_2,
    pure_scc_2 => pure_scc_3,
    pure_scc_3 => pure_scc_4,
    pure_scc_4 => pure_scc_5,
    pure_scc_5 => pure_scc_6,
    pure_scc_6 => pure_scc_7,
    pure_scc_7 => pure_scc_8,
    pure_scc_8 => pure_scc_9,
    pure_scc_9 => pure_scc_0,
);

fn l1_pure_mutual_recursion_converges_preemptible() {
    let mut max_depth = 0_usize;
    let acc = pure_scc_0(25, 7, &mut max_depth);
    let _ = std::hint::black_box(acc);
    assert_eq!(
        max_depth, 0,
        "10-node pure mutually recursive SCC must converge to Preemptible at depth 0"
    );
    expect_clean();
}

// ---------------------------------------------------------------------------
// Schema v18 systemic expansion cases (relational arg-to-arg container and
// swap/replace transfer, closure/coroutine TyKind dyn-capture tracking,
// unwind-free ManuallyDrop mapped-guard transfers, and cancelled async
// coroutine guard cleanup).
// ---------------------------------------------------------------------------

#[inline(never)]
fn s2_custom_guard_and_tls_in_generic_containers() {
    let lock = MyMutex::new(1_u64);
    {
        let mut map: HashMap<u64, MyMutexGuard<'_, u64>> = HashMap::new();
        map.insert(1, lock.lock());
        let (_, d) = probe_depth_unrelated(1);
        if deferred() {
            assert!(d > 0, "HashMap::insert with custom guard must keep map deferred");
        }
        drop(map);
        expect_clean();
    }
    {
        let mut vec: Vec<MyMutexGuard<'_, u64>> = Vec::new();
        vec.push(lock.lock());
        let (_, d) = probe_depth_unrelated(2);
        if deferred() {
            assert!(d > 0, "Vec::push with custom guard must keep vec deferred");
        }
        drop(vec);
        expect_clean();
    }
    {
        let mut dq: VecDeque<MyMutexGuard<'_, u64>> = VecDeque::new();
        dq.push_back(lock.lock());
        let (_, d) = probe_depth_unrelated(3);
        if deferred() {
            assert!(d > 0, "VecDeque::push_back with custom guard must keep deque deferred");
        }
        drop(dq);
        expect_clean();
    }
    {
        let mut vec: Vec<*const Cell<u64>> = Vec::new();
        vec.push(TLS_CELL.with(|cell| cell as *const Cell<u64>));
        let (_, d) = probe_depth_unrelated(4);
        if deferred() {
            assert!(d > 0, "Vec::push with TLS pointer must keep vec deferred");
        }
        let _ = std::hint::black_box(vec.len());
        drop(vec);
        expect_clean();
    }
    {
        let mut map: HashMap<u64, *const Cell<u64>> = HashMap::new();
        map.insert(7, TLS_CELL.with(|cell| cell as *const Cell<u64>));
        let (_, d) = probe_depth_unrelated(5);
        if deferred() {
            assert!(d > 0, "HashMap::insert with TLS pointer must keep map deferred");
        }
        let _ = std::hint::black_box(map.len());
        drop(map);
        expect_clean();
    }
}

#[inline(never)]
fn s2_mem_swap_replace_take_and_ptr_replace_guard() {
    let lock = MyMutex::new(1_u64);
    {
        let mut a: Option<MyMutexGuard<'_, u64>> = Some(lock.lock());
        let mut b: Option<MyMutexGuard<'_, u64>> = None;
        mem::swap(&mut a, &mut b);
        drop(a);
        let (_, d) = probe_depth_unrelated(10);
        if deferred() {
            assert!(d > 0, "mem::swap must transfer custom guard deferral to target");
        }
        drop(b);
        expect_clean();
    }
    {
        let mut slot: Option<MyMutexGuard<'_, u64>> = None;
        let old = mem::replace(&mut slot, Some(lock.lock()));
        drop(old);
        let (_, d) = probe_depth_unrelated(11);
        if deferred() {
            assert!(d > 0, "mem::replace must transfer custom guard deferral to slot");
        }
        drop(slot);
        expect_clean();
    }
    {
        let mut slot: Option<MyMutexGuard<'_, u64>> = None;
        let old = unsafe { ptr::replace(&mut slot, Some(lock.lock())) };
        drop(old);
        let (_, d) = probe_depth_unrelated(12);
        if deferred() {
            assert!(d > 0, "ptr::replace must transfer custom guard deferral to slot");
        }
        drop(slot);
        expect_clean();
    }
    {
        let mut slot: Option<MyMutexGuard<'_, u64>> = Some(lock.lock());
        let taken = mem::take(&mut slot);
        let (_, d1) = probe_depth_unrelated(13);
        if deferred() {
            assert!(d1 > 0, "mem::take must preserve deferral on taken guard");
        }
        drop(taken);
        let (_, d2) = probe_depth_unrelated(14);
        assert_eq!(d2, 0, "mem::take must leave cleared None slot at depth 0 after taken drops");
        drop(slot);
        expect_clean();
    }
}

#[inline(never)]
fn forget_closure_of_arg_dyn(hidden: Box<dyn Any>) {
    let clos = move || {
        let _ = &hidden;
    };
    mem::forget(clos);
}

#[inline(never)]
fn forget_coroutine_of_arg_dyn(hidden: Box<dyn Any>) {
    let fut = async move {
        let _ = &hidden;
    };
    mem::forget(fut);
}

#[inline(never)]
fn forget_async_closure_of_arg_dyn(hidden: Box<dyn Any>) {
    let clos = async move || {
        let _ = &hidden;
    };
    mem::forget(clos);
}

#[inline(never)]
fn forget_noncapturing_dyn_sig_closure() {
    let owned_label = String::from("benign");
    let clos = move |_arg: Box<dyn Any>| {
        let _ = &owned_label;
    };
    mem::forget(clos);
}

fn c1_forget_closure_coroutine_capturing_dyn_any() {
    forget_closure_of_arg_dyn(Box::new(1_u64));
    expect_poison();
    let _ = clear_poison();
    expect_clean();

    forget_coroutine_of_arg_dyn(Box::new(2_u64));
    expect_poison();
    let _ = clear_poison();
    expect_clean();

    forget_async_closure_of_arg_dyn(Box::new(3_u64));
    expect_poison();
    let _ = clear_poison();
    expect_clean();

    forget_noncapturing_dyn_sig_closure();
    expect_clean();
}

struct MappedMyGuard<'a, U> {
    lock: &'a MyMutex<u64>,
    data: *mut U,
    _not_send: std::marker::PhantomData<*mut ()>,
}
impl<U> Deref for MappedMyGuard<'_, U> {
    type Target = U;
    fn deref(&self) -> &U {
        unsafe { &*self.data }
    }
}
impl<U> Drop for MappedMyGuard<'_, U> {
    fn drop(&mut self) {
        self.lock.locked.store(false, Ordering::Release);
    }
}

#[inline(never)]
fn map_my_guard<'a>(orig: MyMutexGuard<'a, u64>) -> MappedMyGuard<'a, u64> {
    let data = orig.lock.value.get();
    let orig = ManuallyDrop::new(orig);
    MappedMyGuard { lock: orig.lock, data, _not_send: std::marker::PhantomData }
}

#[inline(never)]
fn leak_one_keep_one<'a>(
    a: std::sync::MutexGuard<'a, u64>,
    b: std::sync::MutexGuard<'a, u64>,
) -> std::sync::MutexGuard<'a, u64> {
    let _ = ManuallyDrop::new(a);
    b
}

fn l2_mapped_mutex_rwlock_and_custom_guard_no_false_poison() {
    let m = Mutex::new((10_u64, 20_u64));
    {
        let g = std::sync::MutexGuard::map(m.lock().unwrap(), |pair| &mut pair.0);
        let (_, d) = probe_depth_unrelated(*g);
        if deferred() {
            assert!(d > 0, "MappedMutexGuard must stay deferred while held");
        }
        drop(g);
        expect_clean();
    }
    {
        let g = std::sync::MutexGuard::filter_map(m.lock().unwrap(), |pair| Some(&mut pair.1))
            .ok()
            .unwrap();
        let (_, d) = probe_depth_unrelated(*g);
        if deferred() {
            assert!(d > 0, "filter_map MappedMutexGuard must stay deferred while held");
        }
        drop(g);
        expect_clean();
    }
    let rw = RwLock::new((30_u64, 40_u64));
    {
        let g = std::sync::RwLockWriteGuard::map(rw.write().unwrap(), |pair| &mut pair.0);
        let (_, d) = probe_depth_unrelated(*g);
        if deferred() {
            assert!(d > 0, "MappedRwLockWriteGuard must stay deferred while held");
        }
        drop(g);
        expect_clean();
    }
    let custom = MyMutex::new(50_u64);
    {
        let g = map_my_guard(custom.lock());
        let (_, d) = probe_depth_unrelated(*g);
        if deferred() {
            assert!(d > 0, "custom mapped guard must stay deferred while held");
        }
        drop(g);
        expect_clean();
    }
    // Negative adversarial control: ManuallyDrop of an unreturned guard must still poison.
    let poisoned = std::thread::spawn(|| {
        let m1 = Box::leak(Box::new(Mutex::new(1_u64)));
        let m2 = Mutex::new(2_u64);
        let kept = leak_one_keep_one(m1.lock().unwrap(), m2.lock().unwrap());
        drop(kept);
        check_poll_boundary_depth().1
    })
    .join()
    .unwrap();
    if deferred() {
        assert!(poisoned, "ManuallyDrop of an unreturned guard must still poison");
    }
    expect_clean();
}

fn r6_cancelled_async_coroutine_guard_drop() {
    let lock = MyMutex::new(99_u64);
    let waker = noop_waker();
    let mut cx = Context::from_waker(&waker);
    let mut fut = Box::pin(async {
        let _guard = lock.lock();
        YieldOnce(false).await;
    });
    assert!(matches!(fut.as_mut().poll(&mut cx), Poll::Pending));
    let (_, d_susp) = probe_depth_unrelated(88);
    if deferred() {
        assert!(d_susp > 0, "suspended coroutine holding custom guard must defer caller");
    }
    drop(fut);
    expect_clean();
    // Verify the cancelled coroutine released the underlying lock.
    let reacquired = lock.lock();
    assert_eq!(*reacquired, 99);
    drop(reacquired);
    expect_clean();
}
