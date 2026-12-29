//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]

use std::cell::{Cell, UnsafeCell};
use std::collections::{BTreeMap, HashMap};
use std::marker::PhantomData;
use std::mem;
use std::ops::{Deref, DerefMut};
use std::ptr;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::preempt::{check_poll_boundary_depth, clear_poison, depth, DeferGuard};

thread_local! {
    static TLS_CELL: Cell<u64> = const { Cell::new(13) };
}

static mut GLOBAL_SCALAR: u64 = 37;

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
        let (current_depth, poisoned) = check_poll_boundary_depth();
        assert!(current_depth > 0 || poisoned);
        self.lock.unlock();
    }
}

struct MyRwLock<T> {
    locked: AtomicBool,
    value: UnsafeCell<T>,
}

impl<T> MyRwLock<T> {
    fn new(value: T) -> Self {
        Self { locked: AtomicBool::new(false), value: UnsafeCell::new(value) }
    }

    #[inline]
    fn write(&self) -> MyRwLockWriteGuard<'_, T> {
        while self.locked.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed).is_err() {
            std::hint::spin_loop();
        }
        MyRwLockWriteGuard { lock: self, _not_send: PhantomData }
    }

    fn unlock(&self) {
        self.locked.store(false, Ordering::Release);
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
        let (current_depth, poisoned) = check_poll_boundary_depth();
        assert!(current_depth > 0 || poisoned);
        self.lock.unlock();
    }
}

fn assert_clean() {
    assert_eq!(depth(), 0);
    assert_eq!(check_poll_boundary_depth(), (0, false));
}

#[inline(never)]
fn acquire_or_cold_poison(m: &MyMutex<u64>, cold: bool) -> MyMutexGuard<'_, u64> {
    if cold {
        mem::forget(m.lock());
    }
    m.lock()
}

#[inline(never)]
fn tls_or_cold_poison(cold: bool) -> *mut u64 {
    if cold {
        mem::forget(DeferGuard::new());
    }
    TLS_CELL.with(|cell| cell.as_ptr())
}

#[inline(never)]
fn outparam_or_cold_poison(slot: &mut *mut u64, cold: bool) {
    if cold {
        mem::forget(DeferGuard::new());
    } else {
        *slot = TLS_CELL.with(|cell| cell.as_ptr());
    }
}

#[inline(never)]
fn guard_and_tls_outparam<'a>(m: &'a MyMutex<u64>, slot: &mut *mut u64) -> MyMutexGuard<'a, u64> {
    *slot = TLS_CELL.with(|cell| cell.as_ptr());
    m.lock()
}

fn hot_path_lock_and_cold_poison_are_orthogonal() {
    let mutex = MyMutex::new(5);
    let guard = acquire_or_cold_poison(&mutex, false);
    assert!(depth() > 0);
    assert!(!check_poll_boundary_depth().1);
    drop(guard);
    assert_clean();

    let mut tls_ptr = tls_or_cold_poison(false);
    assert!(depth() > 0);
    assert!(!check_poll_boundary_depth().1);
    let _ = std::hint::black_box(tls_ptr.addr());
    assert!(check_poll_boundary_depth().1);
    tls_ptr = ptr::null_mut();
    assert!(tls_ptr.is_null());
    assert!(clear_poison());
    assert_clean();

    let mut slot = ptr::null_mut();
    outparam_or_cold_poison(&mut slot, false);
    assert!(depth() > 0);
    assert!(!slot.is_null());
    slot = ptr::null_mut();
    assert!(slot.is_null());
    assert_clean();

    let mut combined_slot = ptr::null_mut();
    let combined_guard = guard_and_tls_outparam(&mutex, &mut combined_slot);
    assert!(depth() > 0);
    assert!(!combined_slot.is_null());
    drop(combined_guard);
    assert!(depth() > 0);
    std::hint::black_box(combined_slot);
    combined_slot = ptr::null_mut();
    assert!(combined_slot.is_null());
    assert_clean();
}

#[inline(never)]
fn static_read_then_tls_pointer() -> *mut u64 {
    let value = unsafe { GLOBAL_SCALAR };
    std::hint::black_box(value);
    TLS_CELL.with(|cell| cell.as_ptr())
}

#[inline(never)]
fn tls_touch_then_guard(m: &MyMutex<u64>) -> MyMutexGuard<'_, u64> {
    TLS_CELL.with(|cell| cell.set(cell.get() + 1));
    m.lock()
}

fn diagnostic_cause_ordering_stays_sound() {
    let mut tls_ptr = static_read_then_tls_pointer();
    assert!(check_poll_boundary_depth().0 > 0);
    assert_eq!(check_poll_boundary_depth().1, false);
    let _ = std::hint::black_box(tls_ptr.addr());
    assert_eq!(check_poll_boundary_depth().1, true);
    tls_ptr = ptr::null_mut();
    assert!(tls_ptr.is_null());
    assert!(clear_poison());
    assert_clean();

    let mutex = MyMutex::new(9);
    let guard = tls_touch_then_guard(&mutex);
    assert!(depth() > 0);
    drop(guard);
    assert_clean();
}

trait Stasher {
    fn stash_tls(&mut self, slot: &mut *mut u64);
    fn stash_guard<'a>(&mut self, m: &'a MyMutex<u64>, out: &mut Option<MyMutexGuard<'a, u64>>);
}

struct TlsStasher;

impl Stasher for TlsStasher {
    #[inline(never)]
    fn stash_tls(&mut self, slot: &mut *mut u64) {
        *slot = TLS_CELL.with(|cell| cell.as_ptr());
    }

    #[inline(never)]
    fn stash_guard<'a>(&mut self, m: &'a MyMutex<u64>, out: &mut Option<MyMutexGuard<'a, u64>>) {
        *out = Some(m.lock());
    }
}

#[inline(never)]
fn call_stash_tls(stasher: &mut dyn Stasher, slot: &mut *mut u64) {
    stasher.stash_tls(slot);
}

#[inline(never)]
fn call_stash_guard<'a>(
    stasher: &mut dyn Stasher,
    m: &'a MyMutex<u64>,
    out: &mut Option<MyMutexGuard<'a, u64>>,
) {
    stasher.stash_guard(m, out);
}

fn dyn_stasher_escapes_remain_protected() {
    let mut stasher: Box<dyn Stasher> = Box::new(TlsStasher);
    let mut slot = ptr::null_mut();
    call_stash_tls(&mut *stasher, &mut slot);
    assert!(!slot.is_null());
    let (current_depth, poisoned) = check_poll_boundary_depth();
    assert!(current_depth > 0 || poisoned);
    slot = ptr::null_mut();
    assert!(slot.is_null());
    if check_poll_boundary_depth().1 {
        assert!(clear_poison());
    }
    assert_clean();

    let mutex = MyMutex::new(11);
    let mut out = None;
    call_stash_guard(&mut *stasher, &mutex, &mut out);
    assert!(out.is_some());
    let (current_depth, poisoned) = check_poll_boundary_depth();
    assert!(current_depth > 0 || poisoned);
    drop(out.take());
    if check_poll_boundary_depth().1 {
        assert!(clear_poison());
    }
    assert_clean();
}

#[repr(C)]
struct CallbackBox {
    cb: fn() -> usize,
}

#[inline(never)]
fn ffi_callback_target() -> usize {
    depth()
}

#[unsafe(no_mangle)]
#[allow(improper_ctypes_definitions)]
extern "C" fn ffi_return_callback_box() -> CallbackBox {
    CallbackBox { cb: ffi_callback_target }
}

#[allow(improper_ctypes)]
unsafe extern "C" {
    #[link_name = "ffi_return_callback_box"]
    fn ffi_return_callback_box_linked() -> CallbackBox;
}

#[inline(never)]
fn call_ffi_callback_box() -> usize {
    let cb_box = unsafe { ffi_return_callback_box_linked() };
    (cb_box.cb)()
}

#[inline(never)]
fn write_tls_into(slot: &mut *mut u64) {
    *slot = TLS_CELL.with(|cell| cell.as_ptr());
}

#[inline(never)]
fn merged_mut_ref_reads_a(pick_a: bool) -> usize {
    let mut a = ptr::null_mut();
    let mut b = ptr::null_mut();
    let selected = if pick_a { &mut a } else { &mut b };
    write_tls_into(selected);
    let observed = depth();
    assert!(observed > 0);
    let _ = std::hint::black_box(a);
    observed
}

#[inline(never)]
fn merged_mut_ref_reads_b(pick_a: bool) -> usize {
    let mut a = ptr::null_mut();
    let mut b = ptr::null_mut();
    let selected = if pick_a { &mut a } else { &mut b };
    write_tls_into(selected);
    let observed = depth();
    assert!(observed > 0);
    let _ = std::hint::black_box(b);
    observed
}

fn ffi_struct_and_merged_outparam_paths() {
    assert!(call_ffi_callback_box() >= 1);
    assert_clean();

    assert!(merged_mut_ref_reads_a(true) > 0);
    assert_clean();
    assert!(merged_mut_ref_reads_b(false) > 0);
    assert_clean();
}

struct HashStore {
    entries: HashMap<u64, MyMutex<Vec<u64>>>,
}

impl HashStore {
    #[inline(never)]
    fn write_entry(&self, k: u64) -> MyMutexGuard<'_, Vec<u64>> {
        self.entries.get(&k).unwrap().lock()
    }
}

struct BTreeStore {
    entries: BTreeMap<u64, MyRwLock<Vec<u64>>>,
}

impl BTreeStore {
    #[inline(never)]
    fn write_btree(&self, k: u64) -> MyRwLockWriteGuard<'_, Vec<u64>> {
        self.entries.get(&k).unwrap().write()
    }
}

struct RawLock {
    locked: AtomicBool,
}

impl RawLock {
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

struct ScopeGuard<F: FnOnce()> {
    action: Option<F>,
}

impl<F: FnOnce()> Drop for ScopeGuard<F> {
    fn drop(&mut self) {
        assert!(depth() > 0);
        (self.action.take().unwrap())();
    }
}

#[inline(never)]
fn lock_with_scope_guard<F: FnOnce()>(raw: &RawLock, action: F) -> ScopeGuard<F> {
    raw.lock();
    ScopeGuard { action: Some(action) }
}

#[inline(never)]
fn acquire_scope_guard<'a>(raw: &'a RawLock) -> ScopeGuard<impl FnOnce() + 'a> {
    lock_with_scope_guard(raw, || raw.unlock())
}

struct Inner {
    a: MyMutex<Vec<u64>>,
    b: MyMutex<u64>,
}

struct Outer {
    inner: Inner,
}

#[inline(never)]
fn nested_sibling_locks_keep_outer_guard_live(outer: &Outer) {
    let mut g_a = outer.inner.a.lock();
    assert!(depth() > 0);
    let g_b = outer.inner.b.lock();
    assert!(depth() > 0);
    drop(g_b);
    assert!(depth() > 0);
    for value in 0..32 {
        g_a.push(value);
        assert!(depth() > 0);
    }
    drop(g_a);
}

struct InternalLockDrop<'a> {
    m: &'a MyMutex<u64>,
}

impl Drop for InternalLockDrop<'_> {
    fn drop(&mut self) {
        let guard = self.m.lock();
        assert!(depth() > 0);
        drop(guard);
        assert_eq!(depth(), 0);
    }
}

#[inline(never)]
fn make_internal_lock_drop<'a>(m: &'a MyMutex<u64>, unrelated: &AtomicBool) -> InternalLockDrop<'a> {
    let _ = unrelated.compare_exchange(false, false, Ordering::Acquire, Ordering::Relaxed);
    InternalLockDrop { m }
}

fn third_party_lock_guard_behaviors() {
    let mut hash_entries = HashMap::new();
    hash_entries.insert(1, MyMutex::new(Vec::new()));
    let hash_store = HashStore { entries: hash_entries };
    {
        let mut guard = hash_store.write_entry(1);
        assert!(depth() > 0);
        for value in 0..32 {
            guard.push(value);
            assert!(depth() > 0);
        }
    }
    assert_clean();

    let mut btree_entries = BTreeMap::new();
    btree_entries.insert(2, MyRwLock::new(Vec::new()));
    let btree_store = BTreeStore { entries: btree_entries };
    {
        let mut guard = btree_store.write_btree(2);
        assert!(depth() > 0);
        for value in 0..32 {
            guard.push(value);
            assert!(depth() > 0);
        }
    }
    assert_clean();

    let raw = RawLock::new();
    {
        let _guard = acquire_scope_guard(&raw);
        assert!(depth() > 0);
        std::hint::black_box(&raw);
        assert!(depth() > 0);
    }
    assert_clean();

    let outer = Outer {
        inner: Inner { a: MyMutex::new(Vec::new()), b: MyMutex::new(4) },
    };
    nested_sibling_locks_keep_outer_guard_live(&outer);
    assert_clean();

    let mutex = MyMutex::new(19);
    let unrelated = AtomicBool::new(false);
    let resource = make_internal_lock_drop(&mutex, &unrelated);
    assert_eq!(depth(), 0);
    assert!(!check_poll_boundary_depth().1);
    std::hint::black_box(&resource);
    assert_eq!(depth(), 0);
    drop(resource);
    assert_clean();
}

#[inline(never)]
fn option_guard_flow_sensitive(m: &MyMutex<u64>) -> (usize, usize, usize) {
    let mut slot: Option<MyMutexGuard<'_, u64>> = None;
    let _ = std::hint::black_box(slot.is_none());
    let before = depth();
    slot = Some(m.lock());
    let during = depth();
    let _ = std::hint::black_box(slot.as_deref().copied());
    drop(slot);
    let after = depth();
    (before, during, after)
}

fn option_guard_stays_preemptible_before_acquire() {
    let mutex = MyMutex::new(23);
    let (before, during, after) = option_guard_flow_sensitive(&mutex);
    assert_eq!(before, 0);
    assert!(during > 0);
    assert_eq!(after, 0);
    assert_clean();
}

#[inline(never)]
fn cold_branch_tls_reuse_case(take_cold: bool) -> (u64, usize) {
    let mut sum = 0;
    if take_cold {
        let p = TLS_CELL.with(|c| c.as_ptr());
        unsafe { *p += 1; }
    } else {
        for i in 0..16 {
            assert_eq!(depth(), 0);
            sum += std::hint::black_box(i);
            assert_eq!(depth(), 0);
        }
    }
    (sum, depth())
}

fn cold_branch_tls_reuse_does_not_taint_hot_loop() {
    let (hot_sum, hot_depth) = cold_branch_tls_reuse_case(false);
    assert_eq!(hot_sum, (0u64..16).sum::<u64>());
    assert_eq!(hot_depth, 0);
    assert_clean();

    let (cold_sum, cold_depth) = cold_branch_tls_reuse_case(true);
    assert_eq!(cold_sum, 0);
    assert_eq!(cold_depth, 0);
    assert_clean();
}

struct StreamLike<'a> {
    guard: Option<MyMutexGuard<'a, u64>>,
    output_id: u64,
}

impl<'a> StreamLike<'a> {
    #[inline(never)]
    fn next_output_while_holding_and_dropping(&mut self, m: &'a MyMutex<u64>) -> u64 {
        self.guard = Some(m.lock());
        assert!(depth() > 0);
        let out = self.output_id;
        self.guard = None;
        out
    }

    #[inline(never)]
    fn next_output_while_holding(&mut self, m: &'a MyMutex<u64>) -> u64 {
        self.guard = Some(m.lock());
        self.output_id
    }
}

struct Holder<'a> {
    guard: MyMutexGuard<'a, u64>,
    label: u64,
}

#[inline(never)]
fn holder_label_after_drop(holder: Holder<'_>) -> u64 {
    let label = holder.label;
    let _ = std::hint::black_box(&holder.guard);
    drop(holder);
    label
}

fn unrelated_struct_field_read_does_not_inherit_guard() {
    let mutex = MyMutex::new(29);
    let mut stream = StreamLike { guard: None, output_id: 42 };
    let out = stream.next_output_while_holding_and_dropping(&mutex);
    assert_eq!(out, 42);
    assert_clean();

    let held_out = stream.next_output_while_holding(&mutex);
    assert_eq!(held_out, 42);
    assert!(depth() > 0);
    stream.guard = None;
    assert_clean();

    let holder = Holder { guard: mutex.lock(), label: 73 };
    assert!(depth() > 0);
    let label = holder_label_after_drop(holder);
    assert_eq!(label, 73);
    assert_clean();
}

fn main() {
    assert_clean();
    hot_path_lock_and_cold_poison_are_orthogonal();
    diagnostic_cause_ordering_stays_sound();
    dyn_stasher_escapes_remain_protected();
    ffi_struct_and_merged_outparam_paths();
    third_party_lock_guard_behaviors();
    option_guard_stays_preemptible_before_acquire();
    cold_branch_tls_reuse_does_not_taint_hot_loop();
    unrelated_struct_field_read_does_not_inherit_guard();
    assert_clean();
}
