//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]

use std::cell::Cell;
use std::error::Error;
use std::marker::PhantomData;
use std::ptr::NonNull;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::preempt::{check_poll_boundary_depth, clear_poison, depth};
use std::sync::Arc;

static mut GLOBAL_BATCH: Option<Arc<Vec<u64>>> = None;
static mut GLOBAL_SCALAR: u64 = 123;

trait BatchProducer: Send {
    fn next_batch(&mut self) -> Option<Result<Arc<Vec<u64>>, Box<dyn Error + Send + Sync>>>;
}

struct StaticMutBackedStream;

#[inline(never)]
fn clone_global_batch(slot: &Option<Arc<Vec<u64>>>) -> (Option<Arc<Vec<u64>>>, usize) {
    let inside = depth();
    (slot.clone(), inside)
}

impl BatchProducer for StaticMutBackedStream {
    #[inline(never)]
    fn next_batch(&mut self) -> Option<Result<Arc<Vec<u64>>, Box<dyn Error + Send + Sync>>> {
        let (cloned, inside) = unsafe {
            let slot = &*(&raw const GLOBAL_BATCH);
            clone_global_batch(slot)
        };
        assert!(inside > 0, "reading static mut must stay deferred");
        cloned.map(Ok)
    }
}

#[inline(never)]
fn get_global_mut_ptr_unpoisoned_during_body() -> (*mut u64, bool) {
    let poisoned_before_return = check_poll_boundary_depth().1;
    (&raw mut GLOBAL_SCALAR, poisoned_before_return)
}

struct EvilSendTlsPtr(*mut u8);
unsafe impl Send for EvilSendTlsPtr {}

#[inline(never)]
fn get_evil_send_tls_ptr() -> (EvilSendTlsPtr, bool) {
    let poisoned_before_return = check_poll_boundary_depth().1;
    let ptr = TLS_VALUE.with(|c| c.as_ptr());
    (EvilSendTlsPtr(ptr), poisoned_before_return)
}

thread_local! {
    static TLS_VALUE: Cell<u8> = const { Cell::new(23) };
    static LOCAL: Cell<u8> = const { Cell::new(7) };
}

fn check_clean() {
    assert_eq!(check_poll_boundary_depth(), (0, false));
}

fn indirect_leaf() -> usize {
    depth()
}

trait ErrorSource {
    fn maybe_error(&self) -> Option<&(dyn Error + 'static)>;
}

struct NoError;

impl ErrorSource for NoError {
    fn maybe_error(&self) -> Option<&(dyn Error + 'static)> {
        None
    }
}

struct ErrorHolder<'a>(&'a dyn ErrorSource);

impl ErrorHolder<'_> {
    fn inspect(&self) {
        assert!(self.0.maybe_error().is_none());
        let call: fn() -> usize = indirect_leaf;
        assert_eq!(call(), 0);
    }
}

trait Mapper {
    fn collect_values(&self) -> usize;
    fn retain_tls_pointer(&self);
}

struct MapWork;

impl Mapper for MapWork {
    fn collect_values(&self) -> usize {
        let convert = Box::new(|value| -> Result<u64, Box<dyn Error + Send + Sync>> {
            assert_eq!(depth(), 0);
            Ok(value + 1)
        });
        let collected = [1u64, 2, 3]
            .iter()
            .copied()
            .map(|value| convert(value))
            .collect::<Result<Vec<_>, Box<dyn Error + Send + Sync>>>()
            .unwrap();
        assert_eq!(depth(), 0);
        collected.into_iter().sum::<u64>() as usize
    }

    fn retain_tls_pointer(&self) {
        let mut slot = std::ptr::null_mut();
        TLS_VALUE.with(|value| slot = value.as_ptr());
        assert!(depth() > 0);
        assert_eq!(unsafe { *slot }, 23);
        slot = std::ptr::null_mut();
        std::hint::black_box(slot);
    }
}

struct Built {
    ptr: *mut u8,
}

trait Builder {
    fn build(&mut self) -> Built;
}

struct SentinelBuilder {
    ptr: *mut u8,
}

impl Builder for SentinelBuilder {
    fn build(&mut self) -> Built {
        let output = &mut self.ptr;
        unsafe {
            *output = NonNull::new_unchecked(64usize as *mut u8).as_ptr();
        }
        assert_eq!(depth(), 0);
        Built { ptr: self.ptr }
    }
}

struct SpinMutex {
    locked: AtomicBool,
}

struct SpinGuard<'a>(&'a SpinMutex);

impl SpinMutex {
    #[inline(never)]
    fn lock(&self) -> SpinGuard<'_> {
        while self.locked.swap(true, Ordering::Acquire) {}
        SpinGuard(self)
    }
}

impl Drop for SpinGuard<'_> {
    #[inline(never)]
    fn drop(&mut self) {
        self.0.locked.store(false, Ordering::Release);
    }
}

struct BytesLike(NonNull<u8>);

struct Allocated {
    bytes: Arc<BytesLike>,
}

trait Allocate {
    fn allocate(&self) -> Allocated;
}

struct LockingAllocator(SpinMutex);

impl Allocate for LockingAllocator {
    fn allocate(&self) -> Allocated {
        let guard = self.0.lock();
        assert!(depth() > 0);
        let bytes = Arc::new(BytesLike(NonNull::dangling()));
        drop(guard);
        assert_eq!(depth(), 0);
        Allocated { bytes }
    }
}

trait NestedCall {
    fn call(&self);
}

struct Nested;

impl NestedCall for Nested {
    fn call(&self) {
        assert_eq!(depth(), 0);
    }
}

struct RestoreOnPendingLike(Cell<Option<u8>>, PhantomData<*mut ()>);

trait AllocatorMarker: Send + Sync {}

struct Marker;

impl AllocatorMarker for Marker {}

#[allow(dead_code)]
struct AllocatorHolder(Arc<dyn AllocatorMarker + Send + Sync>);

#[inline(never)]
fn bump_raw_ptr_and_depth(ptr: *mut u64) -> usize {
    unsafe {
        *ptr = (*ptr).wrapping_add(1);
    }
    depth()
}

fn main() {
    check_clean();

    let source: Box<dyn ErrorSource> = Box::new(NoError);
    ErrorHolder(&*source).inspect();
    check_clean();

    let mapper: Box<dyn Mapper> = Box::new(MapWork);
    assert_eq!(mapper.collect_values(), 9);
    check_clean();
    mapper.retain_tls_pointer();
    check_clean();

    let mut builder: Box<dyn Builder> = Box::new(SentinelBuilder {
        ptr: std::ptr::null_mut(),
    });
    let built = builder.build();
    assert_eq!(built.ptr as usize, 64);
    check_clean();

    let allocator: Box<dyn Allocate> = Box::new(LockingAllocator(SpinMutex {
        locked: AtomicBool::new(false),
    }));
    let allocated = allocator.allocate();
    assert_eq!(allocated.bytes.0, NonNull::dangling());
    check_clean();

    let nested: Box<dyn NestedCall> = Box::new(Nested);
    let held = LOCAL.with(|local| RestoreOnPendingLike(Cell::new(Some(local.get())), PhantomData));
    nested.call();
    assert_eq!(held.0.get(), Some(7));
    assert_eq!(depth(), 0);
    check_clean();

    let erased: Arc<dyn AllocatorMarker + Send + Sync> = Arc::new(Marker);
    std::mem::forget(AllocatorHolder(erased));
    check_clean();

    // Cloning an owned Send + PreemptGuardFree value from `static mut` inside a dyn
    // Stream-like vtable defers the `static mut` read itself and keeps the caller clean.
    unsafe {
        GLOBAL_BATCH = Some(Arc::new(vec![10, 20, 30]));
    }
    let mut stream: Box<dyn BatchProducer> = Box::new(StaticMutBackedStream);
    let batch = stream.next_batch().unwrap().unwrap();
    assert_eq!(batch.len(), 3);
    assert_eq!(depth(), 0);
    check_clean();
    drop(batch);
    check_clean();

    // Returning a `!Send` raw pointer to `static mut` through an indirect call
    // avoids poisoning the task; instead, the caller treats the returned raw
    // pointer as `UnknownRaw` and defers when dereferencing it.
    let get_raw: fn() -> (*mut u64, bool) = get_global_mut_ptr_unpoisoned_during_body;
    let (raw_ptr, poisoned_inside) = get_raw();
    assert!(!raw_ptr.is_null());
    assert!(!poisoned_inside);
    check_clean();
    let deref_depth = bump_raw_ptr_and_depth(raw_ptr);
    assert!(deref_depth > 0);
    check_clean();

    // Returning a `Send` struct wrapping a TLS pointer keeps the target body
    // unpoisoned and poisons on Return via `ReturnObligation::TiedToReturn`.
    let get_tls: fn() -> (EvilSendTlsPtr, bool) = get_evil_send_tls_ptr;
    let (evil, tls_poisoned_inside) = get_tls();
    assert!(!evil.0.is_null());
    assert!(!tls_poisoned_inside);
    assert!(check_poll_boundary_depth().1);
    assert!(clear_poison());
    check_clean();
}
