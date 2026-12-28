//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]

use std::cell::{Cell, RefCell};
use std::future::Future;
use std::mem::{self, MaybeUninit};
use std::ptr::NonNull;
use std::sync::preempt::{check_poll_boundary_depth, clear_poison, depth, DeferGuard};
use std::sync::{Arc, Mutex, Weak};
use std::task::{Context, Poll, Waker};

thread_local! {
    static TLS_NUMBER: Cell<u64> = const { Cell::new(23) };
    static TLS_ARC: RefCell<Arc<u64>> = RefCell::new(Arc::new(29));
}

struct NonNullDrop(NonNull<u64>);

impl Drop for NonNullDrop {
    fn drop(&mut self) {
        unsafe { drop(Box::from_raw(self.0.as_ptr())) };
    }
}

struct GuardHolder {
    guard: Option<DeferGuard>,
}

struct EvilSendPtr(*mut u64);
unsafe impl Send for EvilSendPtr {}

fn assert_clean() {
    assert_eq!(depth(), 0);
    assert!(!check_poll_boundary_depth().1);
}

fn popped_owned_values() {
    let boxes = Mutex::new(vec![Box::new(31_u64)]);
    {
        let mut values = boxes.lock().unwrap();
        let value = values.pop().unwrap();
        mem::forget(value);
    }
    assert_clean();

    let pointer = NonNull::new(Box::into_raw(Box::new(37_u64))).unwrap();
    let wrapped = Mutex::new(vec![NonNullDrop(pointer)]);
    {
        let mut values = wrapped.lock().unwrap();
        let value = values.pop().unwrap();
        mem::forget(value);
    }
    assert_clean();
}

fn sibling_closure_fields() {
    let holder = GuardHolder { guard: Some(DeferGuard::new()) };
    let handle = Box::new(41_u64);
    let holder_ref = &holder;
    let closure = move || {
        assert!(holder_ref.guard.is_some());
        mem::forget(handle);
    };
    closure();
    assert!(depth() > 0);
    drop(holder);
    assert_clean();
}

fn tls_send_values() {
    let boxed = TLS_NUMBER.with(|cell| Box::new(cell.get()));
    assert_clean();
    assert_eq!(*boxed, 23);
    drop(boxed);
    assert_clean();

    let text = TLS_NUMBER.try_with(|cell| cell.get().to_string()).unwrap();
    assert_clean();
    assert_eq!(text, "23");
    drop(text);
    assert_clean();

    let shared = TLS_ARC.with(|cell| {
        let value = cell.borrow();
        let clone = Arc::clone(&value);
        assert!(Arc::ptr_eq(&value, &clone));
        clone
    });
    assert_clean();
    assert_eq!(*shared, 29);
    drop(shared);
    assert_clean();

    let shared = TLS_ARC
        .try_with(|cell| {
            let value = cell.borrow();
            let clone = Arc::clone(&value);
            assert!(Arc::ptr_eq(&value, &clone));
            clone
        })
        .unwrap();
    assert_clean();
    assert_eq!(*shared, 29);
    drop(shared);
    assert_clean();
}

fn weak_and_raw_arc_round_trip() {
    let shared = Arc::new(43_u64);
    let weak: Weak<u64> = Arc::downgrade(&shared);
    let upgraded = weak.upgrade().unwrap();
    let cloned = Arc::clone(&upgraded);
    let raw = Arc::into_raw(cloned);
    let recovered = unsafe { Arc::from_raw(raw) };
    assert!(Arc::ptr_eq(&upgraded, &recovered));
    drop(recovered);
    drop(upgraded);
    drop(weak);
    drop(shared);
    assert_clean();
}

async fn async_value() -> u64 {
    assert_clean();
    let v = std::future::ready(47_u64).await;
    assert_clean();
    v
}

fn poll_awaiting_future() {
    let waker = Waker::noop();
    let mut context = Context::from_waker(waker);
    let mut future = std::pin::pin!(async {
        assert_clean();
        let v = async_value().await;
        assert_clean();
        v
    });
    assert_eq!(Future::poll(future.as_mut(), &mut context), Poll::Ready(47));
    assert_clean();
}

fn raw_pointer_predicates() {
    let value = 53_u64;
    let pointer = &value as *const u64;
    assert!(!pointer.is_null());
    assert!(pointer.is_aligned());
    let null = std::ptr::null::<u64>();
    assert!(null.is_null());
    assert!(null.is_aligned());
    assert_clean();
}

#[inline(never)]
fn maybe_uninit_borrowed_dyn_closure(callback: &mut dyn FnMut()) {
    let slot = MaybeUninit::new(move || callback());
    unsafe { (slot.assume_init())() };
}

fn soundness_negative_checks() {
    let escaped = TLS_NUMBER.with(|cell| EvilSendPtr(cell.as_ptr()));
    assert!(depth() > 0);
    assert!(!escaped.0.is_null());
    drop(escaped);
    assert_clean();

    let mut ran = false;
    maybe_uninit_borrowed_dyn_closure(&mut || {
        ran = true;
    });
    assert!(ran);
    assert_clean();

    std::thread::spawn(|| {
        let mutex = Mutex::new(());
        mem::forget(mutex.lock().unwrap());
        assert!(check_poll_boundary_depth().1);
        assert!(clear_poison());
        assert!(!check_poll_boundary_depth().1);
    })
    .join()
    .unwrap();

    let boxed_dyn: Box<dyn std::any::Any> = Box::new(DeferGuard::new());
    let slot = MaybeUninit::new(boxed_dyn);
    assert!(check_poll_boundary_depth().1);
    unsafe { drop(slot.assume_init()) };
    assert!(clear_poison());
    assert_clean();
}

fn main() {
    popped_owned_values();
    sibling_closure_fields();
    tls_send_values();
    weak_and_raw_arc_round_trip();
    poll_awaiting_future();
    raw_pointer_predicates();
    soundness_negative_checks();
}
