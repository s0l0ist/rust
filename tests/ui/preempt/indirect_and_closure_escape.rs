//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=sync

#![feature(preempt)]

use std::cell::{Cell, RefCell};
use std::ptr;
use std::sync::Mutex;
use std::sync::atomic::{AtomicPtr, Ordering};
use std::sync::preempt::{check_poll_boundary_depth, clear_poison, depth};

thread_local! {
    static TLS_CELL: Cell<u32> = const { Cell::new(7) };
    static TLS_REFCELL: RefCell<u32> = const { RefCell::new(11) };
}

static GLOBAL_PTR: AtomicPtr<u32> = AtomicPtr::new(ptr::null_mut());

#[inline(never)]
fn observe_deferred(val: u32) -> u32 {
    assert!(depth() > 0, "expected active preemption deferral");
    val.wrapping_add(1)
}

#[inline(never)]
fn test_indirect_local_store() {
    let mut slot: *mut u32 = ptr::null_mut();
    let slot_ref = &mut slot;
    *slot_ref = TLS_CELL.with(|c| c.as_ptr());
    let observed = unsafe { observe_deferred(*slot) };
    assert_eq!(observed, 8);
}

#[inline(never)]
fn test_preexisting_raw_alias() {
    let mut slot: *mut u32 = ptr::null_mut();
    let r2: *mut *mut u32 = &mut slot;
    {
        let r1: *mut *mut u32 = &mut slot;
        let p = TLS_CELL.with(|c| c.as_ptr());
        unsafe {
            *r1 = p;
        }
    }
    let observed = unsafe { observe_deferred(**r2) };
    assert_eq!(observed, 8);
}

#[inline(never)]
fn store_tls(out: &mut *mut u32) {
    *out = TLS_CELL.with(|c| c.as_ptr());
}

#[inline(never)]
fn test_tied_to_arg_helper() {
    let mut slot: *mut u32 = ptr::null_mut();
    store_tls(&mut slot);
    let observed = unsafe { observe_deferred(*slot) };
    assert_eq!(observed, 8);
}

#[inline(never)]
fn test_closure_escape_with() {
    let mut escaped: *mut u32 = ptr::null_mut();
    TLS_CELL.with(|c| {
        escaped = c.as_ptr();
    });
    let observed = unsafe { observe_deferred(*escaped) };
    assert_eq!(observed, 8);
}

#[inline(never)]
fn test_closure_escape_with_borrow_mut() {
    let mut escaped: *mut u32 = ptr::null_mut();
    TLS_REFCELL.with_borrow_mut(|v| {
        escaped = v as *mut u32;
    });
    let observed = unsafe { observe_deferred(*escaped) };
    assert_eq!(observed, 12);
}

#[inline(never)]
fn store_in_global(v: &mut u32) {
    GLOBAL_PTR.store(v as *mut u32, Ordering::Relaxed);
}

#[inline(never)]
fn test_with_borrow_mut_fn_item_global_escape() {
    TLS_REFCELL.with_borrow_mut(store_in_global);
}

#[inline(never)]
fn test_non_escaping_with() -> u32 {
    let mut sum = 0u32;
    TLS_CELL.with(|c| {
        sum += c.get();
    });
    assert_eq!(depth(), 0, "non-escaping TLS.with should release deferral");
    sum
}

#[inline(never)]
fn test_copy_nonoverlapping_tls_ptr() {
    let src = TLS_CELL.with(|c| c.as_ptr());
    let mut dst: *mut u32 = ptr::null_mut();
    unsafe {
        ptr::copy_nonoverlapping(&src as *const *mut u32, &mut dst as *mut *mut u32, 1);
    }
    let observed = unsafe { observe_deferred(*dst) };
    assert_eq!(observed, 8);
}

#[inline(never)]
fn test_mutex_lock_deferral() {
    let lock = Mutex::new(41u32);
    {
        let mut guard = lock.lock().unwrap();
        assert!(depth() > 0, "holding MutexGuard must defer preemption");
        *guard = observe_deferred(*guard);
    }
    assert_eq!(depth(), 0, "dropping MutexGuard must release deferral");
    assert_eq!(check_poll_boundary_depth(), (0, false));
    assert_eq!(*lock.lock().unwrap(), 42);
}

fn main() {
    test_indirect_local_store();
    assert_eq!(check_poll_boundary_depth(), (0, false));

    test_preexisting_raw_alias();
    assert_eq!(check_poll_boundary_depth(), (0, false));

    test_tied_to_arg_helper();
    assert_eq!(check_poll_boundary_depth(), (0, false));

    test_closure_escape_with();
    assert_eq!(check_poll_boundary_depth(), (0, false));

    test_closure_escape_with_borrow_mut();
    assert_eq!(check_poll_boundary_depth(), (0, false));

    assert_eq!(test_non_escaping_with(), 7);
    assert_eq!(check_poll_boundary_depth(), (0, false));

    test_copy_nonoverlapping_tls_ptr();
    assert_eq!(check_poll_boundary_depth(), (0, false));

    test_mutex_lock_deferral();
    assert_eq!(check_poll_boundary_depth(), (0, false));

    test_with_borrow_mut_fn_item_global_escape();
    let (d, poisoned) = check_poll_boundary_depth();
    assert_eq!(d, 0);
    assert!(poisoned, "escaping TLS ref into global via fn item must poison");
    clear_poison();
    assert_eq!(check_poll_boundary_depth(), (0, false));
}
