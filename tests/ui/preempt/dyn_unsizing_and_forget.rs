//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]

use std::any::Any;
use std::cell::RefCell;
use std::mem::{self, ManuallyDrop};
use std::sync::preempt::{check_poll_boundary_depth, clear_poison, depth};

struct TlsGuardHolder {
    _ptr: *mut u64,
}

impl Drop for TlsGuardHolder {
    fn drop(&mut self) {}
}

thread_local! {
    static TLS_CELL: RefCell<u64> = const { RefCell::new(1) };
}

#[inline(never)]
fn unsize_and_forget_dyn_guard() {
    let ptr = TLS_CELL.with(|c| c.as_ptr());
    let boxed: Box<dyn Any> = Box::new(TlsGuardHolder { _ptr: ptr });
    mem::forget(boxed);
}

#[inline(never)]
fn forget_generic_dyn<T: ?Sized>(boxed: Box<T>) {
    mem::forget(boxed);
}

#[inline(never)]
fn manually_drop_priv_vec() -> usize {
    let md = ManuallyDrop::new(vec![1_u8, 2, 3, 4]);
    let len = md.len();
    let mut md = md;
    unsafe { ManuallyDrop::drop(&mut md) };
    len
}

fn main() {
    // Plain Priv ManuallyDrop<Vec<u8>> must not poison the context.
    assert_eq!(manually_drop_priv_vec(), 4);
    assert!(!check_poll_boundary_depth().1);
    assert_eq!(depth(), 0);

    // Unsizing a hazardous guard to Box<dyn Any> and forgetting it must poison.
    unsize_and_forget_dyn_guard();
    assert!(check_poll_boundary_depth().1);
    assert!(clear_poison());
    assert!(!check_poll_boundary_depth().1);
    assert_eq!(depth(), 0);

    // Forgetting any Box<dyn Any> via a generic wrapper must conservatively poison.
    let any_box: Box<dyn Any> = Box::new(42_u64);
    forget_generic_dyn(any_box);
    assert!(check_poll_boundary_depth().1);
    assert!(clear_poison());
    assert!(!check_poll_boundary_depth().1);
    assert_eq!(depth(), 0);
}
