//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]

use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::sync::preempt::depth;

thread_local! {
    static TLS_VALUE: Cell<u64> = const { Cell::new(10) };
    static TLS_REFCELL: RefCell<u64> = const { RefCell::new(20) };
    static TLS_RC: Rc<u64> = Rc::new(30);
    static TLS_FREEZE_ID: usize = const { 7 };
}

fn pass_ref(value: &mut u64) -> &mut u64 {
    assert!(depth() > 0);
    value
}

fn use_tls_pointer() -> u64 {
    let ptr = TLS_VALUE.with(|cell| cell.as_ptr());
    let reference = unsafe { &mut *ptr };
    assert!(depth() > 0);

    let reference = pass_ref(reference);
    assert!(depth() > 0);
    *reference += 5;
    *reference
}

#[inline(never)]
fn escape_through_refcell_with_borrow() -> (usize, u64) {
    let mut slot: *const u64 = std::ptr::null();
    TLS_REFCELL.with_borrow(|v| {
        assert!(depth() > 0);
        slot = v as *const u64;
    });
    let while_live = depth();
    let val = unsafe { *slot };
    (while_live, val)
}

#[inline(never)]
fn escape_rc_through_with() -> usize {
    let cloned = TLS_RC.with(Rc::clone);
    let while_live = depth();
    std::hint::black_box(cloned);
    while_live
}

#[inline(never)]
fn freeze_unit_stays_preemptible() -> usize {
    TLS_FREEZE_ID.with(|_| ());
    depth()
}

#[inline(never)]
fn freeze_value_branch_defers() -> usize {
    let id = TLS_FREEZE_ID.with(|id| *id);
    if id == 7 {
        assert!(depth() > 0);
        1
    } else {
        2
    }
}

fn main() {
    assert_eq!(use_tls_pointer(), 15);
    assert_eq!(depth(), 0);
    assert_eq!(TLS_VALUE.with(Cell::get), 15);
    assert_eq!(TLS_VALUE.get(), 15);
    assert_eq!(TLS_VALUE.replace(18), 15);
    TLS_VALUE.update(|v| v + 2);
    assert_eq!(TLS_VALUE.take(), 20);
    TLS_VALUE.set(15);
    assert_eq!(TLS_VALUE.get(), 15);
    assert_eq!(depth(), 0);

    let (borrow_depth, borrow_val) = escape_through_refcell_with_borrow();
    assert!(borrow_depth > 0);
    assert_eq!(borrow_val, 20);
    assert_eq!(depth(), 0);

    assert!(escape_rc_through_with() > 0);
    assert_eq!(depth(), 0);

    assert_eq!(freeze_unit_stays_preemptible(), 0);
    assert_eq!(freeze_value_branch_defers(), 1);
    assert_eq!(depth(), 0);
}
