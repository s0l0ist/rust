//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]

use std::cell::Cell;
use std::future::Future;
use std::panic::catch_unwind;
use std::pin::Pin;
use std::sync::preempt::{check_poll_boundary_depth, depth};
use std::task::{Context, Poll, Waker};

thread_local! {
    static TLS_CELL: Cell<u64> = const { Cell::new(77) };
}

#[inline(never)]
fn test_catch_unwind_preemptible() -> usize {
    let res = catch_unwind(|| {
        assert_eq!(depth(), 0);
        42_usize
    });
    res.unwrap()
}

#[inline(never)]
fn test_catch_unwind_tls_ptr() -> u64 {
    let ptr = catch_unwind(|| TLS_CELL.with(|c| c.as_ptr())).unwrap();
    assert!(depth() > 0);
    unsafe { *ptr }
}

#[inline(never)]
fn test_option_map_tls_ptr() -> u64 {
    let opt = Some(1_u64).map(|_| TLS_CELL.with(|c| c.as_ptr()));
    assert!(depth() > 0);
    let ptr = opt.unwrap();
    unsafe { *ptr }
}

#[inline(never)]
fn test_pin_box_dyn_future_poll() -> usize {
    let mut fut: Pin<Box<dyn Future<Output = usize>>> = Box::pin(async {
        assert_eq!(depth(), 0);
        7_usize
    });
    let mut cx = Context::from_waker(Waker::noop());
    match fut.as_mut().poll(&mut cx) {
        Poll::Ready(v) => v,
        Poll::Pending => panic!("expected Ready"),
    }
}

fn main() {
    assert_eq!(test_catch_unwind_preemptible(), 42);
    assert_eq!(depth(), 0);
    assert!(!check_poll_boundary_depth().1);

    assert_eq!(test_catch_unwind_tls_ptr(), 77);
    assert_eq!(depth(), 0);
    assert!(!check_poll_boundary_depth().1);

    assert_eq!(test_option_map_tls_ptr(), 77);
    assert_eq!(depth(), 0);
    assert!(!check_poll_boundary_depth().1);

    assert_eq!(test_pin_box_dyn_future_poll(), 7);
    assert_eq!(depth(), 0);
    assert!(!check_poll_boundary_depth().1);
}
