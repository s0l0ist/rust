//@ edition: 2021
//@ run-pass
//@ compile-flags: -O -Zpreempt-mode=async

#![feature(preempt)]

use core::num::NonZeroU64;
use std::future::Future;
use std::pin::Pin;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::preempt::{check_poll_boundary_depth, clear_poison};
use std::sync::OnceLock;
use std::task::{Context, Poll, Waker};

static CELL: OnceLock<u64> = OnceLock::new();
static LEAKED_GUARD_CELL: OnceLock<()> = OnceLock::new();

#[inline(never)]
fn first_current_thread() {
    let thread = std::thread::current();
    drop(thread);
}

#[inline(never)]
fn repeated_current_thread() {
    let thread = std::thread::current();
    drop(thread);
}

#[inline(never)]
fn initialize_cell() -> u64 {
    *CELL.get_or_init(|| 42)
}

#[inline(never)]
fn compare_nonzero_values() -> bool {
    NonZeroU64::new(7).unwrap() == NonZeroU64::new(7).unwrap()
}

#[inline(never)]
fn read_unaligned_value() -> u64 {
    let bytes = 42u64.to_ne_bytes();
    unsafe { core::ptr::read_unaligned(bytes.as_ptr().cast::<u64>()) }
}

#[inline(never)]
fn swap_values() -> (u64, u64) {
    let mut left = 42;
    let mut right = 7;
    unsafe {
        core::ptr::swap(&mut left, &mut right);
    }
    (left, right)
}

#[inline(never)]
fn print_stdout() {
    println!("stdlib_runtime_no_poison: {}", 42u64);
}

#[inline(never)]
fn print_stderr() {
    eprintln!("stdlib_runtime_no_poison stderr: {}", 42u64);
}

#[inline(never)]
fn extend_vec_and_format() -> String {
    let mut bytes = Vec::new();
    bytes.extend_from_slice(b"hello ");
    let mut out = String::from_utf8(bytes).unwrap();
    out.push_str("world");
    format!("{out}: {}", 42u64)
}

#[inline(never)]
fn array_from_fn_and_into_iter() -> u64 {
    let arr = core::array::from_fn::<u64, 8, _>(|i| (i as u64) + 1);
    arr.into_iter().fold(0u64, |acc, v| acc + v)
}

#[inline(never)]
fn backtrace_capture_and_format() -> usize {
    let bt = std::backtrace::Backtrace::force_capture();
    bt.to_string().len()
}

#[inline(never)]
fn poll_boxed_dyn_async_block() -> u64 {
    let mut fut: Pin<Box<dyn Future<Output = u64>>> = Box::pin(async {
        let v = core::hint::black_box(42u64);
        let _ = std::thread::current();
        v
    });
    let mut cx = Context::from_waker(Waker::noop());
    match fut.as_mut().poll(&mut cx) {
        Poll::Ready(v) => v,
        Poll::Pending => panic!("expected Ready"),
    }
}

#[inline(never)]
fn atomic_acquire_load_preemptible(flag: &AtomicBool) -> (bool, (usize, bool)) {
    let loaded = flag.load(Ordering::Acquire);
    (loaded, check_poll_boundary_depth())
}

#[inline(never)]
fn leak_defer_guard_in_initializer() {
    LEAKED_GUARD_CELL.get_or_init(|| {
        core::mem::forget(core::sync::preempt::DeferGuard::new());
    });
}

fn main() {
    first_current_thread();
    assert_eq!(check_poll_boundary_depth(), (0, false));

    repeated_current_thread();
    assert_eq!(check_poll_boundary_depth(), (0, false));

    assert_eq!(initialize_cell(), 42);
    assert_eq!(check_poll_boundary_depth(), (0, false));

    assert!(compare_nonzero_values());
    assert_eq!(check_poll_boundary_depth(), (0, false));

    assert_eq!(read_unaligned_value(), 42);
    assert_eq!(check_poll_boundary_depth(), (0, false));

    assert_eq!(swap_values(), (7, 42));
    assert_eq!(check_poll_boundary_depth(), (0, false));

    print_stdout();
    assert_eq!(check_poll_boundary_depth(), (0, false));

    print_stderr();
    assert_eq!(check_poll_boundary_depth(), (0, false));

    assert_eq!(extend_vec_and_format(), "hello world: 42");
    assert_eq!(check_poll_boundary_depth(), (0, false));

    assert_eq!(array_from_fn_and_into_iter(), 36);
    assert_eq!(check_poll_boundary_depth(), (0, false));

    assert!(backtrace_capture_and_format() > 0);
    assert_eq!(check_poll_boundary_depth(), (0, false));

    assert_eq!(poll_boxed_dyn_async_block(), 42);
    assert_eq!(check_poll_boundary_depth(), (0, false));

    let flag = AtomicBool::new(true);
    assert_eq!(atomic_acquire_load_preemptible(&flag), (true, (0, false)));

    leak_defer_guard_in_initializer();
    assert!(check_poll_boundary_depth().1);
    assert!(clear_poison());
}
