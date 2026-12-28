//@ edition: 2024
//@ compile-flags: -O -Zpreempt-mode=async

#![crate_type = "lib"]

use core::future::Future;
use core::num::NonZeroU64;
use core::pin::Pin;
use core::task::{Context, Poll, Waker};
use std::collections::HashMap;
use std::sync::Arc;

// CHECK-NOT: preempt_poison_current_poll
// CHECK-LABEL: @stdlib_vec_operations
#[unsafe(no_mangle)]
pub fn stdlib_vec_operations(seed: u64) -> u64 {
    let mut values = Vec::with_capacity(3);
    values.push(seed);
    values.push(seed.wrapping_add(1));
    let total = values.iter().copied().sum();
    drop(values);
    total
}

// CHECK-NOT: preempt_poison_current_poll
// CHECK-LABEL: @stdlib_box_raw_roundtrip
#[unsafe(no_mangle)]
pub fn stdlib_box_raw_roundtrip(value: u64) -> u64 {
    let raw = Box::into_raw(Box::new(value));
    unsafe { *Box::from_raw(raw) }
}

// CHECK-NOT: preempt_poison_current_poll
// CHECK-LABEL: @stdlib_arc_clone
#[unsafe(no_mangle)]
pub fn stdlib_arc_clone(value: u64) -> u64 {
    let first = Arc::new(value);
    let second = Arc::clone(&first);
    let total = *first + *second;
    drop(second);
    drop(first);
    total
}

// CHECK-NOT: preempt_poison_current_poll
// CHECK-LABEL: @stdlib_string_format
#[unsafe(no_mangle)]
pub fn stdlib_string_format(value: u64) -> usize {
    let text = String::from("value");
    format!("{text}:{value}").len()
}

// CHECK-NOT: preempt_poison_current_poll
// CHECK-LABEL: @stdlib_hash_map
#[unsafe(no_mangle)]
pub fn stdlib_hash_map(key: u64, value: u64) -> u64 {
    let mut values = HashMap::new();
    values.insert(key, value);
    values.get(&key).copied().unwrap_or_default()
}

// CHECK-NOT: preempt_poison_current_poll
// CHECK-LABEL: @stdlib_zip_option_map
#[unsafe(no_mangle)]
pub fn stdlib_zip_option_map(left: u64, right: u64) -> u64 {
    [left]
        .into_iter()
        .zip([right])
        .next()
        .map(|(left, right)| left.wrapping_add(right))
        .unwrap_or_default()
}

// CHECK-NOT: preempt_poison_current_poll
// CHECK-LABEL: @stdlib_nonzero_arithmetic
#[unsafe(no_mangle)]
pub fn stdlib_nonzero_arithmetic(value: u64) -> u64 {
    NonZeroU64::new(value.max(1)).unwrap().get().wrapping_add(1)
}

// CHECK-NOT: preempt_poison_current_poll
// CHECK-LABEL: @stdlib_pin_box_future_poll
#[inline(never)]
fn poll_boxed_future(mut future: Pin<Box<dyn Future<Output = u64>>>) -> u64 {
    let mut context = Context::from_waker(Waker::noop());
    match future.as_mut().poll(&mut context) {
        Poll::Ready(value) => value,
        Poll::Pending => 0,
    }
}

#[unsafe(no_mangle)]
pub fn stdlib_pin_box_future_poll(value: u64) -> u64 {
    let future: Pin<Box<dyn Future<Output = u64>>> = Box::pin(async move { value });
    poll_boxed_future(future)
}

// CHECK-NOT: preempt_poison_current_poll
// CHECK-LABEL: @stdlib_catch_unwind
#[unsafe(no_mangle)]
pub fn stdlib_catch_unwind(value: u64) -> u64 {
    std::panic::catch_unwind(|| value.wrapping_add(1)).unwrap_or_default()
}

fn function_pointer_target() -> u64 {
    17
}

// CHECK-NOT: preempt_poison_current_poll
// CHECK-LABEL: @stdlib_box_fn_once_call
#[unsafe(no_mangle)]
pub fn stdlib_box_fn_once_call() -> u64 {
    let f: fn() -> u64 = function_pointer_target;
    let b: Box<fn() -> u64> = Box::new(f);
    b()
}

static ONCE_LOCK_CELL: std::sync::OnceLock<u64> = std::sync::OnceLock::new();

// CHECK-NOT: preempt_poison_current_poll
// CHECK-LABEL: @stdlib_once_lock_get_or_init
#[unsafe(no_mangle)]
pub fn stdlib_once_lock_get_or_init(value: u64) -> u64 {
    *ONCE_LOCK_CELL.get_or_init(|| value)
}

// CHECK-NOT: preempt_poison_current_poll
// CHECK-LABEL: @stdlib_thread_current
#[unsafe(no_mangle)]
pub fn stdlib_thread_current() -> std::thread::Thread {
    std::thread::current()
}

// CHECK-NOT: preempt_poison_current_poll
// CHECK-LABEL: @stdlib_ptr_read_unaligned
#[unsafe(no_mangle)]
pub unsafe fn stdlib_ptr_read_unaligned(value: *const u64) -> u64 {
    unsafe { core::ptr::read_unaligned(value) }
}

// CHECK-NOT: preempt_poison_current_poll
// CHECK-LABEL: @stdlib_ptr_swap
#[unsafe(no_mangle)]
pub unsafe fn stdlib_ptr_swap(left: &mut u64, right: &mut u64) {
    unsafe { core::ptr::swap(left, right) }
}

// CHECK-NOT: preempt_poison_current_poll
// CHECK-LABEL: @stdlib_nonzero_equality
#[unsafe(no_mangle)]
pub fn stdlib_nonzero_equality(left: NonZeroU64, right: NonZeroU64) -> bool {
    left == right
}

// CHECK-NOT: preempt_poison_current_poll
// CHECK-LABEL: @stdlib_println
#[unsafe(no_mangle)]
pub fn stdlib_println(value: u64) {
    println!("v={value}");
}

// CHECK-NOT: preempt_poison_current_poll
