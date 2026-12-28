//@ edition: 2021
//@ compile-flags: -C opt-level=3 -Z inline-mir=no -Z preempt-mode=hybrid

#![crate_type = "lib"]

use std::sync::atomic::{AtomicBool, Ordering};

unsafe extern "C" {
    fn external_hook();
}

// CHECK-LABEL: define{{.*}} @{{.*}}slow_compute_loop(
// CHECK-SAME: section "{{.*}}preempt_safe
#[cold]
#[inline(never)]
fn slow_compute_loop(mut value: u64) -> u64 {
    for _ in 0..4 {
        value = value.wrapping_mul(3).wrapping_add(1);
    }
    value
}

// CHECK-LABEL: define{{.*}} @{{.*}}inlineable_safe_loop(
// CHECK-SAME: section "{{.*}}preempt_safe
#[inline]
pub fn inlineable_safe_loop(mut value: u64, count: usize) -> u64 {
    let mut remaining = count;
    while remaining != 0 {
        value = value.wrapping_mul(3).wrapping_add(remaining as u64);
        value ^= value.rotate_left(7);
        value = value.wrapping_add(remaining as u64 ^ 0x9e37_79b9_7f4a_7c15);
        remaining -= 1;
    }
    value
}

#[inline(always)]
fn fast_path_wrapper(value: u64, slow: bool) -> u64 {
    if slow { slow_compute_loop(value) } else { value.wrapping_add(1) }
}

// CHECK-LABEL: define{{.*}} @deferred_atomic_bool_load(
// CHECK-NOT: section "{{.*}}preempt_safe
// CHECK-NOT: atomic_load
// CHECK: load atomic i8, ptr {{.*}} monotonic
// CHECK-NOT: atomic_load
// CHECK: ret i1
#[no_mangle]
pub fn deferred_atomic_bool_load(flag: &AtomicBool) -> bool {
    unsafe { external_hook() };
    flag.load(Ordering::Relaxed)
}

// CHECK-LABEL: define{{.*}} @deferred_fast_path_calling_noinline_slow(
// CHECK-NOT: section "{{.*}}preempt_safe
// CHECK-NOT: call {{.*}}fast_path_wrapper
// CHECK: call {{.*}}slow_compute_loop
// CHECK-NOT: call {{.*}}fast_path_wrapper
// CHECK: ret i64
#[no_mangle]
pub fn deferred_fast_path_calling_noinline_slow(value: u64, slow: bool) -> u64 {
    unsafe { external_hook() };
    fast_path_wrapper(value, slow)
}

// CHECK-LABEL: define{{.*}} @deferred_caller_keeps_safe_loop_out_of_line(
// CHECK-NOT: section "{{.*}}preempt_safe
// CHECK: call {{.*}}inlineable_safe_loop
// CHECK: ret i64
#[no_mangle]
pub fn deferred_caller_keeps_safe_loop_out_of_line(value: u64, count: usize) -> u64 {
    unsafe { external_hook() };
    inlineable_safe_loop(value, count)
}
