//@ edition: 2021
//@ compile-flags: -C opt-level=3 -Z preempt-mode=async

#![crate_type = "lib"]

use std::cell::Cell;

thread_local! {
    static TLS: Cell<*mut u64> = const { Cell::new(std::ptr::null_mut()) };
}

#[inline(always)]
fn safe_add_loop(slice: &mut [u64]) {
    for value in slice {
        *value = value.wrapping_add(1);
    }
}

#[no_mangle]
pub fn deferred_caller(slice: &mut [u64]) -> usize {
    let tls_ptr = TLS.with(|cell| {
        cell.set(slice.as_mut_ptr());
        cell.get()
    });
    safe_add_loop(slice);
    // CHECK-LABEL: @deferred_caller
    // CHECK-NOT: !pcsections
    // CHECK-NOT: !rust.preempt.safepoint
    // CHECK: ret i{{[0-9]+}}
    tls_ptr as usize
}
