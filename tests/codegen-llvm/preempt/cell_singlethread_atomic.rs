//@ compile-flags: -C opt-level=3 -Z preempt-mode=hybrid
//@ only-64bit

#![crate_type = "lib"]

use std::cell::Cell;

extern "C" {
    fn ext_hook();
}

thread_local! {
    static TLS_CELL: Cell<u64> = const { Cell::new(0) };
}

#[no_mangle]
pub fn pure_scalar_add(a: u64, b: u64) -> u64 {
    // CHECK-LABEL: define{{.*}} @pure_scalar_add(
    // CHECK-SAME: #[[PURE_ATTR:[0-9]+]]
    // CHECK-NOT: preempt_compiler_enter
    // CHECK-NOT: fence syncscope("singlethread")
    // CHECK-NOT: asm sideeffect "", "~{memory}"()
    // CHECK: ret i64
    a.wrapping_add(b)
}

#[no_mangle]
pub unsafe extern "C" fn raw_cell_write(ptr: *const Cell<u64>, value: u64) {
    // CHECK-LABEL: define{{.*}} @raw_cell_write(
    // CHECK-SAME: #[[RAW_ATTR:[0-9]+]]
    // CHECK-NOT: section ".text.preempt_safe"
    // CHECK-NOT: section "__TEXT,__preempt_safe
    // CHECK-NOT: compiler_enter
    // CHECK-NOT: compiler_exit
    // CHECK: store i64
    // CHECK: ret void
    unsafe { (*ptr).set(value) };
}

#[no_mangle]
pub unsafe extern "C" fn raw_cell_write_with_call(ptr: *const Cell<u64>, value: u64) {
    // CHECK-LABEL: define{{.*}} @raw_cell_write_with_call(
    // CHECK-SAME: #[[CALL_ATTR:[0-9]+]]
    // CHECK-NOT: section ".text.preempt_safe"
    // CHECK-NOT: section "__TEXT,__preempt_safe
    // CHECK: fence syncscope("singlethread") seq_cst
    // CHECK: asm sideeffect "", "~{memory}"()
    // CHECK: ret void
    unsafe {
        (*ptr).set(value);
        ext_hook();
    }
}

// CHECK-DAG: attributes #[[PURE_ATTR]] = { {{.*}}"rust-preempt-safe"
// CHECK-DAG: attributes #[[RAW_ATTR]] = { {{.*}}noinline{{.*}}"rust-preempt-section-leaf"
// CHECK-DAG: attributes #[[CALL_ATTR]] = {
