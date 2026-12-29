//@ edition: 2021
//@ compile-flags: -C opt-level=2 -Z preempt-mode=async

#![crate_type = "lib"]

extern "C" {
    fn ext_hook();
}

#[no_mangle]
pub unsafe extern "C" fn raw_pointer_write(ptr: *mut u64, value: u64) {
    // CHECK-LABEL: define{{.*}} @raw_pointer_write(
    // CHECK-SAME: #[[RAW_ATTR:[0-9]+]]
    // CHECK-NOT: !pcsections
    // CHECK-NOT: !rust.preempt.safepoint
    // CHECK-NOT: section ".text.preempt_safe"
    // CHECK-NOT: section "__TEXT,__preempt_safe
    // CHECK-NOT: compiler_enter
    // CHECK-NOT: compiler_exit
    // CHECK: store i64
    // CHECK: ret void{{$}}
    unsafe { ptr.write(value) }
}

#[no_mangle]
pub unsafe extern "C" fn raw_pointer_write_with_call(ptr: *mut u64, value: u64) {
    // CHECK-LABEL: define{{.*}} @raw_pointer_write_with_call(
    // CHECK-SAME: #[[CALL_ATTR:[0-9]+]]
    // CHECK-NOT: !pcsections
    // CHECK-NOT: !rust.preempt.safepoint
    // CHECK-NOT: section ".text.preempt_safe"
    // CHECK-NOT: section "__TEXT,__preempt_safe
    // CHECK: fence syncscope("singlethread") seq_cst
    // CHECK: asm sideeffect "", "~{memory}"()
    // CHECK: ret void{{$}}
    unsafe {
        ptr.write(value);
        ext_hook();
    }
}

#[no_mangle]
pub fn pure_add(a: u64, b: u64) -> u64 {
    // CHECK-LABEL: define{{.*}} @pure_add(
    // CHECK-SAME: #[[PURE_ATTR:[0-9]+]]
    // CHECK: ret i64
    a + b
}

// CHECK-DAG: attributes #[[RAW_ATTR]] = { {{.*}}noinline{{.*}}"rust-preempt-section-leaf"
// CHECK-NOT: "rust-preempt-safe"
// CHECK-DAG: attributes #[[CALL_ATTR]] = {
// CHECK-NOT: "rust-preempt-safe"
// CHECK-DAG: attributes #[[PURE_ATTR]] = { {{.*}}"rust-preempt-safe"
