//@ edition: 2021
//@ compile-flags: -C opt-level=2 -Z preempt-mode=hybrid

#![crate_type = "lib"]

unsafe extern "C" {
    fn preempt_test_foreign_call(value: u64) -> u64;
}

#[no_mangle]
pub unsafe fn defer_around_foreign_call(value: u64) -> u64 {
    // CHECK-LABEL: @defer_around_foreign_call
    // CHECK-NOT: !rust.preempt.marker
    // CHECK: fence syncscope("singlethread") seq_cst
    // CHECK-NOT: !rust.preempt.marker
    // CHECK: call void asm sideeffect "", "~{memory}"()
    // CHECK-NOT: !rust.preempt.marker
    unsafe { preempt_test_foreign_call(value) }
}
