//@ edition: 2021
//@ only-elf
//@ compile-flags: -C opt-level=2 -Z preempt-mode=async

#![crate_type = "lib"]

#[no_mangle]
pub fn arrow_compute(dst: &mut [f64], src: &[f64]) {
    let len = dst.len().min(src.len());
    let dst_ptr = dst.as_mut_ptr();
    let src_ptr = src.as_ptr();
    let mut i = 0;
    while i < len {
        // CHECK-LABEL: @arrow_compute
        // CHECK: load double, ptr {{.*}}!pcsections ![[PREEMPT_SECTION:[0-9]+]]
        // CHECK: store double {{.*}}!pcsections ![[PREEMPT_SECTION]]
        // CHECK: ![[PREEMPT_SECTION]] = !{!".preempt_safepoints"}
        unsafe {
            let value = src_ptr.add(i).read();
            dst_ptr.add(i).write(value * 2.0);
        }
        i += 1;
    }
}
