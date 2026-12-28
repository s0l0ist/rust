//@ edition: 2021
//@ revisions: enabled disabled
//@[enabled] compile-flags: -Z preempt-mode=sync -Z preempt-emit-causes=yes
//@[enabled] filecheck-flags: --check-prefix=ENABLED
//@[disabled] compile-flags: -Z preempt-mode=sync -Z preempt-emit-causes=no
//@[disabled] filecheck-flags: --check-prefix=DISABLED

#![crate_type = "lib"]

unsafe extern "C" {
    fn preempt_emit_causes_foreign_call();
}

#[no_mangle]
pub unsafe fn preempt_emit_causes_test() {
    // ENABLED: @__rust_preempt_cause_{{[0-9a-f]+}} = linkonce_odr hidden constant {{.*}}i32 [[SITE_ID:-[0-9]+]], i32 7, i32 24,{{.*}}section "{{(\.preempt_causes|__DATA,__preempt_cs|\.preemptc)}}"
    // ENABLED: @llvm.used = appending global {{.*}}ptr @__rust_preempt_cause_
    // ENABLED-LABEL: @preempt_emit_causes_test
    // ENABLED: call void @{{.*}}compiler_enter{{.*}}(i32 {{(noundef )?}}[[SITE_ID]])
    // DISABLED-NOT: preempt_causes
    // DISABLED-NOT: preempt_cause
    // DISABLED-LABEL: @preempt_emit_causes_test
    // DISABLED: call void @{{.*}}compiler_enter{{.*}}(i32 {{(noundef )?}}7)
    unsafe { preempt_emit_causes_foreign_call() }
}
