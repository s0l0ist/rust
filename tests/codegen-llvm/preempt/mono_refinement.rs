//@ edition: 2021
//@ compile-flags: -C opt-level=2 -Z preempt-mode=hybrid

#![crate_type = "lib"]

use std::cell::Cell;

thread_local! {
    static TLS_ACC: Cell<u64> = const { Cell::new(0) };
}

#[inline(never)]
fn generic_compute_ref<T: Copy>(marker: &T, values: &mut [u64]) -> u64 {
    let marker = marker as *const T;
    let _ = unsafe { *marker };
    let mut acc = 0_u64;
    for value in values {
        *value = value.wrapping_add(1);
        acc = acc.wrapping_add(*value);
    }
    acc
}

#[inline(never)]
fn generic_compute_with_callable<F: FnMut(u64) -> u64>(mut f: F, values: &mut [u64]) -> u64 {
    let mut acc = 0_u64;
    for value in values {
        let next = f(*value);
        *value = next;
        acc = acc.wrapping_add(next);
    }
    acc
}

// CHECK-LABEL: define{{.*}}FnMut{{.*}}8call_mut
// CHECK: fence syncscope("singlethread") seq_cst
// CHECK: asm sideeffect "", "~{memory}"()
// CHECK: ret i64
// CHECK-LABEL: define{{.*}}generic_compute_ref
// CHECK-SAME: #[[GEN_REF_ATTR:[0-9]+]]
// CHECK-SAME: section "{{.*}}preempt_safe
// CHECK-NOT: fence syncscope("singlethread")
// CHECK-NOT: asm sideeffect "", "~{memory}"()
// CHECK: ret i64
// CHECK-LABEL: define{{.*}}generic_compute_with_callableFKC
// CHECK-SAME: section "{{.*}}preempt_safe
// CHECK: call fastcc{{.*}}FnMut{{.*}}8call_mut
// CHECK: ret i64
// CHECK-LABEL: define{{.*}}generic_compute_with_callable{{.*}}call_callable_pure
// CHECK-SAME: section "{{.*}}preempt_safe
// CHECK-NOT: fence syncscope("singlethread")
// CHECK-NOT: asm sideeffect "", "~{memory}"()
// CHECK: ret i64
// CHECK-LABEL: define{{.*}} @call_ref_u64(
// CHECK-SAME: #[[REF_ATTR:[0-9]+]]
// CHECK-SAME: section "{{.*}}preempt_safe
// CHECK-NOT: preempt_compiler_enter
// CHECK-NOT: fence syncscope("singlethread")
// CHECK-NOT: asm sideeffect "", "~{memory}"()
// CHECK-NOT: poll_point_slow
// CHECK: ret i64
// CHECK-LABEL: define{{.*}} @call_callable_pure(
// CHECK-SAME: section "{{.*}}preempt_safe
// CHECK-NOT: fence syncscope("singlethread")
// CHECK-NOT: asm sideeffect "", "~{memory}"()
// CHECK-NOT: poll_point_slow
// CHECK: ret i64

#[no_mangle]
pub fn call_ref_u64(x: &u64, values: &mut [u64]) -> u64 {
    generic_compute_ref(x, values)
}

#[no_mangle]
pub fn call_callable_pure(values: &mut [u64]) -> u64 {
    generic_compute_with_callable(|v| v.wrapping_mul(3), values)
}

#[no_mangle]
pub fn call_callable_tls(values: &mut [u64]) -> u64 {
    generic_compute_with_callable(
        |v| {
            TLS_ACC.with(|c| {
                let next = c.get().wrapping_add(v);
                c.set(next);
                next
            })
        },
        values,
    )
}

#[no_mangle]
pub fn call_callable_extern_fn_ptr(
    f: extern "C" fn(u64) -> u64,
    values: &mut [u64],
) -> u64 {
    generic_compute_with_callable(f, values)
}

// CHECK-DAG: attributes #[[GEN_REF_ATTR]] = { {{.*}}"rust-preempt-safe"
// CHECK-DAG: attributes #[[REF_ATTR]] = { {{.*}}"rust-preempt-safe"
