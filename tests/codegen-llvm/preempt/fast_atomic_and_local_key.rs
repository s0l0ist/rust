//@ edition: 2021
//@ compile-flags: -C opt-level=3 -Z preempt-mode=hybrid

#![crate_type = "lib"]

use std::cell::Cell;
use std::sync::atomic::{AtomicUsize, Ordering};

thread_local! {
    static FAST_CELL: Cell<u64> = const { Cell::new(0) };
}

// `LocalKey::initialize_with` and `LocalKey::try_with` for pure leaf `const !Drop`
// accesses stay out of `__preempt_safe` and emit the TLS lookup directly without
// compiler deferral or a reify shim.
// CHECK-LABEL: define internal {{.*}}initialize_with{{.*}}3set
// CHECK-NOT: section "{{.*}}preempt_safe
// CHECK-NOT: compiler_enter_fast
// CHECK-NOT: compiler_exit
// CHECK-NOT: reify_preempt
// CHECK: llvm.threadlocal.address
// CHECK-NOT: compiler_enter_fast
// CHECK-NOT: compiler_exit
// CHECK-NOT: reify_preempt
// CHECK: ret
// CHECK-LABEL: define internal {{.*}}try_with{{.*}}caller_local_key_with0
// CHECK-NOT: section "{{.*}}preempt_safe
// CHECK-NOT: compiler_enter_fast
// CHECK-NOT: compiler_exit
// CHECK-NOT: reify_preempt
// CHECK: llvm.threadlocal.address
// CHECK-NOT: compiler_enter_fast
// CHECK-NOT: compiler_exit
// CHECK-NOT: reify_preempt
// CHECK: ret
// CHECK-LABEL: define internal {{.*}}try_with{{.*}}caller_local_key_with_non_leaf
// CHECK-COUNT-1: [[STATE:%.*]] = {{(tail )?}}call {{.*}}ptr @{{.*}}compiler_enter_fast{{.*}}()
// CHECK-NOT: compiler_enter_fast
// CHECK-COUNT-1: {{(tail )?}}call void @{{.*}}compiler_exit_with{{.*}}(ptr {{.*}}[[STATE]])
// CHECK-NOT: compiler_exit
// CHECK-NOT: reify_preempt
// CHECK: ret
// CHECK-LABEL: define internal {{.*}}try_with{{.*}}3get
// CHECK-NOT: section "{{.*}}preempt_safe
// CHECK-NOT: compiler_enter_fast
// CHECK-NOT: compiler_exit
// CHECK-NOT: reify_preempt
// CHECK: llvm.threadlocal.address
// CHECK-NOT: compiler_enter_fast
// CHECK-NOT: compiler_exit
// CHECK-NOT: reify_preempt
// CHECK: ret
#[no_mangle]
pub fn caller_local_key_get() -> u64 {
    FAST_CELL.get()
}

#[no_mangle]
pub fn caller_local_key_set(value: u64) {
    FAST_CELL.set(value);
}

#[no_mangle]
pub fn caller_local_key_with(delta: u64) -> u64 {
    FAST_CELL.with(|c| {
        let next = c.get().wrapping_add(delta);
        c.set(next);
        next
    })
}

#[no_mangle]
pub fn caller_local_key_with_non_leaf() -> u64 {
    FAST_CELL.with(|cell| opaque_helper(cell.get()))
}

#[inline(never)]
fn opaque_helper(value: u64) -> u64 {
    std::hint::black_box(value.wrapping_add(1))
}

// Deferred (`__TEXT,__text`) caller invoking `AtomicUsize::load` and `store`
// must inline them (cold panic arm ignored by `hasLoopOrNonIntrinsicCall`) and
// fold away the `Ordering` switch with zero out-of-line `atomic_load`/`atomic_store` calls.
//
// CHECK-LABEL: define{{.*}} @deferred_atomic_load_store(
// CHECK-NOT: section "{{.*}}preempt_safe
// CHECK-NOT: atomic_load
// CHECK-NOT: atomic_store
// CHECK: load atomic i{{32|64}}, ptr {{.*}} monotonic
// CHECK-NOT: atomic_load
// CHECK: store atomic i{{32|64}} {{.*}} release
// CHECK-NOT: atomic_store
// CHECK: ret i{{32|64}}
#[no_mangle]
pub unsafe extern "C" fn deferred_atomic_load_store(slot: *const AtomicUsize, next: usize) -> usize {
    let prev = unsafe { (*slot).load(Ordering::Relaxed) };
    unsafe { (*slot).store(next, Ordering::Release) };
    prev
}
