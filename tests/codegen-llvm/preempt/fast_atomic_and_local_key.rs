//@ edition: 2021
//@ compile-flags: -C opt-level=3 -Z preempt-mode=hybrid

#![crate_type = "lib"]

use std::cell::Cell;
use std::sync::atomic::{AtomicUsize, Ordering};

thread_local! {
    static FAST_CELL: Cell<u64> = const { Cell::new(0) };
}

// `LocalKey::try_with` for a `const !Drop` key must emit a single
// `compiler_enter_fast` / `compiler_exit` pair and inline the TLS getter
// directly (no `reify_preempt` shim and no nested deferral pairs).
//
// CHECK-LABEL: define internal {{.*}}try_with{{.*}}caller_local_key_with
// CHECK: call void @{{.*}}compiler_enter_fast{{.*}}()
// CHECK-NOT: compiler_enter_fast
// CHECK-NOT: reify_preempt
// CHECK: llvm.threadlocal.address
// CHECK: call void @{{.*}}compiler_exit{{.*}}()
// CHECK-NOT: compiler_exit
// CHECK: ret
#[no_mangle]
pub fn caller_local_key_with(delta: u64) -> u64 {
    FAST_CELL.with(|c| {
        let next = c.get().wrapping_add(delta);
        c.set(next);
        next
    })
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
// CHECK: store atomic i{{32|64}} {{.*}} release
// CHECK: ret i{{32|64}}
#[no_mangle]
pub unsafe extern "C" fn deferred_atomic_load_store(slot: *const AtomicUsize, next: usize) -> usize {
    let prev = unsafe { (*slot).load(Ordering::Relaxed) };
    unsafe { (*slot).store(next, Ordering::Release) };
    prev
}
