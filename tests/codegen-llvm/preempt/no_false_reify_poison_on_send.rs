//@ edition: 2021
//@ compile-flags: -C opt-level=3 -Z preempt-mode=hybrid

#![crate_type = "lib"]

use std::sync::Arc;

static mut GLOBAL_BATCH: Option<Arc<Vec<u64>>> = None;
static mut GLOBAL_SCALAR: u64 = 0;

pub trait BatchStream: Send {
    fn poll_batch(&mut self) -> Option<Arc<Vec<u64>>>;
}

pub struct StaticBackedStream;

impl BatchStream for StaticBackedStream {
    #[inline(never)]
    fn poll_batch(&mut self) -> Option<Arc<Vec<u64>>> {
        unsafe { (*(&raw const GLOBAL_BATCH)).clone() }
    }
}

#[inline(never)]
#[no_mangle]
pub fn get_global_raw_ptr() -> *mut u64 {
    std::hint::black_box(&raw mut GLOBAL_SCALAR)
}

// Cloning an owned `Send + PreemptGuardFree` value from `static mut` inside a
// vtable method must emit zero `reify_preempt` shim for `poll_batch`.
// CHECK-NOT: define{{.*}}poll_batch{{.*}}reify_preempt
//
// Returning a `!Send` raw pointer to `static mut` via `fn()` emits a
// `reify_preempt_poison` shim that places `compiler_poison` after calling the
// self-instrumented target.
// CHECK-LABEL: define{{.*}}get_global_raw_ptr{{.*}}reify_preempt_poison
// CHECK-NOT: compiler_poison
// CHECK: call {{.*}}@get_global_raw_ptr()
// CHECK: call void @{{.*}}compiler_poison{{.*}}()
// CHECK: ret ptr
#[no_mangle]
pub fn make_stream() -> Box<dyn BatchStream> {
    Box::new(StaticBackedStream)
}

#[no_mangle]
pub fn make_raw_getter() -> fn() -> *mut u64 {
    get_global_raw_ptr
}
