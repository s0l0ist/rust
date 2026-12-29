#![feature(preempt, preempt_uninstrumented)]

use std::cell::Cell;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

static VALUE: AtomicU64 = AtomicU64::new(1);
static mut MIXED_TLS_LIKE: u64 = 3;
thread_local! { static COLD_TLS: Cell<u64> = const { Cell::new(3) }; }

#[unsafe(no_mangle)]
pub extern "Rust" fn matrix_pure_compute_loop(input: u64) -> u64 {
    let mut value = input;
    for index in 0..1024 { value = value.wrapping_add(index).rotate_left(3) ^ 0x9e37; }
    value
}

#[unsafe(no_mangle)]
pub extern "Rust" fn matrix_pure_loop_with_arc_drop(input: u64) -> u64 {
    let value = Arc::new(input);
    let mut sum: u64 = 0;
    for index in 0_u64..256 { sum = sum.wrapping_add(*value + index); }
    sum
}

#[unsafe(no_mangle)]
pub extern "Rust" fn matrix_pure_unsafe_slice_loop(data: &[u64]) -> u64 {
    let mut cursor = data.as_ptr();
    let end = unsafe { cursor.add(data.len()) };
    let mut sum = 0_u64;
    while cursor != end {
        sum = sum.wrapping_add(unsafe { *cursor });
        cursor = unsafe { cursor.add(1) };
    }
    sum
}

unsafe extern "C" {
    fn matrix_codegen_ffi_hook(input: u64) -> u64;
}

#[unsafe(no_mangle)]
pub extern "Rust" fn matrix_deferred_single_token(input: &mut u64) -> u64 {
    let result = unsafe { matrix_codegen_ffi_hook(*input) };
    *input = result;
    result
}

#[unsafe(no_mangle)]
pub extern "Rust" fn matrix_non_calling_deferred_leaf(input: u64) -> u64 {
    let old = VALUE.fetch_add(input, Ordering::Relaxed);
    unsafe { let slot = std::ptr::addr_of_mut!(MIXED_TLS_LIKE); *slot = (*slot).wrapping_add(old); }
    old
}

#[unsafe(no_mangle)]
pub extern "Rust" fn matrix_mixed_cold_tls_hot_loop(input: u64, rounds: u64, cold: bool) -> u64 {
    if cold {
        let v = COLD_TLS.with(Cell::get);
        std::hint::black_box(unsafe { matrix_codegen_ffi_hook(v) });
    }
    let mut sum: u64 = input;
    for index in 0_u64..rounds {
        sum = sum.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(index | 1);
    }
    sum
}

pub trait MatrixStream {
    fn poll_batch(&mut self, cold: bool) -> std::task::Poll<Option<Result<Vec<u64>, String>>>;
}

pub struct DirtyStream(u64);

impl MatrixStream for DirtyStream {
    #[inline(never)]
    fn poll_batch(&mut self, cold: bool) -> std::task::Poll<Option<Result<Vec<u64>, String>>> {
        let value = unsafe { std::ptr::read_volatile(std::ptr::addr_of!(MIXED_TLS_LIKE)) };
        if cold {
            std::mem::forget(std::sync::preempt::DeferGuard::new());
        }
        self.0 = self.0.wrapping_add(value);
        std::task::Poll::Ready(Some(Ok(vec![self.0])))
    }
}

#[unsafe(no_mangle)]
pub fn matrix_make_stream(stream: &mut DirtyStream) -> &mut dyn MatrixStream {
    stream
}

struct ScopedExit<S, E: FnOnce(S)> {
    state: Option<(S, E)>,
}

impl<S, E: FnOnce(S)> ScopedExit<S, E> {
    #[inline(never)]
    fn finish(&mut self) {
        if let Some((state, exit)) = self.state.take() {
            exit(state);
        }
    }
}

impl<S, E: FnOnce(S)> Drop for ScopedExit<S, E> {
    fn drop(&mut self) {
        self.finish();
    }
}

#[inline(never)]
fn invoke_scoped_preemptible<R>(f: impl FnOnce() -> R) -> R {
    f()
}

#[preempt_uninstrumented(trampoline)]
#[inline(never)]
fn run_scoped_trampoline<S, R>(
    enter: impl FnOnce() -> S,
    exit: impl FnOnce(S),
    f: impl FnOnce() -> R,
) -> R {
    let state = enter();
    let mut guard = ScopedExit { state: Some((state, exit)) };
    let output = invoke_scoped_preemptible(f);
    guard.finish();
    output
}

pub struct ScopedStream(u64);

impl MatrixStream for ScopedStream {
    #[inline(never)]
    fn poll_batch(&mut self, _cold: bool) -> std::task::Poll<Option<Result<Vec<u64>, String>>> {
        let out = run_scoped_trampoline(
            || COLD_TLS.with(|cell| cell as *const Cell<u64>),
            |prev| { let _ = std::hint::black_box(prev); },
            || vec![self.0],
        );
        std::task::Poll::Ready(Some(Ok(out)))
    }
}

#[unsafe(no_mangle)]
pub fn matrix_make_scoped_stream(stream: &mut ScopedStream) -> &mut dyn MatrixStream {
    stream
}

// Identical arithmetic bodies with distinct preemption roles to verify that
// `unnamed_addr` is cleared and linker ICF cannot fold them into one section.
#[unsafe(no_mangle)]
pub extern "Rust" fn matrix_icf_safe_body(x: u64) -> u64 {
    let mut acc = x ^ 0x517cc1b727220a95;
    for i in 0_u64..128 {
        acc = acc.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(i | 1);
    }
    acc
}

#[preempt_uninstrumented]
#[unsafe(no_mangle)]
pub extern "Rust" fn matrix_icf_uninstrumented_body(x: u64) -> u64 {
    let mut acc = x ^ 0x517cc1b727220a95;
    for i in 0_u64..128 {
        acc = acc.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(i | 1);
    }
    acc
}
