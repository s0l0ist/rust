#![feature(preempt, preempt_uninstrumented)]
#![crate_type = "lib"]

use std::cell::Cell;
use std::mem;
use std::sync::atomic::{AtomicU64, Ordering};

thread_local! {
    static TRACE_TLS: Cell<u64> = const { Cell::new(7) };
}

static COUNTER: AtomicU64 = AtomicU64::new(0);
static mut RAW_WORD: u64 = 1;

unsafe extern "C" {
    fn trace_ffi_hook(v: u64) -> u64;
}

#[inline(never)]
fn poison_leaf() {
    let ptr = TRACE_TLS.with(|c| c.as_ptr());
    mem::forget(std::sync::preempt::DeferGuard::new());
    let _ = std::hint::black_box(ptr);
}

#[inline(never)]
fn poison_mid(trigger: bool) {
    if trigger {
        poison_leaf();
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn trace_poison_cascade(trigger: bool) {
    poison_mid(trigger);
}

pub struct EvilSendTlsPtr(*mut u64);
unsafe impl Send for EvilSendTlsPtr {}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn trace_evil_send_tls_ptr() -> EvilSendTlsPtr {
    EvilSendTlsPtr(TRACE_TLS.with(|c| c.as_ptr()))
}

#[unsafe(no_mangle)]
pub fn trace_make_indirect_poison_fn() -> fn() -> EvilSendTlsPtr {
    trace_evil_send_tls_ptr
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn trace_section_leaf(delta: u64) -> u64 {
    let prev = COUNTER.fetch_add(delta, Ordering::Relaxed);
    unsafe {
        let p = std::ptr::addr_of_mut!(RAW_WORD);
        *p = (*p).wrapping_add(prev);
    }
    prev
}

#[preempt_uninstrumented(trampoline)]
#[inline(never)]
pub fn trace_trampoline<R>(f: impl FnOnce() -> R) -> R {
    f()
}

#[unsafe(no_mangle)]
pub fn trace_use_trampoline(x: u64) -> u64 {
    trace_trampoline(|| x.wrapping_add(1))
}

#[unsafe(no_mangle)]
pub fn trace_mixed_outlined_loop(input: u64, rounds: u64, cold: bool) -> u64 {
    if cold {
        let v = TRACE_TLS.with(Cell::get);
        std::hint::black_box(unsafe { trace_ffi_hook(v) });
    }
    let mut acc = input;
    for i in 0..rounds {
        acc = acc.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(i | 1);
    }
    acc
}

#[unsafe(no_mangle)]
pub fn trace_pure_loop(n: u64) -> u64 {
    let mut acc = 0_u64;
    for i in 0..n {
        acc = acc.wrapping_add(i);
    }
    acc
}
