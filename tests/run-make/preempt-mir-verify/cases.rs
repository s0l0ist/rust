#![allow(dead_code)]

use std::cell::Cell;

thread_local! {
    static TLS: Cell<*mut u64> = const { Cell::new(std::ptr::null_mut()) };
}

#[inline(never)]
pub fn priv_arrow_loop(src: &[f64], dst: &mut [f64]) {
    let mut index = 0;
    while index < src.len() && index < dst.len() {
        dst[index] = src[index] + 1.0;
        index += 1;
    }
}

#[inline(never)]
pub fn tls_escaped_ptr() {
    let p = TLS.with(|cell| cell.get());
    let mut index = 0;
    while index < 4 {
        unsafe { *p += 1 };
        index += 1;
    }
}

#[inline(never)]
pub fn tls_ptr_int_escape() {
    let p = TLS.with(|cell| cell.get());
    let address = p as usize;
    let q = address as *mut u64;
    unsafe { *q += 1 };
}

#[inline(never)]
pub fn early_return_and_unwind(flag: bool) {
    let p = TLS.with(|cell| cell.get());
    unsafe {
        if !p.is_null() {
            *p = (*p).wrapping_add(1);
        }
    }
    if flag {
        return;
    }
    panic!("boom");
}

unsafe extern "C" {
    fn foreign_function();
}

#[inline(never)]
pub fn ffi_and_asm() {
    unsafe {
        foreign_function();
        #[cfg(any(
            target_arch = "x86",
            target_arch = "x86_64",
            target_arch = "arm",
            target_arch = "aarch64",
            target_arch = "riscv32",
            target_arch = "riscv64",
            target_arch = "powerpc",
            target_arch = "powerpc64",
            target_arch = "s390x",
            target_arch = "loongarch64"
        ))]
        core::arch::asm!("", options(nomem, nostack, preserves_flags));
    }
}

#[inline(never)]
pub fn mode_off_check() {}
