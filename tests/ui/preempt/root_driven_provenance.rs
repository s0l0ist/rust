//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]
#![feature(sync_unsafe_cell)]

use std::cell::{Cell, SyncUnsafeCell};
use std::ptr::NonNull;
use std::sync::preempt::{check_poll_boundary_depth, depth};

static mut GLOBAL_MUT: u64 = 10;
static GLOBAL_CELL: SyncUnsafeCell<u64> = SyncUnsafeCell::new(20);

#[inline(never)]
unsafe fn rust_abi_private_raw_write(ptr: *mut u64, value: u64) -> usize {
    let d = depth();
    unsafe {
        *ptr = value;
    }
    d
}

#[inline(never)]
unsafe fn rust_abi_non_null_read(ptr: NonNull<u64>) -> (u64, usize) {
    let d = depth();
    (unsafe { *ptr.as_ptr() }, d)
}

#[inline(never)]
unsafe extern "C" fn extern_c_raw_write(ptr: *mut u64, value: u64) -> usize {
    let d = depth();
    unsafe {
        *ptr = value;
    }
    d
}

#[inline(never)]
fn get_global_mut_ptr() -> *mut u64 {
    &raw mut GLOBAL_MUT
}

#[inline(never)]
fn get_global_cell_ptr() -> *mut u64 {
    GLOBAL_CELL.get()
}

#[inline(never)]
fn write_global_mut_ptr_out(out: &mut *mut u64) {
    *out = &raw mut GLOBAL_MUT;
}

#[inline(never)]
fn helper_deref_u64(ptr: *mut u64, delta: u64) -> usize {
    let d = depth();
    unsafe {
        *ptr += delta;
    }
    d
}

#[inline(never)]
fn touch_global_mut_via_helper() -> (usize, usize) {
    let p = get_global_mut_ptr();
    // Holding the pointer without dereferencing keeps unrelated work preemptible.
    let before = depth();
    // Passing the tainted pointer to a helper defers the helper call.
    let inside = helper_deref_u64(p, 5);
    (before, inside)
}

#[inline(never)]
fn touch_global_cell_via_helper() -> (usize, usize) {
    let p = get_global_cell_ptr();
    let before = depth();
    let inside = helper_deref_u64(p, 7);
    (before, inside)
}

#[inline(never)]
fn touch_global_mut_via_out_param() -> (usize, usize) {
    let mut slot: *mut u64 = std::ptr::null_mut();
    write_global_mut_ptr_out(&mut slot);
    let while_live = depth();
    let inside = helper_deref_u64(slot, 1);
    (while_live, inside)
}

#[inline(never)]
fn alloc_vec_and_box_cell() -> (usize, usize) {
    let mut buf = Vec::with_capacity(64);
    buf.extend_from_slice(&[1u8, 2, 3, 4]);
    let d_vec = depth();
    let boxed = Box::new(Cell::new(buf.len() as u64));
    boxed.set(boxed.get() + 1);
    let d_box = depth();
    std::hint::black_box((buf, boxed));
    (d_vec, d_box)
}

#[inline(never)]
fn pure_simd_depth(a: [u8; 8], b: [u8; 8]) -> ([u8; 8], usize) {
    #[cfg(target_arch = "aarch64")]
    {
        use std::arch::aarch64::{int8x8_t, uint8x8_t, vand_u8, vceq_u8, vcgez_s8};
        let va: uint8x8_t = unsafe { std::mem::transmute(a) };
        let vb: uint8x8_t = unsafe { std::mem::transmute(b) };
        let vc: int8x8_t = unsafe { std::mem::transmute(a) };
        let mask = unsafe { vand_u8(vceq_u8(va, vb), vcgez_s8(vc)) };
        let d = depth();
        return (unsafe { std::mem::transmute(mask) }, d);
    }
    #[cfg(target_arch = "x86_64")]
    {
        use std::arch::x86_64::{__m128i, _mm_cmpeq_epi8};
        let mut ap = [0u8; 16];
        let mut bp = [0u8; 16];
        ap[..8].copy_from_slice(&a);
        bp[..8].copy_from_slice(&b);
        let va: __m128i = unsafe { std::mem::transmute(ap) };
        let vb: __m128i = unsafe { std::mem::transmute(bp) };
        let eq = unsafe { _mm_cmpeq_epi8(va, vb) };
        let d = depth();
        let out: [u8; 16] = unsafe { std::mem::transmute(eq) };
        let mut res = [0u8; 8];
        res.copy_from_slice(&out[..8]);
        return (res, d);
    }
    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        let _ = (a, b);
        ([0; 8], depth())
    }
}

fn main() {
    assert_eq!(check_poll_boundary_depth(), (0, false));

    // 1. Rust-ABI private raw pointers and NonNull stay preemptible.
    let mut local = 41u64;
    assert_eq!(unsafe { rust_abi_private_raw_write(&raw mut local, 42) }, 0);
    assert_eq!(unsafe { rust_abi_non_null_read(NonNull::from(&mut local)) }, (42, 0));
    assert_eq!(depth(), 0);

    // 2. Non-Rustic `extern "C"` entry point taking a raw pointer defers.
    assert!(unsafe { extern_c_raw_write(&raw mut local, 99) } > 0);
    assert_eq!(local, 99);
    assert_eq!(depth(), 0);

    // 3. `static mut` pointer returned from a helper stays preemptible while held
    //    and defers when passed/dereferenced.
    let (before_mut, inside_mut) = touch_global_mut_via_helper();
    assert_eq!(before_mut, 0);
    assert!(inside_mut > 0);
    assert_eq!(unsafe { GLOBAL_MUT }, 15);
    assert_eq!(check_poll_boundary_depth(), (0, false));

    // 4. `!Freeze` global static (`SyncUnsafeCell`) via `.get()` behaves identically.
    let (before_cell, inside_cell) = touch_global_cell_via_helper();
    assert_eq!(before_cell, 0);
    assert!(inside_cell > 0);
    assert_eq!(unsafe { *GLOBAL_CELL.get() }, 27);
    assert_eq!(check_poll_boundary_depth(), (0, false));

    // 5. Holding an out-param pointer stays clear until the helper dereferences it.
    let (before_out_param, inside_out_param) = touch_global_mut_via_out_param();
    assert_eq!(before_out_param, 0);
    assert!(inside_out_param > 0);
    assert_eq!(unsafe { GLOBAL_MUT }, 16);
    assert_eq!(check_poll_boundary_depth(), (0, false));

    // 6. Indirect fn-pointer call returning a raw pointer marks it `UnknownRaw` in the
    //    caller without poisoning, deferring cleanly when dereferenced.
    let indirect: fn() -> *mut u64 = get_global_mut_ptr;
    let p = indirect();
    assert!(!p.is_null());
    assert_eq!(check_poll_boundary_depth(), (0, false));
    let deref_depth = helper_deref_u64(p, 1);
    assert!(deref_depth > 0);
    assert_eq!(check_poll_boundary_depth(), (0, false));

    // 7. Allocator-backed `Vec` and `Box<Cell<u64>>` stay preemptible.
    assert_eq!(alloc_vec_and_box_cell(), (0, 0));
    assert_eq!(check_poll_boundary_depth(), (0, false));

    // 8. Pure register SIMD intrinsics run at depth 0.
    let (_mask, simd_d) = pure_simd_depth([1, 2, 3, 4, 5, 6, 7, 8], [1, 0, 3, 0, 5, 0, 7, 0]);
    assert_eq!(simd_d, 0);
    assert_eq!(check_poll_boundary_depth(), (0, false));
}
