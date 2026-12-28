//@ edition: 2021
//@ compile-flags: -C opt-level=3 -Z preempt-mode=hybrid

#![crate_type = "lib"]

use std::ptr;

// CHECK-LABEL: define{{.*}} @slice_iter_zip_sum(
// CHECK-SAME: section "{{.*}}preempt_safe
// CHECK-NOT: compiler_enter
// CHECK-NOT: compiler_exit
// CHECK-NOT: fence syncscope("singlethread")
// CHECK-NOT: asm sideeffect
// CHECK: ret {{i[0-9]+}}
#[no_mangle]
pub fn slice_iter_zip_sum(a: &[u64], b: &[u64]) -> u64 {
    let len = a.iter().as_slice().len().min(b.iter().as_slice().len());
    let mut sum = 0_u64;
    for (x, y) in a.iter().zip(b.iter()).take(len) {
        sum = sum.wrapping_add(x.wrapping_add(*y));
    }
    sum
}

#[cold]
#[inline(never)]
fn reserve_for_append(dst: &mut Vec<u8>, additional: usize) {
    dst.reserve(additional);
}

// CHECK-LABEL: define{{.*}} @non_null_buffer_append(
// CHECK-SAME: section "{{.*}}preempt_safe
// CHECK-NOT: compiler_enter
// CHECK-NOT: compiler_exit
// CHECK-NOT: fence syncscope("singlethread")
// CHECK-NOT: asm sideeffect
// CHECK: ret {{i[0-9]+}}
#[no_mangle]
pub fn non_null_buffer_append(dst: &mut Vec<u8>, src: &[u8]) -> usize {
    let old_len = dst.len();
    if src.len() > dst.capacity().saturating_sub(old_len) {
        reserve_for_append(dst, src.len());
    }
    unsafe {
        ptr::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr().add(old_len), src.len());
        dst.set_len(old_len + src.len());
    }
    src.len()
}

pub struct ByteBuf {
    ptr: std::ptr::NonNull<u8>,
    len: usize,
}

// CHECK-LABEL: define{{.*}} @non_null_struct_scan(
// CHECK-SAME: section "{{.*}}preempt_safe
// CHECK-NOT: compiler_enter
// CHECK-NOT: compiler_exit
// CHECK-NOT: fence syncscope("singlethread")
// CHECK-NOT: asm sideeffect
// CHECK: ret i1
#[no_mangle]
pub fn non_null_struct_scan(buf: &ByteBuf, needle: &[u8]) -> bool {
    let bytes = unsafe { std::slice::from_raw_parts(buf.ptr.as_ptr(), buf.len) };
    needle.is_empty() || bytes.windows(needle.len()).any(|window| window == needle)
}

// CHECK-LABEL: define{{.*}} @simd_match_mask(
// CHECK-SAME: section "{{.*}}preempt_safe
// CHECK-NOT: compiler_enter
// CHECK-NOT: compiler_exit
// CHECK-NOT: fence syncscope("singlethread")
// CHECK-NOT: asm sideeffect
// CHECK: ret
#[no_mangle]
pub fn simd_match_mask(a: [u8; 8], b: [u8; 8]) -> [u8; 8] {
    #[cfg(target_arch = "aarch64")]
    {
        use std::arch::aarch64::{vand_u8, vceq_u8, vcgez_s8, int8x8_t, uint8x8_t};

        let va: uint8x8_t = unsafe { std::mem::transmute(a) };
        let vb: uint8x8_t = unsafe { std::mem::transmute(b) };
        let vc: int8x8_t = unsafe { std::mem::transmute(a) };
        let equal = unsafe { vceq_u8(va, vb) };
        let nonnegative = unsafe { vcgez_s8(vc) };
        let mask = unsafe { vand_u8(equal, nonnegative) };
        return unsafe { std::mem::transmute(mask) };
    }

    #[cfg(target_arch = "x86_64")]
    {
        use std::arch::x86_64::{
            __m128i, _mm_andnot_si128, _mm_cmpeq_epi8, _mm_cmpgt_epi8, _mm_setzero_si128,
        };

        let mut a_padded = [0_u8; 16];
        let mut b_padded = [0_u8; 16];
        a_padded[..8].copy_from_slice(&a);
        b_padded[..8].copy_from_slice(&b);
        let va: __m128i = unsafe { std::mem::transmute(a_padded) };
        let vb: __m128i = unsafe { std::mem::transmute(b_padded) };
        let mask = unsafe {
            let equal = _mm_cmpeq_epi8(va, vb);
            let negative = _mm_cmpgt_epi8(_mm_setzero_si128(), va);
            _mm_andnot_si128(negative, equal)
        };
        let padded: [u8; 16] = unsafe { std::mem::transmute(mask) };
        let mut result = [0_u8; 8];
        result.copy_from_slice(&padded[..8]);
        return result;
    }

    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
    std::array::from_fn(|index| {
        if a[index] == b[index] && (a[index] as i8) >= 0 {
            u8::MAX
        } else {
            0
        }
    })
}
