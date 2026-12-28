//@ edition: 2021
//@ needs-asm-support
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]

use std::sync::preempt::depth;

#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
extern "C" fn observe_depth_inside_naked() -> usize {
    depth()
}

#[cfg(target_arch = "aarch64")]
#[unsafe(naked)]
extern "C" fn naked_trampoline() -> usize {
    core::arch::naked_asm!(
        "b {target}",
        target = sym observe_depth_inside_naked,
    )
}

#[cfg(target_arch = "x86_64")]
#[unsafe(naked)]
extern "C" fn naked_trampoline() -> usize {
    core::arch::naked_asm!(
        "jmp {target}",
        target = sym observe_depth_inside_naked,
    )
}

#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
#[inline(never)]
fn invoke_naked() -> usize {
    naked_trampoline()
}

fn main() {
    assert_eq!(depth(), 0);
    #[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
    {
        assert!(invoke_naked() > 0);
    }
    assert_eq!(depth(), 0);
}
