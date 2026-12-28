#![feature(preempt)]

use std::cell::{Cell, UnsafeCell};

thread_local! {
    static SLOT: UnsafeCell<u64> = const { UnsafeCell::new(0) };
    static COUNTER: Cell<u64> = const { Cell::new(0) };
}

pub fn priv_compute_loop(xs: &mut [u64]) -> u64 {
    let ptr = xs.as_mut_ptr();
    let mut sum = 0u64;

    for index in 0..xs.len() {
        unsafe {
            let slot = ptr.add(index);
            *slot = (*slot).wrapping_add(index as u64 + 1);
            sum = sum.wrapping_add(*slot);
        }
    }

    sum
}

#[inline(never)]
pub fn lifetime_generic_sum(values: &[u64]) -> u64 {
    assert_eq!(std::sync::preempt::depth(), 0);
    values.iter().copied().sum()
}

pub fn get_tls_ptr() -> *mut u64 {
    SLOT.with(|cell| cell.get())
}

pub fn self_contained_tls_bump() -> u64 {
    COUNTER.with(|counter| {
        let next = counter.get().wrapping_add(1);
        counter.set(next);
        next
    })
}

pub fn passthrough_mut(r: &mut u64) -> &mut u64 {
    r
}

pub fn poison_escape() {
    let ptr = get_tls_ptr();
    let exposed = ptr as usize;
    let _restored = exposed as *mut u64;
}
