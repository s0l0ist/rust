//@ edition: 2021
//@ run-pass
//@ compile-flags: -C opt-level=0 -Z preempt-mode=hybrid

#![feature(preempt)]

use std::cell::Cell;
use std::sync::preempt::depth;

thread_local! {
    static TLS_VALUE: Cell<u64> = const { Cell::new(0) };
}

#[inline(never)]
fn try_into_i64(value: usize) -> i64 {
    value.try_into().unwrap()
}

#[inline(never)]
fn option_map_pure() -> (i32, usize) {
    Some(10).map(|value| (value + 1, depth())).unwrap()
}

#[inline(never)]
fn iterator_fold_pure() -> (i32, bool) {
    (0..5).fold((0, true), |(sum, stayed_preemptible), value| {
        (sum + value, stayed_preemptible && depth() == 0)
    })
}

#[inline(never)]
fn option_map_tls_pointer() {
    let result = Some(()).map(|()| TLS_VALUE.with(|cell| cell.as_ptr()));
    assert!(depth() > 0);
    let pointer = result.unwrap();
    unsafe {
        *pointer = 12;
    }
}

struct TlsDrop(u64);

impl Drop for TlsDrop {
    fn drop(&mut self) {
        TLS_VALUE.with(|cell| {
            assert!(depth() > 0);
            cell.set(cell.get() + self.0);
        });
    }
}

#[inline(never)]
fn option_map_tls_drop() {
    let value = Some(()).map(|()| TlsDrop(1));
    drop(value);
    assert_eq!(depth(), 0);
}

fn main() {
    assert_eq!(try_into_i64(42), 42);
    assert_eq!(depth(), 0);

    assert_eq!(option_map_pure(), (11, 0));
    assert_eq!(depth(), 0);

    assert_eq!(iterator_fold_pure(), (10, true));
    assert_eq!(depth(), 0);

    option_map_tls_pointer();
    assert_eq!(depth(), 0);
    assert_eq!(TLS_VALUE.with(Cell::get), 12);

    option_map_tls_drop();
    assert_eq!(depth(), 0);
    assert_eq!(TLS_VALUE.with(Cell::get), 13);
}
