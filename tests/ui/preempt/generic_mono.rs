//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]

use std::cell::Cell;
use std::ops::Add;
use std::sync::preempt::depth;

trait ReadValue {
    fn read_value(&self) -> u64;
}

impl ReadValue for u64 {
    fn read_value(&self) -> u64 {
        *self
    }
}

impl ReadValue for Cell<u64> {
    fn read_value(&self) -> u64 {
        self.get()
    }
}

fn read_ref<T: ReadValue>(value: &T) -> u64 {
    value.read_value()
}

fn sum<T>(values: &[T]) -> T
where
    T: Copy + Default + Add<Output = T>,
{
    let mut total = T::default();
    for value in values {
        total = total + *value;
    }
    total
}

fn main() {
    let frozen = 17_u64;
    let interior_mutable = Cell::new(23_u64);
    assert_eq!(read_ref(&frozen), 17);
    assert_eq!(read_ref(&interior_mutable), 23);
    assert_eq!(sum(&[1_u64, 2, 3, 4]), 10);
    assert_eq!(depth(), 0);
}
