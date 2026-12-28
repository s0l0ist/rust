//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid -C opt-level=2

#![feature(preempt)]

use std::sync::preempt::depth;

fn kernel(input: &[f64], output: &mut [f64]) -> (f64, bool) {
    assert_eq!(input.len(), output.len());

    let input_ptr = input.as_ptr();
    let output_ptr = output.as_mut_ptr();
    let mut total = 0.0;
    let mut deferred_in_loop = false;

    for index in 0..input.len() {
        deferred_in_loop |= depth() != 0;
        unsafe {
            let value = *input_ptr.add(index);
            let transformed = value * 2.0 + index as f64;
            *output_ptr.add(index) = transformed;
            total += transformed;
        }
    }

    (total, deferred_in_loop)
}

fn main() {
    let input = [1.0, 2.0, 3.0, 4.0];
    let mut output = [0.0; 4];
    let (total, deferred_in_loop) = kernel(&input, &mut output);

    assert_eq!(output, [2.0, 5.0, 8.0, 11.0]);
    assert_eq!(total, 26.0);
    assert!(!deferred_in_loop);
    assert_eq!(depth(), 0);
}
