#![feature(preempt)]

#[inline(never)]
fn call_opaque_dependency() -> u64 {
    opaque_up::opaque_value()
}

fn main() {
    assert_eq!(call_opaque_dependency(), 7);
}
