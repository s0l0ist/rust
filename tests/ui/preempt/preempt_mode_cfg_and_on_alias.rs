//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=on

fn main() {
    assert!(cfg!(preempt_compiler));
    assert!(cfg!(preempt_mode = "async"));
    assert!(!cfg!(preempt_mode = "sync"));
    assert!(!cfg!(preempt_mode = "hybrid"));
}
