//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]

use std::cell::Cell;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::preempt::{
    DeferState, check_poll_boundary_depth, current_state, depth, enter_hard_poll,
    explicit_depth, is_hard_poll_active, set_hard_poll_active, try_enter_task_domain,
};

thread_local! {
    static TLS_MARKER: Cell<u8> = const { Cell::new(0) };
}

const POISON_BIT: usize = 1usize << (usize::BITS - 1);
const DEPTH_MASK: usize = !POISON_BIT;

fn state() -> &'static DeferState {
    // SAFETY: `current_state` returns the calling thread's live state.
    unsafe { &*current_state() }
}

fn task_domain_restores_on_return_and_unwind() {
    {
        let _hard_poll = enter_hard_poll();
        TLS_MARKER.with(|marker| {
            marker.set(marker.get().wrapping_add(1));
            let state = state();
            let saved = state.load_raw_depth();
            assert_ne!(saved & DEPTH_MASK, 0);
            state.store_raw_depth(saved | POISON_BIT);
            {
                let _domain = try_enter_task_domain().unwrap();
                assert_eq!(state.load_raw_depth(), POISON_BIT);
                assert!(state.is_hard_poll_active());
                state.store_raw_depth(0);
            }
            assert_eq!(state.load_raw_depth(), saved | POISON_BIT);

            let saved_count = Cell::new(0);
            assert!(catch_unwind(AssertUnwindSafe(|| {
                let saved = state.load_raw_depth();
                saved_count.set(saved & DEPTH_MASK);
                state.store_raw_depth(saved | POISON_BIT);
                let _domain = try_enter_task_domain().unwrap();
                assert_eq!(state.load_raw_depth(), POISON_BIT);
                state.store_raw_depth(0);
                panic!("unwind through task domain");
            })).is_err());
            assert_eq!(state.load_raw_depth() & DEPTH_MASK, saved_count.get());
            assert_ne!(state.load_raw_depth() & POISON_BIT, 0);
            assert!(state.is_hard_poll_active());
            assert!(check_poll_boundary_depth().1);
            assert!(std::sync::preempt::clear_poison());
        });
    }
    assert!(!is_hard_poll_active());
    assert_eq!(depth(), 0);
}

fn task_domain_entry_gates() {
    assert!(!is_hard_poll_active());
    assert!(try_enter_task_domain().is_none());
    let _hard_poll = enter_hard_poll();
    assert!(is_hard_poll_active());
    {
        let _defer = std::sync::preempt::defer();
        assert_eq!(explicit_depth(), 1);
        assert!(try_enter_task_domain().is_none());
    }
    assert_eq!(explicit_depth(), 0);
    let domain = try_enter_task_domain().unwrap();
    drop(domain);
}

fn hard_poll_guard_restores_state() {
    assert!(!is_hard_poll_active());
    {
        let _outer = enter_hard_poll();
        assert!(is_hard_poll_active());
        {
            let _inner = enter_hard_poll();
            assert!(is_hard_poll_active());
        }
        assert!(is_hard_poll_active());
    }
    assert!(!is_hard_poll_active());

    let result = catch_unwind(AssertUnwindSafe(|| {
        let _guard = enter_hard_poll();
        assert!(is_hard_poll_active());
        panic!("unwind through hard poll guard");
    }));
    assert!(result.is_err());
    assert!(!is_hard_poll_active());
}

fn defer_state_methods() {
    let state = state();
    assert!(!state.is_hard_poll_active());
    assert!(!state.set_hard_poll_active(true));
    assert!(state.is_hard_poll_active());
    assert_eq!(state.swap_explicit_state(3, false), (0, true));
    assert_eq!(state.explicit_depth(), 3);
    assert!(!state.is_hard_poll_active());
    assert_eq!(state.swap_explicit_state(0, false), (3, false));
    assert!(!state.is_hard_poll_active());
    assert!(!set_hard_poll_active(true));
    assert!(set_hard_poll_active(false));
}

fn main() {
    hard_poll_guard_restores_state();
    task_domain_entry_gates();
    task_domain_restores_on_return_and_unwind();
    defer_state_methods();
}
