//@ edition: 2021
//@ run-pass
//@ compile-flags: -Z preempt-mode=hybrid

#![feature(preempt)]

use std::cell::{Cell, UnsafeCell};
use std::marker::PhantomData;
use std::rc::Rc;
use std::sync::preempt::depth;

thread_local! {
    static CACHE_SLOT: UnsafeCell<Option<Vec<u64>>> = const { UnsafeCell::new(Some(Vec::new())) };
    static THREAD_RNG: Rc<UnsafeCell<u64>> = Rc::new(UnsafeCell::new(7));
    static PIN_COUNT: Cell<usize> = const { Cell::new(0) };
}

struct CacheGuard {
    slot: *mut Option<Vec<u64>>,
    values: Option<Vec<u64>>,
}

impl CacheGuard {
    fn acquire() -> Self {
        CACHE_SLOT.with(|slot| {
            let slot = slot.get();
            let values = unsafe { (&mut *slot).take() };
            assert!(depth() > 0);
            Self { slot, values }
        })
    }

    fn push(&mut self, value: u64) {
        assert!(depth() > 0);
        self.values.as_mut().unwrap().push(value);
    }
}

impl Drop for CacheGuard {
    fn drop(&mut self) {
        assert!(depth() > 0);
        unsafe {
            *self.slot = self.values.take();
        }
    }
}

struct PinGuard {
    counter: *mut usize,
    _not_send: PhantomData<Rc<()>>,
}

fn pin_local() -> PinGuard {
    let counter = PIN_COUNT.with(|counter| {
        let ptr = counter.as_ptr();
        unsafe {
            *ptr += 1;
        }
        assert!(depth() > 0);
        ptr
    });
    PinGuard { counter, _not_send: PhantomData }
}

impl Drop for PinGuard {
    fn drop(&mut self) {
        assert!(depth() > 0);
        unsafe {
            *self.counter -= 1;
        }
    }
}

fn main() {
    {
        let mut cache = CacheGuard::acquire();
        cache.push(11);
        cache.push(12);
        assert!(depth() > 0);
    }
    assert_eq!(CACHE_SLOT.with(|slot| unsafe { (&*slot.get()).as_ref().unwrap().len() }), 2);

    {
        let rng = THREAD_RNG.with(Rc::clone);
        assert!(depth() > 0);
        unsafe {
            *rng.get() += 3;
            assert_eq!(*rng.get(), 10);
        }
        drop(rng);
    }

    {
        let _pin = pin_local();
        assert!(depth() > 0);
        assert_eq!(PIN_COUNT.with(Cell::get), 1);
    }
    assert_eq!(PIN_COUNT.with(Cell::get), 0);
    assert_eq!(depth(), 0);
}
