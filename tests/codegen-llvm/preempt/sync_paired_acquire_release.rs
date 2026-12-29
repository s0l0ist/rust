//@ edition: 2021
//@ compile-flags: -C opt-level=3 -Z preempt-mode=hybrid

#![crate_type = "lib"]

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc;

pub struct DisjointMetrics {
    pub started: AtomicUsize,
    pub finished: AtomicUsize,
}

// `mpmc::list::Channel::send` pairs `start_send` (acquire) with `write` (release)
// and must stay out of `__preempt_safe` with compiler deferral guards.
// CHECK-LABEL: define{{.*}}mpmc{{.*}}list{{.*}}Channel{{.*}}4send
// CHECK-NOT: section "{{.*}}preempt_safe
// CHECK: [[STATE:%.*]] = {{(tail )?}}call {{.*}}ptr @{{.*}}compiler_enter_fast{{.*}}()
// CHECK: {{(tail )?}}call void @{{.*}}compiler_exit_with{{.*}}(ptr {{.*}}[[STATE]])
// CHECK: ret
#[no_mangle]
pub fn send_on_list_channel(tx: &mpsc::Sender<u64>, value: u64) -> Result<(), mpsc::SendError<u64>> {
    tx.send(value)
}

// `Arc::is_unique` acquires `weak = usize::MAX` via CAS and releases `weak = 1`;
// it must stay out of `__preempt_safe` and wrap the critical section in deferral guards.
// CHECK-LABEL: define{{.*}}Arc{{.*}}9is_unique
// CHECK-NOT: section "{{.*}}preempt_safe
// CHECK: [[STATE:%.*]] = {{(tail )?}}call {{.*}}ptr @{{.*}}compiler_enter_fast{{.*}}()
// CHECK: {{(tail )?}}call void @{{.*}}compiler_exit_with{{.*}}(ptr {{.*}}[[STATE]])
// CHECK: ret
#[no_mangle]
pub fn probe_arc_get_mut(arc: &mut Arc<u64>) -> bool {
    Arc::get_mut(arc).is_some()
}

// Disjoint atomic fields on the same struct do not form a paired critical section.
// CHECK-LABEL: define{{.*}}@probe_disjoint_metrics(
// CHECK-NOT: compiler_enter_fast
// CHECK-NOT: compiler_exit
// CHECK-NOT: compiler_poll_point
// CHECK: ret i64
// CHECK-NOT: compiler_enter_fast
// CHECK-NOT: compiler_exit
// CHECK-NOT: compiler_poll_point
// CHECK: call void @probe_disjoint_metrics.preempt_loop
// CHECK-NOT: compiler_enter_fast
// CHECK-NOT: compiler_exit
// CHECK-NOT: compiler_poll_point
// CHECK: }
// CHECK-LABEL: define internal{{.*}}@{{.*}}preempt_loop
// CHECK-SAME: section "{{(\.psafe|.*preempt_safe)}}
// CHECK-NOT: compiler_poll_point
// CHECK: ret void
#[no_mangle]
pub fn probe_disjoint_metrics(metrics: &DisjointMetrics, count: usize) -> usize {
    metrics.started.fetch_add(1, Ordering::AcqRel);
    let mut acc = 0usize;
    for i in 0..count {
        acc = acc.wrapping_add(i);
    }
    metrics.finished.fetch_add(1, Ordering::Release);
    acc
}
