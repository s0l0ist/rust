pub(crate) mod analysis;
pub(crate) mod compose;
pub(crate) mod diagnostics;
pub(crate) mod domains;
pub(crate) mod intrinsics;
pub(crate) mod lower;
pub(crate) mod obligations;
pub(crate) mod provenance;
pub(crate) mod solver;
pub(crate) mod sync_locks;
pub(crate) mod verify;


use rustc_middle::query::Providers;

pub(crate) fn provide(providers: &mut Providers) {
    providers.preempt_export_summary = solver::compute_preempt_export_summary;
    providers.preempt_mono_summary = solver::compute_preempt_mono_summary;
    providers.preempt_scc_summaries = solver::compute_preempt_scc_summaries;
    providers.preempt_direct_callees = solver::compute_preempt_direct_callees;
    providers.preempt_crate_deps = solver::compute_preempt_local_crate_deps;
    providers.preempt_def_attrs = rustc_middle::middle::preempt::compute_preempt_def_attrs;
    providers.preempt_codegen_summaries = solver::compute_preempt_codegen_summaries;
    providers.preempt_instrumented_mir = lower::preempt_instrumented_mir;
}
