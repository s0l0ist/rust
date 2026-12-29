use std::fs::OpenOptions;
use std::io::Write;
use std::sync::Mutex;

use rustc_hir::def_id::DefId;
use rustc_middle::middle::preempt::{PreemptSummary, SummaryFlags};
use rustc_middle::ty::TyCtxt;
use rustc_middle::ty::print::with_no_trimmed_paths;
use rustc_session::config::PreemptDiagnostics;

use super::analysis::PreemptHazardAnalysisResult;

static REPORT_LOCK: Mutex<()> = Mutex::new(());

fn json_string(value: &str) -> String {
    let mut out = String::with_capacity(value.len() + 2);
    out.push('"');
    for ch in value.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            ch if ch <= '\u{1f}' => out.push_str(&format!("\\u{:04x}", ch as u32)),
            ch => out.push(ch),
        }
    }
    out.push('"');
    out
}

pub(crate) fn record_preempt_summary_report(
    tcx: TyCtxt<'_>,
    def_id: DefId,
    summary: PreemptSummary,
) {
    let Some(path) = tcx.sess.opts.unstable_opts.preempt_summary_report.as_ref() else {
        return;
    };
    let def_path = with_no_trimmed_paths!(tcx.def_path_str(def_id));
    let line = format!(
        "{{\"crate\":{},\"def_path\":{},\"body_effect\":{},\"return_obligation\":{},\"primary_cause\":{},\"is_runtime_internal\":{},\"is_boundary\":{},\"has_sync_acquire\":{},\"returns_unknown_raw\":{},\"unknown_raw_args_mask\":{},\"is_section_protected_leaf\":{},\"self_emits_poison\":{},\"flags\":{}}}\n",
        json_string(tcx.crate_name(def_id.krate).as_str()),
        json_string(&def_path),
        json_string(&format!("{:?}", summary.body_effect)),
        json_string(&summary.report_obligation_label()),
        json_string(summary.diagnostic_cause.label()),
        summary.is_runtime_internal(),
        summary.is_boundary(),
        summary.flags.contains(SummaryFlags::HAS_UNRELEASED_ACQUIRE),
        summary.flags.contains(SummaryFlags::RETURNS_UNKNOWN_RAW),
        summary.unknown_raw_args_mask,
        summary.is_section_protected_leaf(),
        summary.flags.contains(SummaryFlags::SELF_EMITS_POISON),
        summary.flags.bits(),
    );
    let _guard = REPORT_LOCK.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    let result = (|| {
        if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
            std::fs::create_dir_all(parent)?;
        }
        OpenOptions::new().create(true).append(true).open(path)?.write_all(line.as_bytes())
    })();
    let _ = result;
}

pub(crate) fn emit_preempt_diagnostics(
    tcx: TyCtxt<'_>,
    def_id: DefId,
    summary: PreemptSummary,
    result: &PreemptHazardAnalysisResult,
) {
    record_preempt_summary_report(tcx, def_id, summary);
    let verbosity = tcx.sess.opts.unstable_opts.preempt_diagnostics;
    if verbosity == PreemptDiagnostics::None || summary.is_preemptible() {
        return;
    }
    let mut message = format!(
        "preemption summary: body_effect={:?}; return_obligation={}; cause={}",
        summary.body_effect,
        summary.report_obligation_label(),
        summary.diagnostic_cause.label(),
    );
    if verbosity == PreemptDiagnostics::Detailed {
        let deferred = result.block_deferred_on_entry.iter().filter(|v| **v).count();
        let safe = result.safe_blocks.count();
        message.push_str(&format!("; basic_blocks: {safe} safe, {deferred} deferred"));
    }
    tcx.dcx().span_note(tcx.def_span(def_id), message);
}
