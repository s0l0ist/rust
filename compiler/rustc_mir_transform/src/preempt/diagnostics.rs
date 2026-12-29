use std::fs::OpenOptions;
use std::io::Write;
use std::sync::Mutex;

use rustc_data_structures::fx::FxHashSet;
use rustc_middle::middle::preempt::{
    BodyEffect, IndirectShimDecision, PreemptSummary, SummaryFlags,
    indirect_shim_decision_for_instance, matches_preempt_trace_filter,
};
use rustc_middle::mir::Body;
use rustc_middle::ty::{Instance, TyCtxt};
use rustc_middle::ty::print::with_no_trimmed_paths;
use rustc_session::config::PreemptDiagnostics;
use rustc_span::Span;

use super::analysis::PreemptHazardAnalysisResult;

static REPORT_LOCK: Mutex<()> = Mutex::new(());
static TRACE_LOCK: Mutex<()> = Mutex::new(());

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

fn json_string_array(items: &[&str]) -> String {
    let mut out = String::from("[");
    for (idx, item) in items.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        out.push_str(&json_string(item));
    }
    out.push(']');
    out
}

fn format_span_location(tcx: TyCtxt<'_>, span: Span) -> Option<String> {
    if span.is_dummy() {
        return None;
    }
    let source_map = tcx.sess.source_map();
    let lo = span.lo();
    let hi = span.hi();
    let files = source_map.files();
    let valid = files
        .partition_point(|f| f.start_pos <= lo)
        .checked_sub(1)
        .is_some_and(|idx| files[idx].contains(lo) && files[idx].contains(hi));
    if !valid {
        return None;
    }
    let loc = source_map.lookup_char_pos(lo);
    Some(format!(
        "{}:{}:{}",
        loc.file.name.prefer_local_unconditionally(),
        loc.line,
        loc.col.0 + 1,
    ))
}

pub(crate) fn instance_matches_preempt_trace<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
) -> bool {
    let Some(filter) = tcx.sess.opts.unstable_opts.preempt_trace.as_deref() else {
        return false;
    };
    let display = with_no_trimmed_paths!(instance.to_string());
    if matches_preempt_trace_filter(filter, &display) {
        return true;
    }
    let symbol = tcx.symbol_name(instance).name;
    matches_preempt_trace_filter(filter, symbol)
}

pub(crate) fn wants_preempt_observation<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
) -> bool {
    tcx.sess.opts.unstable_opts.preempt_summary_report.is_some()
        || tcx.sess.opts.unstable_opts.preempt_diagnostics != PreemptDiagnostics::None
        || instance_matches_preempt_trace(tcx, instance)
}

fn record_preempt_summary_report<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    summary: PreemptSummary,
    result: Option<&PreemptHazardAnalysisResult>,
) {
    let Some(path) = tcx.sess.opts.unstable_opts.preempt_summary_report.as_ref() else {
        return;
    };
    let def_id = instance.def_id();
    let def_path = with_no_trimmed_paths!(tcx.def_path_str(def_id));
    let instance_name = with_no_trimmed_paths!(instance.to_string());
    let symbol = tcx.symbol_name(instance).name;
    let flag_names = summary.flags.flag_names();
    let (indirect_shim, _) = indirect_shim_decision_for_instance(tcx, instance, summary);
    let indirect_shim_label = match indirect_shim {
        IndirectShimDecision::None => "None",
        IndirectShimDecision::DeferOnly => "DeferOnly",
        IndirectShimDecision::Poison => "Poison",
    };
    let origin_span = result
        .and_then(|res| {
            res.poison_blocks
                .iter()
                .filter_map(|bb| res.block_primary_span[bb])
                .chain(res.block_primary_span.iter().copied().flatten())
                .find_map(|span| format_span_location(tcx, span))
        })
        .or_else(|| format_span_location(tcx, tcx.def_span(def_id)))
        .unwrap_or_default();
    let (safe_blocks, deferred_blocks, poison_blocks) = match result {
        Some(res) => (
            res.safe_blocks.count(),
            res.block_deferred_on_entry.iter().filter(|v| **v).count(),
            res.poison_blocks.count(),
        ),
        None => (0, 0, 0),
    };
    let line = format!(
        "{{\"crate\":{},\"def_path\":{},\"instance\":{},\"symbol\":{},\"role\":{},\"body_effect\":{},\"return_obligation\":{},\"primary_cause\":{},\"indirect_shim\":{},\"is_runtime_internal\":{},\"is_boundary\":{},\"has_sync_acquire\":{},\"returns_unknown_raw\":{},\"guard_args_mask\":{},\"tls_args_mask\":{},\"unknown_raw_args_mask\":{},\"arg_to_ret_mask\":{},\"arg_to_arg_matrix\":{},\"is_section_protected_leaf\":{},\"self_emits_poison\":{},\"flags\":{},\"flag_names\":{},\"origin_span\":{},\"safe_blocks\":{},\"deferred_blocks\":{},\"poison_blocks\":{}}}\n",
        json_string(tcx.crate_name(def_id.krate).as_str()),
        json_string(&def_path),
        json_string(&instance_name),
        json_string(symbol),
        json_string(&format!("{:?}", summary.role)),
        json_string(&format!("{:?}", summary.body_effect)),
        json_string(&summary.report_obligation_label()),
        json_string(summary.diagnostic_cause.label()),
        json_string(indirect_shim_label),
        summary.is_runtime_internal(),
        summary.is_boundary(),
        summary.flags.contains(SummaryFlags::HAS_UNRELEASED_ACQUIRE),
        summary.flags.contains(SummaryFlags::RETURNS_UNKNOWN_RAW),
        summary.guard_args_mask,
        summary.tls_args_mask,
        summary.unknown_raw_args_mask,
        summary.arg_to_ret_mask,
        summary.arg_to_arg_matrix,
        summary.is_section_protected_leaf(),
        summary.flags.contains(SummaryFlags::SELF_EMITS_POISON),
        summary.flags.bits(),
        json_string_array(&flag_names),
        json_string(&origin_span),
        safe_blocks,
        deferred_blocks,
        poison_blocks,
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

fn summary_has_interesting_contribution(summary: PreemptSummary) -> bool {
    if summary.is_runtime_internal() {
        return false;
    }
    summary.body_effect != BodyEffect::Preemptible
        || summary.flags.intersects(
            SummaryFlags::RETURNS_GUARD
                .union(SummaryFlags::RETURNS_TLS_ORIGIN)
                .union(SummaryFlags::RETURNS_THREAD_ID)
                .union(SummaryFlags::RETURNS_UNKNOWN_RAW)
                .union(SummaryFlags::RETURNS_TLS_VALUE)
                .union(SummaryFlags::SELF_EMITS_POISON)
                .union(SummaryFlags::CALLER_MUST_POISON)
                .union(SummaryFlags::HAS_UNRELEASED_ACQUIRE)
                .union(SummaryFlags::HAS_UNACQUIRED_RELEASE)
                .union(SummaryFlags::ESCAPES_ARG_TO_GLOBAL),
        )
        || summary.guard_args_mask != 0
        || summary.tls_args_mask != 0
        || summary.unknown_raw_args_mask != 0
}

fn write_callee_cascade<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    depth: usize,
    max_depth: usize,
    visited: &mut FxHashSet<Instance<'tcx>>,
    out: &mut String,
) {
    if depth >= max_depth {
        return;
    }
    let indent = "  ".repeat(depth + 2);
    let callees = tcx.preempt_direct_callees(instance);
    let mut printed = 0usize;
    for &callee in callees {
        let callee_summary = tcx.preempt_mono_summary(callee);
        if !summary_has_interesting_contribution(callee_summary) {
            continue;
        }
        if printed >= 8 {
            out.push_str(&format!("{indent}- ... ({} total direct callees)\n", callees.len()));
            break;
        }
        printed += 1;
        let callee_name = with_no_trimmed_paths!(callee.to_string());
        let flags = callee_summary.flags.flag_names().join(", ");
        let loc = format_span_location(tcx, tcx.def_span(callee.def_id()))
            .unwrap_or_else(|| "<external>".to_owned());
        out.push_str(&format!(
            "{indent}- {callee_name} [role={:?} effect={:?} flags=[{flags}] guard_args=0x{:x} tls_args=0x{:x} cause={}] ({loc})\n",
            callee_summary.role,
            callee_summary.body_effect,
            callee_summary.guard_args_mask,
            callee_summary.tls_args_mask,
            callee_summary.diagnostic_cause.label(),
        ));
        if visited.insert(callee) {
            write_callee_cascade(tcx, callee, depth + 1, max_depth, visited, out);
        }
    }
}

fn emit_preempt_trace<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    summary: PreemptSummary,
    body: Option<&Body<'tcx>>,
    result: Option<&PreemptHazardAnalysisResult>,
) {
    if !instance_matches_preempt_trace(tcx, instance) {
        return;
    }
    let instance_name = with_no_trimmed_paths!(instance.to_string());
    let symbol = tcx.symbol_name(instance).name;
    let flags = summary.flags.flag_names().join(", ");
    let (indirect_shim, output_guard_free) =
        indirect_shim_decision_for_instance(tcx, instance, summary);
    let mut out = String::new();
    out.push_str(&format!("[preempt-trace][mir] {instance_name}\n"));
    out.push_str(&format!("  symbol: {symbol}\n"));
    out.push_str(&format!(
        "  summary: role={:?} effect={:?} flags=[{flags}] guard_args=0x{:x} tls_args=0x{:x} unknown_raw_args=0x{:x} arg_to_ret=0x{:x} arg_to_arg=0x{:x} indirect_shim={indirect_shim:?}(output_guard_free={output_guard_free}) cause={}\n",
        summary.role,
        summary.body_effect,
        summary.guard_args_mask,
        summary.tls_args_mask,
        summary.unknown_raw_args_mask,
        summary.arg_to_ret_mask,
        summary.arg_to_arg_matrix,
        summary.diagnostic_cause.label(),
    ));
    if let Some(res) = result {
        let deferred = res.block_deferred_on_entry.iter().filter(|v| **v).count();
        let safe = res.safe_blocks.count();
        let poison = res.poison_blocks.count();
        out.push_str(&format!(
            "  blocks: {safe} safe, {deferred} deferred, {poison} poison (needs_indefinite_poison={})\n",
            res.needs_indefinite_poison,
        ));
        let mut deferred_lines = Vec::new();
        for (bb_idx, cause_opt) in res.block_primary_cause.iter_enumerated() {
            let Some(cause) = cause_opt else {
                continue;
            };
            let span = res.block_primary_span[bb_idx].or_else(|| {
                body.map(|b| b.basic_blocks[bb_idx].terminator.source_info.span)
            });
            let loc = span
                .and_then(|s| format_span_location(tcx, s))
                .unwrap_or_else(|| "<unknown>".to_owned());
            deferred_lines.push(format!("    - {bb_idx:?}: {} at {loc}\n", cause.label()));
            if deferred_lines.len() >= 12 {
                break;
            }
        }
        if !deferred_lines.is_empty() {
            out.push_str("  deferred_origins:\n");
            for line in deferred_lines {
                out.push_str(&line);
            }
        }
        if !res.poison_blocks.is_empty() {
            out.push_str("  poison_origins:\n");
            for bb in res.poison_blocks.iter().take(8) {
                let span = res.block_primary_span[bb].or_else(|| {
                    body.map(|b| b.basic_blocks[bb].terminator.source_info.span)
                });
                let loc = span
                    .and_then(|s| format_span_location(tcx, s))
                    .unwrap_or_else(|| "<unknown>".to_owned());
                out.push_str(&format!("    - {bb:?}: {loc}\n"));
            }
        }
    } else {
        out.push_str("  lowering: skipped (fast-path or role-exempt)\n");
    }
    let mut cascade = String::new();
    let mut visited = FxHashSet::default();
    visited.insert(instance);
    write_callee_cascade(tcx, instance, 0, 4, &mut visited, &mut cascade);
    if !cascade.is_empty() {
        out.push_str("  contributing_callees:\n");
        out.push_str(&cascade);
    }
    let _guard = TRACE_LOCK.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    eprint!("{out}");
}

fn emit_span_diagnostics<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    summary: PreemptSummary,
    result: Option<&PreemptHazardAnalysisResult>,
) {
    let verbosity = tcx.sess.opts.unstable_opts.preempt_diagnostics;
    if verbosity == PreemptDiagnostics::None || summary.is_preemptible() {
        return;
    }
    let def_id = instance.def_id();
    let mut message = format!(
        "preemption summary: body_effect={:?}; return_obligation={}; cause={}",
        summary.body_effect,
        summary.report_obligation_label(),
        summary.diagnostic_cause.label(),
    );
    if verbosity == PreemptDiagnostics::Detailed
        && let Some(result) = result
    {
        let deferred = result.block_deferred_on_entry.iter().filter(|v| **v).count();
        let safe = result.safe_blocks.count();
        message.push_str(&format!("; basic_blocks: {safe} safe, {deferred} deferred"));
    }
    tcx.dcx().span_note(tcx.def_span(def_id), message);
    if verbosity == PreemptDiagnostics::Detailed
        && let Some(result) = result
    {
        let mut emitted_spans: FxHashSet<Span> = FxHashSet::default();
        for bb in result.poison_blocks.iter() {
            if let Some(span) = result.block_primary_span[bb]
                && !span.is_dummy()
                && emitted_spans.insert(span)
            {
                tcx.dcx().span_note(span, format!("preemption poison origin ({bb:?})"));
                if emitted_spans.len() >= 4 {
                    return;
                }
            }
        }
        for (bb, cause_opt) in result.block_primary_cause.iter_enumerated() {
            let Some(cause) = cause_opt else {
                continue;
            };
            if let Some(span) = result.block_primary_span[bb]
                && !span.is_dummy()
                && emitted_spans.insert(span)
            {
                tcx.dcx().span_note(
                    span,
                    format!("preemption deferral origin ({bb:?}): {}", cause.label()),
                );
                if emitted_spans.len() >= 4 {
                    return;
                }
            }
        }
    }
}

pub(crate) fn observe_skipped_instance<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    summary: PreemptSummary,
) {
    record_preempt_summary_report(tcx, instance, summary, None);
    emit_span_diagnostics(tcx, instance, summary, None);
    emit_preempt_trace(tcx, instance, summary, None, None);
}

pub(crate) fn observe_analyzed_instance<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
    result: &PreemptHazardAnalysisResult,
) {
    record_preempt_summary_report(tcx, instance, result.summary, Some(result));
    emit_span_diagnostics(tcx, instance, result.summary, Some(result));
    emit_preempt_trace(tcx, instance, result.summary, Some(body), Some(result));
}
