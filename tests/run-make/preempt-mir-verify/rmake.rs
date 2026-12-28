//@ needs-unwind

use run_make_support::{
    CompletedProcess, assert_contains, assert_not_contains, rfs, rustc, serde_json,
};

fn compile(mode: &str, emit: &str, output: &str) -> CompletedProcess {
    let mut invocation = rustc();
    invocation
        .input("cases.rs")
        .crate_type("lib")
        .arg(format!("-Zpreempt-mode={mode}"))
        .emit(emit)
        .output(output);
    if mode == "sync" {
        invocation.arg("-Zpreempt-poll-budget=64");
    }
    invocation.run()
}

fn compile_with_diagnostics() -> CompletedProcess {
    rustc()
        .input("cases.rs")
        .crate_type("lib")
        .arg("-Zpreempt-mode=hybrid")
        .arg("-Zpreempt-diagnostics=detailed")
        .arg("--error-format=json")
        .emit("llvm-ir")
        .output("diagnostics.ll")
        .run()
}

fn function_ir<'a>(ir: &'a str, name: &str) -> &'a str {
    let mut offset = 0;
    let needle = format!("{name}(");
    while let Some(rel) = ir[offset..].find("define ") {
        let line_start = offset + rel;
        let line_end = ir[line_start..].find('\n').map_or(ir.len(), |i| line_start + i);
        let header = &ir[line_start..line_end];
        if header.contains(&needle) {
            let rest = &ir[line_start..];
            let end = rest.find("\n}\n").map_or(rest.len(), |idx| idx + 3);
            return &rest[..end];
        }
        offset = line_end;
    }
    panic!("missing function {name} in IR")
}

fn assert_has(ir: &str, function: &str, needle: &str) {
    let body = function_ir(ir, function);
    assert!(body.contains(needle), "{function} IR lacks {needle}:\n{body}");
}

fn assert_lacks(ir: &str, function: &str, needle: &str) {
    let body = function_ir(ir, function);
    assert!(!body.contains(needle), "{function} IR contains {needle}:\n{body}");
}

fn assert_diagnostic_causes(stderr: &str) {
    let mut summary_count = 0;
    let mut causes = String::new();
    for line in stderr.lines() {
        let Ok(diagnostic) = serde_json::from_str::<serde_json::Value>(line) else {
            continue;
        };
        let Some(message) = diagnostic.get("message").and_then(serde_json::Value::as_str) else {
            continue;
        };
        if !message.starts_with("preemption summary:") {
            continue;
        }
        summary_count += 1;
        causes.push_str(message);
        let source_excerpt = diagnostic
            .get("spans")
            .and_then(serde_json::Value::as_array)
            .into_iter()
            .flatten()
            .flat_map(|span| {
                span.get("text").and_then(serde_json::Value::as_array).into_iter().flatten()
            })
            .filter_map(|line| line.get("text").and_then(serde_json::Value::as_str))
            .collect::<String>();
        assert!(
            !source_excerpt.contains("priv_arrow_loop"),
            "preemptible priv_arrow_loop received a non-preemptible summary: {message}"
        );
    }

    assert!(summary_count > 0, "no preemption summaries in stderr:\n{stderr}");
    assert!(
        causes.contains("tls-root") || causes.contains("escaping-tls-handle"),
        "expected a TLS cause label in summaries: {causes}"
    );
    assert_contains(&causes, "indefinite-escalation");
    assert_contains(&causes, "foreign-function-call");
}

fn main() {
    // ADR-001: polymorphic MIR remains untouched by preemption instrumentation.
    let poly = compile("hybrid", "mir", "poly.mir");
    poly.assert_stderr_not_contains("error:");
    let poly_mir = rfs::read_to_string("poly.mir");
    for marker in [
        "preempt_defer_enter",
        "preempt_defer_exit",
        "preempt_defer_poison",
        "preempt_safepoint_poll",
    ] {
        assert_not_contains(&poly_mir, marker);
    }

    let sync = compile("sync", "llvm-ir", "sync.ll");
    sync.assert_stderr_not_contains("error:");
    let sync_ir = rfs::read_to_string("sync.ll");
    assert_has(&sync_ir, "priv_arrow_loop", "poll_point");
    assert_lacks(&sync_ir, "priv_arrow_loop", "asm sideeffect \"\", \"~{memory}\"");

    let async_mode = compile("async", "llvm-ir", "async.ll");
    async_mode.assert_stderr_not_contains("error:");
    let async_ir = rfs::read_to_string("async.ll");
    assert_has(&async_ir, "priv_arrow_loop", "preempt_safe");
    assert_lacks(&async_ir, "priv_arrow_loop", "asm sideeffect \"\", \"~{memory}\"");
    assert_has(&async_ir, "ffi_and_asm", "asm sideeffect \"\", \"~{memory}\"");
    assert_lacks(&async_ir, "ffi_and_asm", "preempt_safe");

    let hybrid = compile("hybrid", "llvm-ir", "hybrid.ll");
    hybrid.assert_stderr_not_contains("error:");
    let hybrid_ir = rfs::read_to_string("hybrid.ll");
    assert_has(&hybrid_ir, "tls_escaped_ptr", "asm sideeffect \"\", \"~{memory}\"");
    assert_lacks(&hybrid_ir, "tls_escaped_ptr", "poll_point");
    assert_lacks(&hybrid_ir, "tls_escaped_ptr", "compiler_poison");
    assert_lacks(&hybrid_ir, "tls_escaped_ptr", "fetch_or");
    assert_lacks(&hybrid_ir, "tls_escaped_ptr", "atomicrmw or");
    let poison_ir = function_ir(&hybrid_ir, "tls_ptr_int_escape");
    assert!(
        poison_ir.contains("compiler_poison")
            || poison_ir.contains("fetch_or")
            || poison_ir.contains("atomicrmw or"),
        "tls_ptr_int_escape IR lacks poison atomic-or:\n{poison_ir}"
    );
    assert_has(&hybrid_ir, "early_return_and_unwind", "asm sideeffect \"\", \"~{memory}\"");
    assert_lacks(&hybrid_ir, "early_return_and_unwind", "compiler_poison");
    assert_lacks(&hybrid_ir, "early_return_and_unwind", "fetch_or");
    assert_lacks(&hybrid_ir, "early_return_and_unwind", "atomicrmw or");

    let off = compile("off", "llvm-ir", "off.ll");
    off.assert_stderr_not_contains("error:");
    let off_ir = rfs::read_to_string("off.ll");
    for marker in [
        "preempt_compiler_enter",
        "preempt_compiler_exit",
        "preempt_compiler_poison",
        "preempt_compiler_poll_point",
        "preempt_safe",
    ] {
        assert_not_contains(&off_ir, marker);
    }

    let diagnostics = compile_with_diagnostics();
    diagnostics.assert_stderr_not_contains("error:");
    assert_diagnostic_causes(&diagnostics.stderr_utf8());
}
