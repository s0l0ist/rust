//@ needs-unwind

//! Verifies zero-observer-effect diagnostics/reporting/tracing, upgraded
//! `-Zpreempt-summary-report` JSONL schema, and 3-stage `-Zpreempt-trace`
//! output (`[mir]`, `[shim]`, `[llvm]`).

use run_make_support::{assert_contains, rfs, rustc, serde_json};

fn main() {
    // 1. Baseline optimized hybrid LLVM IR with zero diagnostics/tracing enabled.
    rustc()
        .edition("2024")
        .input("cases.rs")
        .crate_type("lib")
        .arg("-Copt-level=2")
        .arg("-Zpreempt-mode=hybrid")
        .emit("llvm-ir")
        .output("baseline.ll")
        .run();
    let baseline_ir = rfs::read_to_string("baseline.ll");

    // 2. Compile with ALL observability flags enabled simultaneously and verify
    //    ZERO observer effect (byte-identical LLVM IR).
    let observed = rustc()
        .edition("2024")
        .input("cases.rs")
        .crate_type("lib")
        .arg("-Copt-level=2")
        .arg("-Zpreempt-mode=hybrid")
        .arg("-Zpreempt-diagnostics=detailed")
        .arg("-Zpreempt-summary-report=report.jsonl")
        .arg("-Zpreempt-trace=trace_poison_cascade,trace_evil_send_tls_ptr,trace_section_leaf,trace_trampoline,trace_mixed_outlined_loop,trace_pure_loop")
        .emit("llvm-ir")
        .output("observed.ll")
        .run();
    let observed_ir = rfs::read_to_string("observed.ll");
    assert_eq!(
        baseline_ir, observed_ir,
        "enabling diagnostics, summary report, and trace must not change generated LLVM IR"
    );

    let stderr = observed.stderr_utf8();

    // 3. Detailed span diagnostics point at local deferral/poison origin spans.
    assert_contains(&stderr, "preemption summary:");
    assert_contains(&stderr, "preemption poison origin");
    assert_contains(&stderr, "preemption deferral origin");

    // 4. MIR trace shows causal cascade (`trace_poison_cascade -> poison_mid -> poison_leaf`),
    //    role/flags/indirect_shim, and skipped fast-path/role-exempt functions.
    assert_contains(&stderr, "[preempt-trace][mir] trace_poison_cascade");
    assert_contains(&stderr, "poison_mid");
    assert_contains(&stderr, "poison_leaf");
    assert_contains(&stderr, "SELF_EMITS_POISON");
    assert_contains(&stderr, "[preempt-trace][mir] trace_section_leaf");
    assert_contains(&stderr, "role=SectionLeaf");
    assert_contains(&stderr, "[preempt-trace][mir] trace_trampoline");
    assert_contains(&stderr, "role=BoundaryTrampoline");

    // 5. Indirect shim trace reports `Poison` decision for `trace_evil_send_tls_ptr`.
    assert_contains(&stderr, "[preempt-trace][shim] trace_evil_send_tls_ptr");
    assert_contains(&stderr, "decision=Poison");

    // 6. LLVM PassWrapper trace reports SectionLeaf noinline, safe-loop outlining,
    //    and sanitized safe-section placement.
    assert_contains(&stderr, "[preempt-trace][llvm] pre-opt section-leaf noinline on trace_section_leaf");
    assert_contains(&stderr, "[preempt-trace][llvm] outline-safe-loop extracted trace_mixed_outlined_loop");
    assert_contains(&stderr, "[preempt-trace][llvm] sanitize kept safe trace_pure_loop");

    // 7. Summary report JSONL includes monomorphized `instance`, `symbol`, `role`,
    //    decoded `flag_names`, `indirect_shim`, `origin_span`, and covers SectionLeaf
    //    plus BoundaryTrampoline functions.
    let report = rfs::read_to_string("report.jsonl");
    let mut saw_section_leaf = false;
    let mut saw_trampoline = false;
    let mut saw_evil_shim = false;
    let mut saw_reify_shim = false;
    for line in report.lines() {
        let row: serde_json::Value =
            serde_json::from_str(line).expect("summary report line must be valid JSON");
        assert!(row.get("instance").and_then(|v| v.as_str()).is_some());
        assert!(row.get("symbol").and_then(|v| v.as_str()).is_some());
        assert!(row.get("role").and_then(|v| v.as_str()).is_some());
        assert!(row.get("flag_names").and_then(|v| v.as_array()).is_some());
        assert!(row.get("indirect_shim").and_then(|v| v.as_str()).is_some());
        assert!(row.get("guard_args_mask").and_then(|v| v.as_u64()).is_some());
        assert!(row.get("tls_args_mask").and_then(|v| v.as_u64()).is_some());
        assert!(row.get("origin_span").and_then(|v| v.as_str()).is_some());

        let def_path = row["def_path"].as_str().unwrap_or("");
        let instance = row["instance"].as_str().unwrap_or("");
        if def_path.ends_with("trace_section_leaf") {
            assert_eq!(row["role"].as_str(), Some("SectionLeaf"));
            assert_eq!(row["is_section_protected_leaf"].as_bool(), Some(true));
            saw_section_leaf = true;
        }
        if def_path.ends_with("trace_trampoline") {
            assert_eq!(row["role"].as_str(), Some("BoundaryTrampoline"));
            assert_eq!(row["is_boundary"].as_bool(), Some(true));
            saw_trampoline = true;
        }
        if instance == "trace_evil_send_tls_ptr" {
            assert_eq!(row["indirect_shim"].as_str(), Some("Poison"));
            let flags = row["flag_names"].as_array().unwrap();
            assert!(flags.iter().any(|f| f.as_str() == Some("RETURNS_TLS_ORIGIN")));
            assert!(!row["origin_span"].as_str().unwrap().is_empty());
            saw_evil_shim = true;
        }
        if instance.contains("trace_evil_send_tls_ptr")
            && instance.contains("shim(reify-preempt-poison)")
        {
            assert_eq!(row["poison_blocks"].as_u64(), Some(1));
            saw_reify_shim = true;
        }
    }
    assert!(saw_section_leaf, "report.jsonl missing SectionLeaf entry:\n{report}");
    assert!(saw_trampoline, "report.jsonl missing BoundaryTrampoline entry:\n{report}");
    assert!(saw_evil_shim, "report.jsonl missing trace_evil_send_tls_ptr entry:\n{report}");
    assert!(saw_reify_shim, "report.jsonl missing reify-preempt-poison shim entry:\n{report}");
}
