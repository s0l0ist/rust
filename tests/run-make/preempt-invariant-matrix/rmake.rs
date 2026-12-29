//@ needs-unwind

//! Tracked combinatorial invariant matrix for deferred hard preemption.
//!
//! Covers all 25 formal invariants cataloged in
//! `compiler/rustc_mir_transform/src/preempt/INVARIANTS.md` across
//! `(hybrid, async, sync, off) x (O0, O2)` runtime checks and
//! `(hybrid, async) x O2` LLVM IR / section / vtable-shim checks.

use run_make_support::{cmd, llvm_nm, llvm_objdump, rfs, rustc};

fn extract_ir_function<'a>(ir: &'a str, symbol: &str) -> &'a str {
    let plain = format!("@{symbol}(");
    let quoted = format!("@\"{symbol}\"(");
    let mut offset = 0;
    while let Some(rel) = ir[offset..].find("define ") {
        let start = offset + rel;
        let line_end = ir[start..].find('\n').map_or(ir.len(), |i| start + i);
        let header = &ir[start..line_end];
        if header.contains(&plain) || header.contains(&quoted) {
            let rest = &ir[start..];
            let end = rest.find("\n}\n").map_or(rest.len(), |i| i + 3);
            return &rest[..end];
        }
        offset = line_end;
    }
    panic!("missing LLVM IR definition for {symbol}");
}

fn has_safe_section(header: &str) -> bool {
    header.contains("preempt_safe") || header.contains("\".psafe\"")
}

fn ir_header(func_ir: &str) -> &str {
    func_ir.lines().next().unwrap_or("")
}

fn defined_safe_symbols(ir: &str) -> Vec<&str> {
    let mut syms = Vec::new();
    for line in ir.lines() {
        if !line.starts_with("define ") || !has_safe_section(line) {
            continue;
        }
        let Some(at) = line.find('@') else {
            continue;
        };
        let rest = &line[at + 1..];
        let sym = if let Some(stripped) = rest.strip_prefix('"') {
            stripped.split('"').next()
        } else {
            rest.split('(').next()
        };
        if let Some(sym) = sym {
            syms.push(sym);
        }
    }
    syms
}

fn run_runtime_cell(mode: &str, opt: &str) -> usize {
    let bin_name = format!("matrix_runtime_{mode}_O{opt}");
    let mut build = rustc();
    build
        .edition("2024")
        .input("matrix_runtime.rs")
        .env("MATRIX_MODE", mode)
        .arg(format!("-Copt-level={opt}"))
        .arg(format!("-Zpreempt-mode={mode}"))
        .output(&bin_name);
    if mode == "sync" {
        build.arg("-Zpreempt-poll-budget=64");
    }
    build.run();

    let output = cmd(format!("./{bin_name}")).arg("--strict-targets").run();
    let stdout = output.stdout_utf8();
    let mut count = 0usize;
    for line in stdout.lines() {
        let Some(rest) = line.strip_prefix("MATRIX_CASE\t") else {
            continue;
        };
        let fields: Vec<&str> = rest.split('\t').collect();
        assert_eq!(fields.len(), 6, "malformed MATRIX_CASE row: {line}");
        let status = fields[4];
        assert_eq!(
            status, "PASS",
            "invariant matrix cell failed ({mode}-O{opt}): {line}"
        );
        count += 1;
    }
    assert!(
        count >= 48,
        "expected at least 48 runtime cases for {mode}-O{opt}, saw {count}"
    );
    count
}

fn check_codegen_cell(mode: &str) {
    let stem = format!("matrix_codegen_{mode}_O2");
    let ir_path = format!("{stem}.ll");
    let obj_path = format!("{stem}.o");
    rustc()
        .edition("2024")
        .input("matrix_codegen.rs")
        .crate_type("lib")
        .arg("-Copt-level=2")
        .arg(format!("-Zpreempt-mode={mode}"))
        .arg(format!("--emit=llvm-ir={ir_path},obj={obj_path}"))
        .run();

    let ir = rfs::read_to_string(&ir_path);
    let nm = llvm_nm().arg("--defined-only").input(&obj_path).run().stdout_utf8();
    let sections = llvm_objdump().arg("-h").input(&obj_path).run().stdout_utf8();

    // INV-R1: compiled object file contains the platform safe code section and expected symbols.
    assert!(
        sections.contains("preempt_safe") || sections.contains(".psafe"),
        "compiled object ({mode}) lacks safe code section in llvm-objdump -h:\n{sections}"
    );
    for sym in [
        "matrix_pure_compute_loop",
        "matrix_pure_loop_with_arc_drop",
        "matrix_deferred_single_token",
    ] {
        assert!(
            nm.contains(sym),
            "compiled object ({mode}) lacks defined symbol {sym}:\n{nm}"
        );
    }

    // INV-L1: pure scalar and task-private unsafe slice loops stay in the safe section
    // with zero compiler deferral or poll-point calls.
    for func_name in ["matrix_pure_compute_loop", "matrix_pure_unsafe_slice_loop"] {
        let func = extract_ir_function(&ir, func_name);
        assert!(
            has_safe_section(ir_header(func)),
            "{func_name} ({mode}) must live in the safe section:\n{}",
            ir_header(func)
        );
        for forbidden in ["compiler_enter", "compiler_exit_with", "compiler_poll_point"] {
            assert!(
                !func.contains(forbidden),
                "{func_name} ({mode}) unexpectedly contains {forbidden}:\n{func}"
            );
        }
    }

    // INV-R1: Arc drop stays out-of-line from a safe-section loop.
    let arc_loop = extract_ir_function(&ir, "matrix_pure_loop_with_arc_drop");
    assert!(
        has_safe_section(ir_header(arc_loop)),
        "matrix_pure_loop_with_arc_drop ({mode}) must live in the safe section"
    );
    assert!(
        arc_loop.contains("drop_glue") || arc_loop.contains("drop_in_place") || arc_loop.contains("3Arc"),
        "matrix_pure_loop_with_arc_drop ({mode}) must keep Arc drop out-of-line:\n{arc_loop}"
    );

    // INV-R2 / INV-R4 / INV-L3: single-lookup enter token passed to compiler_exit_with
    // and bracketed by singlethread SeqCst fences + empty memory asm barriers.
    let deferred = extract_ir_function(&ir, "matrix_deferred_single_token");
    assert!(!has_safe_section(ir_header(deferred)));
    let enter_line = deferred
        .lines()
        .find(|line| !line.trim_start().starts_with(';') && line.contains("compiler_enter_fast"))
        .expect("missing compiler_enter_fast in matrix_deferred_single_token");
    let token = enter_line
        .split('=')
        .next()
        .expect("missing token SSA assignment")
        .trim();
    let exit_line = deferred
        .lines()
        .find(|line| !line.trim_start().starts_with(';') && line.contains("compiler_exit_with"))
        .expect("missing compiler_exit_with in matrix_deferred_single_token");
    assert!(
        exit_line.contains(token),
        "compiler_exit_with ({mode}) did not consume token {token}:\n{deferred}"
    );
    let fence_count = deferred.matches("fence syncscope(\"singlethread\") seq_cst").count();
    let asm_count = deferred.matches("asm sideeffect \"\", \"~{memory}\"").count();
    assert!(
        fence_count >= 2 && asm_count >= 2,
        "expected >=2 singlethread fences and >=2 memory barriers ({mode}), got fences={fence_count} asm={asm_count}:\n{deferred}"
    );

    // INV-R2 (Phase D1): generalized non-calling SectionLeaf omits enter/exit and stays
    // out of the safe section.
    let leaf = extract_ir_function(&ir, "matrix_non_calling_deferred_leaf");
    assert!(!has_safe_section(ir_header(leaf)));
    assert!(
        !leaf.contains("compiler_enter_fast") && !leaf.contains("compiler_exit_with"),
        "matrix_non_calling_deferred_leaf ({mode}) emitted redundant boundary calls:\n{leaf}"
    );

    // INV-R2 (Phase D2): mixed cold-TLS + hot-loop function outlines its safe loop into
    // an internal safe-section helper and strips redundant poll points.
    let mixed = extract_ir_function(&ir, "matrix_mixed_cold_tls_hot_loop");
    assert!(
        !mixed.contains("compiler_poll_point"),
        "matrix_mixed_cold_tls_hot_loop ({mode}) kept a redundant poll point:\n{mixed}"
    );
    let safe_syms = defined_safe_symbols(&ir);
    let calls_outlined_safe_loop = safe_syms.iter().any(|sym| {
        mixed.contains(&format!("@{sym}(")) || mixed.contains(&format!("@\"{sym}\"("))
    });
    assert!(
        calls_outlined_safe_loop,
        "matrix_mixed_cold_tls_hot_loop ({mode}) did not call an outlined safe loop:\n{mixed}"
    );

    // INV-L2: neither cold-poison DirtyStream nor run_scoped ScopedStream emits a false
    // `reify_preempt_poison` or `reify_preempt` (DeferOnly) vtable shim in LLVM IR
    // or compiled object symbols.
    let _ = extract_ir_function(&ir, "matrix_make_stream");
    let _ = extract_ir_function(&ir, "matrix_make_scoped_stream");
    assert!(
        ir.contains("DirtyStream") || nm.contains("DirtyStream"),
        "DirtyStream vtable missing ({mode})"
    );
    assert!(
        ir.contains("ScopedStream") || nm.contains("ScopedStream"),
        "ScopedStream vtable missing ({mode})"
    );
    for line in ir.lines().chain(nm.lines()) {
        if (line.contains("reify_preempt_poison")
            || line.contains("reify-shim-preempt")
            || line.contains("reify_preempt"))
            && (line.contains("DirtyStream")
                || line.contains("ScopedStream")
                || line.contains("poll_batch"))
        {
            panic!("false vtable preempt shim emitted ({mode}): {line}");
        }
    }

    // INV-R1 (Linker ICF / unnamed_addr): safe-section and section-leaf symbols must
    // clear `unnamed_addr` / `local_unnamed_addr` and remain in distinct sections from
    // identical-body uninstrumented functions.
    let icf_safe = extract_ir_function(&ir, "matrix_icf_safe_body");
    let icf_uninst = extract_ir_function(&ir, "matrix_icf_uninstrumented_body");
    assert!(
        has_safe_section(ir_header(icf_safe)),
        "matrix_icf_safe_body ({mode}) must live in the safe section:\n{}",
        ir_header(icf_safe)
    );
    assert!(
        !has_safe_section(ir_header(icf_uninst)),
        "matrix_icf_uninstrumented_body ({mode}) must remain outside the safe section:\n{}",
        ir_header(icf_uninst)
    );
    for (label, func_ir) in [
        ("matrix_pure_compute_loop", extract_ir_function(&ir, "matrix_pure_compute_loop")),
        ("matrix_icf_safe_body", icf_safe),
        ("matrix_non_calling_deferred_leaf", leaf),
    ] {
        let hdr = ir_header(func_ir);
        assert!(
            !hdr.contains("unnamed_addr"),
            "{label} ({mode}) kept unnamed_addr (vulnerable to linker ICF across sections):\n{hdr}"
        );
    }
}

fn main() {
    let mut total_runtime = 0usize;
    for mode in ["hybrid", "async", "sync", "off"] {
        for opt in ["0", "2"] {
            total_runtime += run_runtime_cell(mode, opt);
        }
    }
    assert!(total_runtime >= 384, "unexpected runtime check count: {total_runtime}");

    for mode in ["hybrid", "async"] {
        check_codegen_cell(mode);
    }
}
