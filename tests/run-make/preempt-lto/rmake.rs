//@ ignore-cross-compile

use run_make_support::{bin_name, llvm_readobj, rfs, run, rust_lib_name, rustc, target};

fn find_downstream_ir(out_dir: &str) -> String {
    for entry in rfs::read_dir(out_dir) {
        let path = entry.unwrap().path();
        if path.extension().and_then(|ext| ext.to_str()) != Some("ll") {
            continue;
        }
        let ir = rfs::read_to_string(&path);
        if ir.contains("@caller_deferred_inlining_safe(") {
            return ir;
        }
    }
    panic!("post-LTO LLVM IR containing @caller_deferred_inlining_safe not found in {out_dir}");
}

fn function_definition<'a>(ir: &'a str, name: &str) -> &'a str {
    let symbol = format!("@{name}(");
    let start = ir
        .match_indices("define ")
        .map(|(start, _)| start)
        .find(|&start| {
            let definition = &ir[start..];
            definition[..definition.find('{').unwrap()].contains(&symbol)
        })
        .unwrap();
    let symbol_start = ir[start..].find(&symbol).unwrap() + start;
    let body_start = ir[symbol_start..].find('\n').unwrap() + symbol_start;
    let body_end = ir[body_start..].find("\n}").unwrap() + body_start + 2;
    &ir[start..body_end]
}

fn has_function_attribute(ir: &str, definition: &str, attribute: &str) -> bool {
    if definition.contains(&format!("\"{attribute}\"")) {
        return true;
    }

    let header = definition.lines().next().unwrap();
    let group = header
        .rsplit('#')
        .next()
        .unwrap()
        .chars()
        .take_while(char::is_ascii_digit)
        .collect::<String>();
    if group.is_empty() {
        return false;
    }

    let group_line = format!("attributes #{group} = ");
    ir.lines().any(|line| {
        line.trim_start().starts_with(&group_line) && line.contains(&format!("\"{attribute}\""))
    })
}

fn verify_ir(ir: &str) {
    let requires_deferral = function_definition(&ir, "caller_requires_deferral_inlining_safe");
    assert!(!has_function_attribute(&ir, requires_deferral, "rust-preempt-safe"));
    assert!(!requires_deferral.contains("!pcsections"));
    assert!(!requires_deferral.contains("!rust.preempt.safepoint"));
    assert!(!requires_deferral.contains("!rust.preempt.marker"));

    assert!(!ir.contains("!rust.preempt.marker"));

    // Under the symmetric `NoInline` boundary, `LocalKey::with` and `upstream::deferred_tls_touch`
    // stay out-of-line (and deferred), so these callers stay in `__preempt_safe` without inlining
    // any deferred code.
    let deferred = function_definition(&ir, "caller_deferred_inlining_safe");
    let safe_and_deferred = function_definition(&ir, "caller_safe_calling_deferred_and_loop");
    let pure_safe = function_definition(&ir, "caller_pure_safe_loop");
    assert!(has_function_attribute(&ir, deferred, "rust-preempt-safe"));
    assert!(has_function_attribute(&ir, safe_and_deferred, "rust-preempt-safe"));
    assert!(has_function_attribute(&ir, pure_safe, "rust-preempt-safe"));
    assert!(!deferred.contains("fence syncscope(\"singlethread\")"));
    assert!(!safe_and_deferred.contains("fence syncscope(\"singlethread\")"));
    if target().contains("linux") {
        assert!(pure_safe.contains("!pcsections"));
        assert!(ir.contains("!{!\".preempt_safepoints\"}"));
    }
}

fn compile_and_check(lto: &str, out_dir: &str) {
    rfs::create_dir_all(out_dir);
    rustc()
        .input("downstream.rs")
        .crate_name("downstream")
        .edition("2021")
        .extern_("upstream", rust_lib_name("upstream"))
        .arg("-Zpreempt-mode=hybrid")
        .opt_level("3")
        .codegen_units(1)
        .arg(format!("-Clto={lto}"))
        .emit("llvm-ir,link")
        .out_dir(out_dir)
        .run();

    let post_lto_ir = find_downstream_ir(out_dir);
    verify_ir(&post_lto_ir);
    let bin_path = format!("{out_dir}/{}", bin_name("downstream"));
    run(&bin_path);

    if target().contains("linux") {
        llvm_readobj()
            .arg("--sections")
            .input(&bin_path)
            .run()
            .assert_stdout_contains(".preempt_safepoints");
    }
}

fn main() {
    rustc()
        .input("upstream.rs")
        .crate_name("upstream")
        .crate_type("rlib")
        .edition("2021")
        .arg("-Zpreempt-mode=hybrid")
        .opt_level("3")
        .run();

    compile_and_check("thin", "thin_out");
    compile_and_check("fat", "fat_out");
}
