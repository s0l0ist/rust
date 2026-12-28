//@ ignore-cross-compile
// Reason: the test executes the compiled binaries.

use run_make_support::{bin_name, llvm_readobj, run, rust_lib_name, rustc, target};

fn compile_downstream(lto: Option<&str>, detailed_diagnostics: bool) -> String {
    let mut compiler = rustc();
    compiler
        .input("downstream.rs")
        .crate_name("downstream")
        .edition("2021")
        .extern_("upstream", rust_lib_name("upstream"))
        .arg("-Zpreempt-mode=hybrid")
        .arg("-Copt-level=2");

    if detailed_diagnostics {
        compiler.arg("-Zpreempt-diagnostics=detailed");
    }
    if let Some(lto) = lto {
        compiler.arg(format!("-Clto={lto}"));
    }

    let output = compiler.run();
    output.stderr_utf8()
}

fn run_downstream() {
    run(&bin_name("downstream"));
}

fn main() {
    rustc()
        .input("upstream.rs")
        .crate_name("upstream")
        .crate_type("rlib")
        .edition("2021")
        .arg("-Zpreempt-mode=hybrid")
        .arg("-Copt-level=2")
        .run();

    let diagnostics = compile_downstream(None, true);
    assert!(
        diagnostics.contains("return_obligation=TiedToReturn"),
        "downstream diagnostics did not propagate the TLS return obligation:\n{diagnostics}"
    );
    assert!(
        diagnostics.contains("return_obligation=Poison"),
        "downstream diagnostics did not propagate the indefinite TLS escape:\n{diagnostics}"
    );
    assert!(
        diagnostics.contains("body_effect=SelfContainedDeferred; return_obligation=None"),
        "downstream diagnostics did not propagate the self-contained deferred effect:\n\
         {diagnostics}"
    );
    run_downstream();

    compile_downstream(Some("thin"), false);
    run_downstream();

    compile_downstream(Some("fat"), false);
    run_downstream();

    if target().contains("linux") {
        llvm_readobj()
            .arg("--sections")
            .input(bin_name("downstream"))
            .run()
            .assert_stdout_contains(".preempt_safepoints");
    }

    rustc()
        .input("opaque_up.rs")
        .crate_name("opaque_up")
        .crate_type("rlib")
        .edition("2021")
        .arg("-Zpreempt-mode=off")
        .arg("-Copt-level=2")
        .run();

    let opaque_diagnostics = rustc()
        .input("opaque_down.rs")
        .crate_name("opaque_down")
        .edition("2021")
        .extern_("opaque_up", rust_lib_name("opaque_up"))
        .arg("-Zpreempt-mode=hybrid")
        .arg("-Zpreempt-diagnostics=detailed")
        .arg("-Copt-level=2")
        .run()
        .stderr_utf8();
    assert!(
        opaque_diagnostics.contains("missing-crate-metadata"),
        "missing-metadata dependency was not diagnosed conservatively:\n{opaque_diagnostics}"
    );
}
