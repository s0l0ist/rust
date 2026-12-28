use std::path::Path;

use run_make_support::{rfs, rustc, serde_json};

fn main() {
    rfs::write(
        "input.rs",
        r#"
#![feature(preempt)]
#![crate_type = "lib"]

#[unsafe(no_mangle)]
pub fn clean_stdlib_operations(seed: u64) -> u64 {
    let mut values = Vec::with_capacity(2);
    values.push(seed);
    values.push(seed.wrapping_add(1));
    let boxed = Box::new(values.iter().copied().sum::<u64>());
    *boxed
}

#[unsafe(no_mangle)]
pub fn poisoned_deferral_guard() {
    core::mem::forget(core::sync::preempt::DeferGuard::new());
}
"#,
    );

    let report_path = "preempt-summary.jsonl";
    if Path::new(report_path).exists() {
        rfs::remove_file(report_path);
    }

    rustc()
        .input("input.rs")
        .crate_name("preempt_stdlib_audit")
        .crate_type("lib")
        .edition("2021")
        .arg("-Zpreempt-mode=async")
        .arg(format!("-Zpreempt-summary-report={report_path}"))
        .run();

    assert!(Path::new(report_path).exists());
    let report = rfs::read_to_string(report_path);
    assert!(!report.trim().is_empty());

    let mut found_clean = false;
    let mut found_poisoned = false;
    for line in report.lines() {
        let value: serde_json::Value = serde_json::from_str(line).unwrap();
        let object = value.as_object().unwrap();
        for key in ["crate", "def_path", "body_effect", "return_obligation", "primary_cause"] {
            assert!(object.contains_key(key));
        }

        let def_path = object.get("def_path").and_then(serde_json::Value::as_str).unwrap();
        let body_effect = object.get("body_effect").and_then(serde_json::Value::as_str).unwrap();
        let return_obligation =
            object.get("return_obligation").and_then(serde_json::Value::as_str).unwrap();

        if def_path == "clean_stdlib_operations" || def_path.ends_with("::clean_stdlib_operations")
        {
            found_clean = true;
            assert!(body_effect == "Preemptible" || body_effect == "SelfContainedDeferred");
            assert_eq!(return_obligation, "None");
        }
        if def_path == "poisoned_deferral_guard" || def_path.ends_with("::poisoned_deferral_guard")
        {
            found_poisoned = true;
            assert_eq!(return_obligation, "Poison");
        }
    }

    assert!(found_clean);
    assert!(found_poisoned);
}
