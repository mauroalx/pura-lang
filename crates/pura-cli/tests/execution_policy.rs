//! The command line's execution-step policy: ordinary execution by default (no cumulative instruction ceiling), a
//! finite budget with `--max-steps N`, and the stable runtime code `R0001` when a finite budget is exhausted.
use std::path::PathBuf;
use std::process::{Command, Output};

const LOOP: &str = "fn main() {\n    var i = 0\n    var s = 0\n    while i < 300000 {\n        s = s + i\n        i = i + 1\n    }\n    print(s)\n}\n";

fn entry(tag: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("pura-policy-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("main.pr");
    std::fs::write(&file, src).unwrap();
    file
}

fn pura(args: &[&str], file: &PathBuf) -> Output {
    Command::new(env!("CARGO_BIN_EXE_pura"))
        .arg("run")
        .arg(file)
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn ordinary_execution_is_the_default_and_a_finite_budget_is_explicit() {
    let file = entry("default", LOOP);
    // About 1.8 million steps: the default runs it to the end.
    let o = pura(&[], &file);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    assert_eq!(String::from_utf8_lossy(&o.stdout), "44999850000\n");
    // A finite budget below the need stops it: exit 1, the stable code, no output.
    let o = pura(&["--max-steps", "100000"], &file);
    assert_eq!(o.status.code(), Some(1));
    assert_eq!(String::from_utf8_lossy(&o.stdout), "");
    let err = String::from_utf8_lossy(&o.stderr);
    assert!(
        err.contains("error[R0001] (runtime): instruction budget of 100000 exhausted"),
        "{err}"
    );
    // A budget above the need runs it.
    let o = pura(&["--max-steps", "10000000"], &file);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    assert_eq!(String::from_utf8_lossy(&o.stdout), "44999850000\n");
    let _ = std::fs::remove_dir_all(file.parent().unwrap());
}

#[test]
fn a_zero_budget_stops_before_the_first_instruction() {
    let file = entry("zero", "fn main() {\n    print(1)\n}\n");
    let o = pura(&["--max-steps", "0"], &file);
    assert_eq!(o.status.code(), Some(1));
    assert_eq!(String::from_utf8_lossy(&o.stdout), "");
    assert!(String::from_utf8_lossy(&o.stderr)
        .contains("error[R0001] (runtime): instruction budget of 0 exhausted"));
    let _ = std::fs::remove_dir_all(file.parent().unwrap());
}

#[test]
fn the_largest_budget_is_accepted_and_anything_else_is_a_usage_error() {
    let file = entry("range", "fn main() {\n    print(1)\n}\n");
    let max = (1u64 << 62).to_string();
    let o = pura(&["--max-steps", &max], &file);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    assert_eq!(String::from_utf8_lossy(&o.stdout), "1\n");
    let above = ((1u64 << 62) + 1).to_string();
    for bad in [
        vec!["--max-steps", above.as_str()],
        vec!["--max-steps", "18446744073709551615"],
        vec!["--max-steps", "18446744073709551616"],
        vec!["--max-steps", "-1"],
        vec!["--max-steps", "1e9"],
        vec!["--max-steps", ""],
        vec!["--max-steps", "5", "--max-steps", "5"],
        vec!["--max-steps", "+3"],
        vec!["--max-steps", " 3"],
        vec!["--max-steps", "0x10"],
        vec!["--max-steps"],
    ] {
        let o = pura(&bad, &file);
        assert_eq!(o.status.code(), Some(64), "{bad:?}");
        assert_eq!(String::from_utf8_lossy(&o.stdout), "", "{bad:?}");
        assert!(
            String::from_utf8_lossy(&o.stderr).starts_with("usage:"),
            "{bad:?}"
        );
    }
    let _ = std::fs::remove_dir_all(file.parent().unwrap());
}

#[test]
fn a_repeated_max_steps_is_a_usage_error_even_without_an_entry_file() {
    // The second `--max-steps` must not be taken as the entry path (which would be an input error, exit status 66).
    for args in [
        &["--max-steps", "3", "--max-steps"][..],
        &["--max-steps", "3", "--max-steps", "4"][..],
    ] {
        let o = Command::new(env!("CARGO_BIN_EXE_pura"))
            .arg("run")
            .args(args)
            .output()
            .unwrap();
        assert_eq!(o.status.code(), Some(64), "{args:?}");
        assert!(
            String::from_utf8_lossy(&o.stderr).starts_with("usage:"),
            "{args:?}"
        );
    }
}
