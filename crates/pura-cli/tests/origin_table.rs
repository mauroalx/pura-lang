//! Runtime-error headers name the pre-inlining instruction coordinate (the source map's origin table). A fault in
//! code the inlining pass copied into a caller must render exactly as without the pass: the expected texts below were
//! produced by a build without any inlining pass (the same programs, the same file layout).
use std::path::PathBuf;
use std::process::Command;

fn entry(tag: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("pura-origin-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("main.pr");
    std::fs::write(&file, src).unwrap();
    file
}

fn run(file: &PathBuf, args: &[&str]) -> (String, String, Option<i32>) {
    let o = Command::new(env!("CARGO_BIN_EXE_pura"))
        .arg("run")
        .arg(file)
        .args(args)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(file.parent().unwrap());
    (
        String::from_utf8_lossy(&o.stdout).into_owned(),
        String::from_utf8_lossy(&o.stderr).into_owned(),
        o.status.code(),
    )
}

const LEAF_OVF: &str = "fn add(a: Int, b: Int) -> Int {\n    return a + b\n}\nfn main() {\n    var x = 9223372036854775800\n    var i = 0\n    var s = 0\n    while i < 3 {\n        s = add(x, i * 4)\n        print(s)\n        i = i + 1\n    }\n}\n";
const LEAF_DIV: &str = "fn q(a: Int, b: Int) -> Int {\n    return a / b\n}\nfn main() {\n    var i = 3\n    var s = 0\n    while i >= 0 {\n        s = s + q(10, i)\n        print(s)\n        i = i - 1\n    }\n}\n";

#[test]
fn a_fault_in_an_inlined_leaf_reports_the_leaf_coordinate() {
    let f = entry("ovf", LEAF_OVF);
    let path = f.display().to_string();
    let (out, err, rc) = run(&f, &[]);
    assert_eq!(rc, Some(1));
    assert_eq!(out, "9223372036854775800\n9223372036854775804\n");
    assert_eq!(
        err,
        format!(
            "error: function 0 instr 0: integer overflow\n  --> {path}:2:12\n   |     return a + b\n   |            ^^^^^\n"
        )
    );
    let f = entry("div", LEAF_DIV);
    let path = f.display().to_string();
    let (out, err, rc) = run(&f, &[]);
    assert_eq!(rc, Some(1));
    assert_eq!(out, "3\n8\n18\n");
    assert_eq!(
        err,
        format!(
            "error: function 0 instr 0: division by zero\n  --> {path}:2:12\n   |     return a / b\n   |            ^^^^^\n"
        )
    );
}

#[test]
fn a_step_budget_in_inlined_code_has_no_coordinate() {
    let f = entry("steps", LEAF_OVF);
    let (out, err, rc) = run(&f, &["--max-steps", "20"]);
    assert_eq!(rc, Some(1));
    assert_eq!(out, "9223372036854775800\n");
    assert_eq!(
        err,
        "error[R0001] (runtime): instruction budget of 20 exhausted\n"
    );
}

const K_DIV: &str = "fn main() {\n    var d = 3\n    let f = fn(x: Int) -> Int {\n        return 100 / (x - d)\n    }\n    var i = 0\n    var s = 0\n    while i < 6 {\n        s = s + f(i)\n        print(s)\n        i = i + 1\n    }\n}\n";
const K_OVF: &str = "fn main() {\n    var t = 9223372036854775800\n    let f = fn(a: Int) -> Int {\n        return a + t\n    }\n    var i = 0\n    while i < 3 {\n        print(f(i * 4))\n        i = i + 1\n    }\n}\n";

/// Rule K: a fault in an inlined closure body reports the closure body's coordinate, as the same compiler does without
/// inlining (rule K off). (A build from before an earlier change to closure-body code generation prints instr 4 / 2 for
/// these programs: the body itself had one more instruction before the operation; that is not an inlining effect.)
#[test]
fn a_fault_in_an_inlined_closure_body_reports_the_body_coordinate() {
    let f = entry("kdiv", K_DIV);
    let path = f.display().to_string();
    let (out, err, rc) = run(&f, &[]);
    assert_eq!(rc, Some(1));
    assert_eq!(out, "-33\n-83\n-183\n");
    assert_eq!(
        err,
        format!(
            "error: function 1 instr 3: division by zero\n  --> {path}:4:16\n   |         return 100 / (x - d)\n   |                ^^^^^^^^^^^^\n"
        )
    );
    let f = entry("kovf", K_OVF);
    let path = f.display().to_string();
    let (out, err, rc) = run(&f, &[]);
    assert_eq!(rc, Some(1));
    assert_eq!(out, "9223372036854775800\n9223372036854775804\n");
    assert_eq!(
        err,
        format!(
            "error: function 1 instr 1: integer overflow\n  --> {path}:4:16\n   |         return a + t\n   |                ^^^^^\n"
        )
    );
}
