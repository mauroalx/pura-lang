//! The memory of the `match` exhaustiveness check grows with the matrix cells it charges, not with the size of the
//! nested patterns those cells refer to: sub-patterns are shared, never copied. This test runs in its own process, so
//! the peak resident size it reads belongs to it alone.
#![cfg(target_os = "linux")]

use pura_cli::{run_source_with, RunOptions};

/// Peak resident set size of this process so far, in KiB.
fn peak_kib() -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .expect("procfs")
        .lines()
        .find_map(|l| l.strip_prefix("VmHWM:"))
        .and_then(|v| v.trim().trim_end_matches("kB").trim().parse().ok())
        .expect("VmHWM")
}

/// `k` columns, each a chain of `l` nested two-variant enums matched by staircase rows (see `exhaustiveness_limits.rs`):
/// every row carries the deepest pattern of every column before its own, so copying the rows' cells deeply at each level
/// of the check would copy those whole pattern trees again and again.
fn staircase(k: usize, l: usize) -> String {
    let mut src = String::new();
    for j in 0..l {
        src.push_str(&format!("enum C{j} {{ A(C{}), Z }}\n", j + 1));
    }
    src.push_str(&format!("enum C{l} {{ A, Z }}\n"));
    src.push_str(&format!(
        "enum Root {{ R({}) }}\n",
        vec!["C0"; k].join(", ")
    ));
    let chain = |m: usize, leaf: &str| {
        let mut p = leaf.to_string();
        for _ in 0..m {
            p = format!("A({p})");
        }
        p
    };
    let deep = chain(l, "_");
    let mut arms = String::new();
    let mut n = 0;
    for c in 0..k {
        for m in 0..l {
            let mut cols = vec![deep.clone(); c];
            cols.push(chain(m, "Z"));
            cols.extend(std::iter::repeat_n("_".to_string(), k - c - 1));
            arms.push_str(&format!("        R({}) => {n},\n", cols.join(", ")));
            n += 1;
        }
    }
    arms.push_str(&format!(
        "        R({}) => {n},\n",
        vec![deep; k].join(", ")
    ));
    src.push_str(&format!(
        "fn pick(x: Root) -> Int {{\n    return match x {{\n{arms}    }}\n}}\nfn main() {{\n    print(1)\n}}\n"
    ));
    src
}

#[test]
fn nested_patterns_are_shared_not_copied_by_the_check() {
    // Three columns of 100-deep chains (146 KB of source, 46,354 pattern nodes): copying sub-patterns deeply made the
    // whole compilation peak at about 240 MB; sharing them keeps it near 70 MB.
    let src = staircase(3, 100);
    let before = peak_kib();
    let mut out = Vec::new();
    let mut err = Vec::new();
    let _ = run_source_with("m.pr", &src, &mut out, &mut err, RunOptions::default());
    let err = String::from_utf8(err).unwrap();
    // The exhaustiveness check completes (the match is exhaustive); the large match is then refused by the verifier.
    assert!(!err.contains("E0054") && !err.contains("E0028"), "{err}");
    let grown_mib = peak_kib().saturating_sub(before) / 1024;
    assert!(
        grown_mib < 150,
        "compiling grew the peak resident size by {grown_mib} MiB"
    );
}
