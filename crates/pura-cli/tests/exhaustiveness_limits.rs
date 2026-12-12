//! Resource bounds of the `match` exhaustiveness check: the work budget (cells of every matrix the check builds, charged
//! before they are built) and, independently, the recursion depth. Valid matches compile; expensive ones are rejected
//! with `semantic:E0054` for the stated reason, never assumed exhaustive; no input aborts the compiler. Every check runs
//! on a thread with a 2 MiB stack, the smallest stack the toolchain supports. The depth limit's exact boundary is also
//! tested with a lowered limit in the semantic analyzer's own tests.
use pura_cli::{run_source_with, RunOptions};

/// Compiles and runs `src` on a 2 MiB thread; returns (exit code, stdout, stderr).
fn run(src: String) -> (i32, String, String) {
    std::thread::Builder::new()
        .stack_size(2 << 20)
        .spawn(move || {
            let mut out = Vec::new();
            let mut err = Vec::new();
            let code = run_source_with("m.pr", &src, &mut out, &mut err, RunOptions::default());
            (
                code,
                String::from_utf8(out).unwrap(),
                String::from_utf8(err).unwrap(),
            )
        })
        .unwrap()
        .join()
        .expect("the compiler must not abort")
}

fn bools(n: usize) -> String {
    vec!["Bool"; n].join(", ")
}

/// `enum E { A(Bool × n), B }`, a `match` with the given arms on `E::B`, printing the arm's value.
fn bool_payload_match(n: usize, arms: &str) -> String {
    format!(
        "enum E {{ A({}), B }}\nfn main() {{\n    let x = E::B\n    let k = match x {{\n{arms}    }}\n    print(k)\n}}\n",
        bools(n)
    )
}

/// `n` rows `A(true…, false at i, true…)` plus `B`: non-exhaustive (`A(true × n)` is missing), and its check costs
/// about n³/3 cells, because every column keeps both literals and the rows below it.
fn diagonal(n: usize) -> String {
    let mut arms = String::new();
    for i in 0..n {
        let row: Vec<&str> = (0..n)
            .map(|j| if j == i { "false" } else { "true" })
            .collect();
        arms.push_str(&format!("        A({}) => {i},\n", row.join(", ")));
    }
    arms.push_str("        B => 0,\n");
    bool_payload_match(n, &arms)
}

/// `k` columns, each a chain of `l` nested two-variant enums, matched by "staircase" rows (column `c` covered by
/// `A^m(Z)` for every `m < l` once the columns before it are at their deepest pattern), plus a final row that covers
/// the deepest value of every column: an exhaustive match whose check goes about `k × l` levels deep while its work
/// grows only with `k × l²`.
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
fn wildcards_over_a_wide_payload_are_exhaustive_and_cheap() {
    // `A(_, …, _)` covers every `A`: the check recognizes the row of wildcards instead of walking 4,000 columns and
    // copying every remaining column at each one (4,000 columns took about 250 MB that way). 4,000 payloads keep `main`
    // within the default frame limit.
    let wild = vec!["_"; 4_000].join(", ");
    let (code, out, err) = run(bool_payload_match(
        4_000,
        &format!("        A({wild}) => 1,\n        B => 2,\n"),
    ));
    assert_eq!(code, 0, "{err}");
    assert_eq!(out, "2\n");
}

#[test]
fn a_witness_after_the_first_column_ends_the_check_without_deep_recursion() {
    // `A(false, …)` is missing: found after the first column, with 59,999 columns still to the right.
    let rest = vec!["_"; 59_999].join(", ");
    let (code, out, err) = run(bool_payload_match(
        60_000,
        &format!("        A(true, {rest}) => 1,\n        B => 2,\n"),
    ));
    assert_eq!(code, 2);
    assert_eq!(out, "");
    assert!(err.contains("E0028"), "{err}");
    assert!(!err.contains("E0054"), "{err}");
}

#[test]
fn the_work_budget_rejects_an_expensive_match_and_admits_a_cheaper_one() {
    // 230 rows: the complete check fits the budget and finds the missing case.
    let (code, _, err) = run(diagonal(230));
    assert_eq!(code, 2);
    assert!(err.contains("E0028"), "{err}");
    assert!(!err.contains("E0054"), "{err}");
    // 240 rows: the check would exceed the work budget; rejected for that reason, never assumed exhaustive.
    let (code, out, err) = run(diagonal(240));
    assert_eq!(code, 2);
    assert_eq!(out, "");
    assert!(err.contains("E0054"), "{err}");
    assert!(err.contains("work units"), "{err}");
    assert!(!err.contains("E0028"), "{err}");
}

#[test]
fn the_depth_limit_holds_at_its_exact_value_on_a_small_stack() {
    // The check reaches `k × (l + 1)` levels. Exactly at the limit (512): the exhaustiveness check completes (neither
    // `E0054` nor `E0028`); the match's code is then too large for the verifier's work budget, a separate limit.
    let (code, out, err) = run(staircase(4, 127));
    assert_eq!(code, 2, "{err}");
    assert!(!err.contains("E0054") && !err.contains("E0028"), "{err}");
    assert!(err.contains("verifier resource budget exceeded"), "{err}");
    assert_eq!(out, "");
    // One level over (513), with work of the same order: rejected because of depth.
    let (code, out, err) = run(staircase(3, 170));
    assert_eq!(code, 2);
    assert_eq!(out, "");
    assert!(err.contains("E0054"), "{err}");
    assert!(err.contains("too deep"), "{err}");
}
