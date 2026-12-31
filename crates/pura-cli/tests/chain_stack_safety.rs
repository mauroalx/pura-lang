//! Stack safety of unbounded left-associative chains.
//!
//! The syntax-depth guard bounds **nesting** (parentheses, blocks, prefix operators, call suffixes). Three forms
//! are built by loops instead and are bounded by no depth level, yet produce trees as deep as they are long:
//!
//! - binary-operator chains `a + b + c + …` (left-associative);
//! - field-access chains `r.a.b.c…`;
//! - `else if` chains.
//!
//! Every stage that walks the syntax tree — parsing, semantic analysis, constant evaluation, lowering, rendering
//! and destruction — follows these chains with loops, so their length is limited only by the aggregate budgets
//! (registers per frame, verifier work), never by the native stack. Each case runs on a thread with a small
//! (1 MiB) stack: a stage that recursed along a chain would overflow it.

use pura_cli::{compile_diagnostics_with, run_source, ResourcePolicy, RunOptions};

const SMALL_STACK: usize = 1024 * 1024;

/// Runs `f` on a thread with a 1 MiB stack.
fn on_small_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(f)
        .expect("spawn")
        .join()
        .expect("the stage completed on a 1 MiB stack")
}

/// Compiles and runs `src`, returning (exit code, stdout, stderr).
fn run(src: String) -> (i32, String, String) {
    on_small_stack(move || {
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let code = run_source("t.pr", &src, &mut out, &mut err);
        (
            code,
            String::from_utf8(out).unwrap(),
            String::from_utf8(err).unwrap(),
        )
    })
}

/// The front end (lexer → parser → semantic analysis → constant evaluation → lowering) on `src`: the
/// diagnostic ids.
/// The front end over sources larger than the command line's default source limit: these tests exercise the
/// compiler's stack safety on very long inputs, so they raise that limit explicitly to the resolver's own default.
fn front_end_ids(src: String) -> Vec<String> {
    let options = RunOptions {
        resources: ResourcePolicy {
            max_source_bytes: 64 << 20,
            ..ResourcePolicy::DEFAULT
        },
        ..RunOptions::default()
    };
    on_small_stack(move || compile_diagnostics_with("t.pr", &src, options).semantic_ids())
}

fn sum_chain(n: usize) -> String {
    vec!["1"; n].join(" + ")
}

/// `n` `else if` links: `x` selects the branch printing `x`; the final `else` prints -1.
fn else_if_chain(n: usize, x: usize) -> String {
    let mut s = format!("fn main() {{\n    let x = {x}\n    if x == 0 {{ print(0) }}");
    for i in 1..n {
        s.push_str(&format!(" else if x == {i} {{ print({i}) }}"));
    }
    s.push_str(" else { print(-1) }\n}\n");
    s
}

/// Records `R0 … R{n}` where `R{i}.a: R{i+1}` and `R{n}.v: Int`, a value built with one `let` per level, and a
/// field chain of `n` `.a` links ending in `.v`.
fn field_chain_program(n: usize, body_tail: &str) -> String {
    let mut s = String::new();
    for i in 0..n {
        s.push_str(&format!("record R{i} {{ a: R{} }}\n", i + 1));
    }
    s.push_str(&format!("record R{n} {{ v: Int }}\nfn main() {{\n"));
    s.push_str(&format!("    let r{n} = R{n} {{ v: 7 }}\n"));
    for i in (0..n).rev() {
        let kw = if i == 0 { "var" } else { "let" };
        s.push_str(&format!("    {kw} r{i} = R{i} {{ a: r{} }}\n", i + 1));
    }
    s.push_str(body_tail);
    s.push_str("}\n");
    s
}

#[test]
fn long_binary_chain_compiles_and_runs_on_a_small_stack() {
    // 1,500 operands: far beyond the syntax-depth bound (256 levels), inside the register budget.
    let (code, out, err) = run(format!(
        "fn main() {{\n    let x = {}\n    print(x)\n}}\n",
        sum_chain(1500)
    ));
    assert_eq!((code, out.as_str(), err.as_str()), (0, "1500\n", ""));
}

#[test]
fn very_long_binary_chain_front_end_is_stack_safe() {
    // 100,000 operands through every compile stage, including lowering; no diagnostic.
    let ids = front_end_ids(format!(
        "fn main() {{\n    let x = {}\n    print(x)\n}}\n",
        sum_chain(100_000)
    ));
    assert!(ids.is_empty(), "{ids:?}");
}

#[test]
fn very_long_constant_chain_is_evaluated_iteratively() {
    // Constant evaluation folds the 100,000-operand chain; the program then loads one constant.
    let (code, out, err) = run(format!(
        "const N: Int = {}\nfn main() {{\n    print(N)\n}}\n",
        sum_chain(100_000)
    ));
    assert_eq!((code, out.as_str(), err.as_str()), (0, "100000\n", ""));
}

#[test]
fn logical_chains_short_circuit_left_to_right() {
    // `t()` prints and returns true; `f()` prints and returns false. A chain stops at its deciding operand.
    let src = "fn t(n: Int) -> Bool { print(n)\n return true }\n\
               fn f(n: Int) -> Bool { print(n)\n return false }\n\
               fn main() {\n    print(t(1) && t(2) && f(3) && t(4) && t(5))\n    print(f(6) || f(7) || t(8) || t(9))\n    print(t(10) && f(11) || t(12) && t(13))\n}\n"
        .to_string();
    let (code, out, err) = run(src);
    assert_eq!(code, 0, "{err}");
    assert_eq!(out, "1\n2\n3\nfalse\n6\n7\n8\ntrue\n10\n11\n12\n13\ntrue\n");
    // The constant evaluator short-circuits the same way: the division by zero is never evaluated.
    let (code, out, err) = run(
        "const B: Bool = true && false && 1 / 0 == 0\nconst C: Bool = false || true || 1 / 0 == 0\n\
         fn main() {\n    print(B)\n    print(C)\n}\n"
            .to_string(),
    );
    assert_eq!((code, out.as_str(), err.as_str()), (0, "false\ntrue\n", ""));
}

#[test]
fn long_field_chain_runs_and_writes_back_on_a_small_stack() {
    let n = 1500;
    let path = ".a".repeat(n);
    let (code, out, err) = run(field_chain_program(n, &format!("    print(r0{path}.v)\n")));
    assert_eq!((code, out.as_str(), err.as_str()), (0, "7\n", ""));
    // Assignment through a long path (copy-on-write write-back along the whole path). The write-back reloads
    // each prefix of the path, so its code is quadratic in the path length; 60 links stay well inside the
    // verifier's work budget.
    let n = 60;
    let path = ".a".repeat(n);
    let (code, out, err) = run(field_chain_program(
        n,
        &format!(
            "    r0{path}.v = 9\n    print(r0{path}.v)\n    print(r1{}.v)\n",
            ".a".repeat(n - 1)
        ),
    ));
    assert_eq!((code, out.as_str(), err.as_str()), (0, "9\n7\n", ""));
}

#[test]
fn very_long_ill_typed_field_chain_is_a_controlled_diagnostic() {
    // `r.a` is an Int; each further `.a` is a type error reported once at the first invalid link, then the
    // chain is `Error`-typed (no cascade). 100,000 links, no crash.
    let ids = front_end_ids(format!(
        "record R {{ a: Int }}\nfn main() {{\n    let r = R {{ a: 1 }}\n    print(r{})\n}}\n",
        ".a".repeat(100_000)
    ));
    assert_eq!(ids, vec!["semantic:E0025".to_string()]);
}

#[test]
fn long_else_if_chain_selects_its_branch_on_a_small_stack() {
    for (x, expected) in [
        (0, "0\n"),
        (1, "1\n"),
        (19_999, "19999\n"),
        (20_000, "-1\n"),
    ] {
        let (code, out, err) = run(else_if_chain(20_000, x));
        assert_eq!(
            (code, out.as_str(), err.as_str()),
            (0, expected, ""),
            "x = {x}"
        );
    }
}

#[test]
fn very_long_else_if_chain_front_end_is_stack_safe() {
    let ids = front_end_ids(else_if_chain(200_000, 3));
    assert!(ids.is_empty(), "{ids:?}");
}

#[test]
fn return_analysis_over_a_long_else_if_chain() {
    // Every path returns only if every branch returns and the chain ends in an `else`.
    let chain = |final_else: &str| {
        let mut s = "fn f(x: Int) -> Int {\n    if x == 0 { return 0 }".to_string();
        for i in 1..5000 {
            s.push_str(&format!(" else if x == {i} {{ return {i} }}"));
        }
        s.push_str(final_else);
        s.push_str("\n}\nfn main() {\n    print(f(4999))\n}\n");
        s
    };
    let (code, out, err) = run(chain(" else { return -1 }"));
    assert_eq!((code, out.as_str(), err.as_str()), (0, "4999\n", ""));
    // Without the final `else`, the function can fall off its end.
    let ids = front_end_ids(chain(""));
    assert_eq!(ids, vec!["semantic:E0018".to_string()]);
    // One non-returning branch deep in the chain also makes it fall through.
    let ids = front_end_ids(chain(" else { return -1 }").replace(
        "else if x == 2500 { return 2500 }",
        "else if x == 2500 { print(2500) }",
    ));
    assert_eq!(ids, vec!["semantic:E0018".to_string()]);
}

#[test]
fn truncated_long_chains_are_rejected_and_dropped_safely() {
    // A syntax error at the end of a long chain: the partial tree is destroyed on the error path.
    let ids = front_end_ids(format!(
        "fn main() {{\n    let x = {} +\n}}\n",
        sum_chain(200_000)
    ));
    assert!(ids.iter().any(|i| i.starts_with("syntax:")), "{ids:?}");
    let mut s = else_if_chain(200_000, 1);
    s.truncate(s.len() - " else { print(-1) }\n}\n".len());
    s.push_str(" else if x == 0\n}\n");
    let ids = front_end_ids(s);
    assert!(ids.iter().any(|i| i.starts_with("syntax:")), "{ids:?}");
}

#[test]
fn assignment_through_a_very_long_ill_typed_path_is_controlled() {
    // The lvalue root of a 100,000-link path is found by a loop; the type error is reported once.
    let ids = front_end_ids(format!(
        "record R {{ a: Int }}\nfn main() {{\n    var r = R {{ a: 1 }}\n    r{} = 1\n}}\n",
        ".a".repeat(100_000)
    ));
    assert_eq!(ids, vec!["semantic:E0025".to_string()]);
}

#[test]
fn write_back_through_a_long_valid_path_is_lowered_iteratively() {
    // 2,000 links: the front end (including the write-back lowering) on a 1 MiB stack.
    let n = 2000;
    let ids = front_end_ids(field_chain_program(
        n,
        &format!("    r0{}.v = 9\n", ".a".repeat(n)),
    ));
    assert!(ids.is_empty(), "{ids:?}");
}
