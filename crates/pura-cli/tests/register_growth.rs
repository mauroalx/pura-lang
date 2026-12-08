//! Register use of `?` and `match` in call operands. A `?` or `match` evaluated inside a call's arguments takes its
//! registers above every temporary in use (so earlier operands stay intact), and releases them when its statement
//! ends. The frame needed by a block therefore does not grow with the number of such statements, and the unchanged
//! frame register limit is reached only by a single statement that is itself that large.

use pura_cli::{exit, run_source};

fn run(src: &str) -> (i32, String, String) {
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let code = run_source("g.pr", src, &mut out, &mut err);
    (
        code,
        String::from_utf8(out).expect("utf-8"),
        String::from_utf8(err).expect("utf-8"),
    )
}

/// The register count of `main`, from the production pipeline.
fn main_frame(src: &str) -> u32 {
    let (_, parsed) = pura_parser::parse_source("g.pr", src);
    assert!(!parsed.diagnostics.has_errors());
    let model = pura_sema::analyze(&parsed.program).model.expect("analyzes");
    let consts = pura_compile::evaluate_consts(&parsed.program, &model);
    let low = pura_compile::lower_module(&parsed.program, &model, &consts, "g.pr");
    assert!(!low.diagnostics.has_errors());
    low.module
        .functions
        .iter()
        .find(|f| f.name == "main")
        .expect("main")
        .num_registers
}

fn repeated(n: usize, stmt: &str) -> String {
    let body: String = (0..n).map(|_| format!("    {stmt}\n")).collect();
    format!("fn main() {{\n    let o = Some(1)\n{body}}}\n")
}

fn repeated_try(n: usize, stmt: &str) -> String {
    let body: String = (0..n).map(|_| format!("    {stmt}\n")).collect();
    format!(
        "fn work(o: Option<Int>) -> Option<Int> {{\n{body}    return Some(0)\n}}\nfn main() {{ print(work(Some(1))) }}\n"
    )
}

const MATCH: &str = "match o { Some(v) => v, None => 0 }";

#[test]
fn many_statements_with_match_or_try_in_a_call_fit_the_default_frame() {
    // 450 statements of an eight-argument call with a `match` first used 4,505 registers (over the limit of 4,096) when
    // the `match` registers stayed reserved until the end of the block.
    let first = format!("print({MATCH}, 1, 2, 3, 4, 5, 6, 7)");
    let later = format!("print(1, 2, 3, 4, 5, 6, 7, {MATCH})");
    for (n, stmt, line) in [
        (450, first.as_str(), "1 1 2 3 4 5 6 7\n"),
        (2000, first.as_str(), "1 1 2 3 4 5 6 7\n"),
        (450, later.as_str(), "1 2 3 4 5 6 7 1\n"),
    ] {
        let (code, out, err) = run(&repeated(n, stmt));
        assert_eq!(code, exit::SUCCESS, "{n} × {stmt}: {err}");
        assert_eq!(out, line.repeat(n));
    }
    for (stmt, line) in [
        ("print(o?, 1, 2, 3, 4, 5, 6, 7)", "1 1 2 3 4 5 6 7\n"),
        ("print(1, 2, 3, 4, 5, 6, 7, o?)", "1 2 3 4 5 6 7 1\n"),
    ] {
        let (code, out, err) = run(&repeated_try(450, stmt));
        assert_eq!(code, exit::SUCCESS, "{stmt}: {err}");
        assert_eq!(out, format!("{}Option::Some(0)\n", line.repeat(450)));
    }
}

#[test]
fn the_frame_does_not_grow_with_the_statement_count() {
    // For each window width and form, the frame of 1, 10 and 300 statements is the same.
    for width in [1usize, 8, 32] {
        let args: String = (1..width).map(|i| format!(", {i}")).collect();
        for stmt in [
            format!("print({MATCH}{args})"),
            format!("print(0{args}, {MATCH})"),
            format!("print({MATCH}, f({MATCH}, 2, 3){args})"),
        ] {
            let header = "fn f(a: Int, b: Int, c: Int) -> Int { return a + b + c }\n";
            let sizes: Vec<u32> = [1, 10, 300]
                .iter()
                .map(|&n| main_frame(&format!("{header}{}", repeated(n, &stmt))))
                .collect();
            assert!(sizes.windows(2).all(|w| w[0] == w[1]), "{stmt}: {sizes:?}");
        }
    }
}

#[test]
fn values_bound_before_released_statements_stay_intact() {
    // Bindings made by earlier statements (including one holding a closure that captured a `match` binding) keep their
    // values while later statements reuse the registers their expressions released.
    let src = format!(
        r#"
fn pick(a: Int, b: Int) -> Int {{ return a * 10 + b }}
fn main() {{
    let o = Some(4)
    let a = {MATCH}
    let g = match o {{
        Some(v) => fn() -> Int {{ return v * 3 }},
        None => fn() -> Int {{ return 0 }},
    }}
    print(pick({MATCH}, 1), pick(2, {MATCH}))
    let b = pick({MATCH}, {MATCH})
    print(pick({MATCH}, 5), {MATCH})
    var c = 0
    c = pick(c, {MATCH})
    print(a, b, g(), c)
}}
"#
    );
    let (code, out, err) = run(&src);
    assert_eq!(code, exit::SUCCESS, "{err}");
    assert_eq!(out, "41 24\n45 4\n4 44 12 4\n");
}

#[test]
fn the_frame_register_limit_is_unchanged() {
    // One statement with `n` arguments: find the `n` whose frame is exactly 4,096 registers, then check that it runs and
    // that one more argument fails when the frame is created (the limit is not raised or bypassed).
    let src = |n: usize| {
        let args: Vec<String> = (0..n).map(|i| (i % 10).to_string()).collect();
        format!(
            "fn main() {{\n    let o = Some(1)\n    print({MATCH}, {})\n}}\n",
            args.join(", ")
        )
    };
    let base = main_frame(&src(1));
    let n = (4096 - base) as usize + 1;
    assert_eq!(main_frame(&src(n)), 4096);
    assert_eq!(main_frame(&src(n + 1)), 4097);
    let (code, _, err) = run(&src(n));
    assert_eq!(code, exit::SUCCESS, "{err}");
    let (code, out, err) = run(&src(n + 1));
    assert_eq!(code, exit::RUNTIME_ERROR);
    assert!(out.is_empty());
    assert!(
        err.contains("frame of 4097 registers exceeds the limit of 4096"),
        "{err}"
    );
}
