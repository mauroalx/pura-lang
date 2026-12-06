//! Structural robustness matrix (M0.4 Batch 4, §6 / deep-nesting gate preparation).
//!
//! Deep/degenerate source must be handled with a **controlled** result (a diagnostic / bounded
//! rejection) and must never crash the process (stack overflow / abort / unbounded allocation). This
//! holds for both **expression** nesting (parentheses, unary chains, parenthesized binary operands) and
//! **statement block** nesting (`if true { … }`): the syntactic depth guard rejects over-deep nesting with
//! `syntax:S0007`, and error-recovery is guaranteed to make progress so it cannot accumulate
//! diagnostics without end.
//!
//! the deep-nesting defect (fixed): deeply nested statement blocks previously drove a non-progressing recovery
//! loop (`synchronize()` stopping *on* a `}` without consuming it) into an unbounded diagnostics
//! allocation (~2.37 GiB observed) and aborted. Fixed by `recover()` (guaranteed progress) plus
//! `enter()`/`leave()` symmetry. Regressions below include an in-process bounded-diagnostics check and
//! a **child-process** check under a memory cap that would fail if the abort ever regressed.
//!
//! Each deep case is run inside a **thread with a bounded stack** (isolation margin): if the guard
//! failed to bound recursion, a stack overflow would surface here rather than being masked by the
//! runner's main stack. Child-process isolation under `ulimit` is the method for an abort/OOM that a
//! thread cannot contain (`deep_nested_blocks_do_not_abort_under_memory_cap`).
//!
//! Left-associative chains (`a + b + …`, `r.a.b…`, `else if …`) are not nesting and are not bounded by the
//! depth guard; their stack safety is covered by `crates/pura-cli/tests/chain_stack_safety.rs`.

use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

/// Runs `f` in a thread with an 8 MiB stack and returns its result; a stack overflow inside would
/// abort (detected), not be masked by the test runner's main stack.
fn in_bounded_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(8 * 1024 * 1024)
        .spawn(f)
        .expect("spawn")
        .join()
        .expect("thread did not panic/overflow")
}

/// Parses `src`; returns whether it has errors and the diagnostic ids.
fn parse_ids(src: String) -> (bool, Vec<String>) {
    let (_, parsed) = parse_source("t.pr", src);
    (
        parsed.diagnostics.has_errors(),
        parsed.diagnostics.semantic_ids(),
    )
}

/// Full pipeline on `src`, returning whether it compiled cleanly through lowering.
fn compiles(src: &str) -> bool {
    let (_, parsed) = parse_source("t.pr", src);
    if parsed.diagnostics.has_errors() {
        return false;
    }
    let Some(model) = analyze(&parsed.program).model else {
        return false;
    };
    let consts = evaluate_consts(&parsed.program, &model);
    if consts.diagnostics.has_errors() {
        return false;
    }
    !lower_module(&parsed.program, &model, &consts, "t.pr")
        .diagnostics
        .has_errors()
}

#[test]
fn deep_nested_parentheses_are_controlled_not_a_crash() {
    for depth in [500usize, 5000] {
        let d = depth;
        let (err, ids) = in_bounded_stack(move || {
            parse_ids(format!(
                "fn main() {{ let x = {}1{} }}",
                "(".repeat(d),
                ")".repeat(d)
            ))
        });
        assert!(err, "deep parens should be rejected (controlled)");
        assert!(
            ids.iter().any(|i| i == "syntax:S0007"),
            "depth {depth}: {ids:?}"
        );
    }
}

#[test]
fn deep_unary_chain_is_controlled() {
    let (err, ids) =
        in_bounded_stack(|| parse_ids(format!("fn main() {{ let x = {}1 }}", "-".repeat(5000))));
    assert!(err);
    assert!(ids.iter().any(|i| i == "syntax:S0007"), "{ids:?}");
}

#[test]
fn deep_binary_expression_is_controlled() {
    // 1 + (1 + (1 + ( … )))  — deep nesting via parenthesized right operands.
    let (err, _ids) = in_bounded_stack(|| {
        parse_ids(format!(
            "fn main() {{ let x = {}1{} }}",
            "1 + (".repeat(4000),
            ")".repeat(4000)
        ))
    });
    assert!(err, "deep binary nesting is rejected, not a crash");
}

#[test]
fn deep_nested_blocks_are_controlled_and_bounded() {
    // deep-nesting regression (in-process, now safe): deeply nested statement blocks are rejected
    // with a controlled S0007 and a bounded diagnostic set — no runaway allocation.
    let depth = 4000;
    let (err, ids) = in_bounded_stack(move || {
        parse_ids(format!(
            "fn main() {{ {} let x = 1 {} }}",
            "if true { ".repeat(depth),
            "}".repeat(depth)
        ))
    });
    assert!(err, "deep block nesting is rejected");
    assert!(ids.iter().any(|i| i == "syntax:S0007"), "expected S0007");
    assert!(
        ids.len() < depth * 8,
        "diagnostics must be bounded, got {}",
        ids.len()
    );
}

#[test]
fn deep_nested_blocks_do_not_abort_under_memory_cap() {
    // Child-process regression for the deep-nesting class: an abort / unbounded allocation cannot be contained
    // by a thread, so we re-exec THIS test binary in a child under a 2 GiB address-space cap
    // (`ulimit -v`). The child (CHILD_ENV set) parses a very deep block structure and exits 0 iff it
    // was a controlled S0007 rejection; if the non-progressing recovery loop ever regresses, the child
    // exhausts the cap and aborts, so `status.success()` is false and this test fails. Works in debug
    // and release (the child inherits this binary's profile).
    const CHILD_ENV: &str = "PURA_BKL072_CHILD_DEPTH";
    if let Ok(depth) = std::env::var(CHILD_ENV) {
        let d: usize = depth.parse().expect("depth");
        let src = format!(
            "fn main() {{ {} let x = 1 {} }}",
            "if true { ".repeat(d),
            "}".repeat(d)
        );
        let (_, parsed) = parse_source("t.pr", src);
        let controlled = parsed.diagnostics.has_errors()
            && parsed
                .diagnostics
                .semantic_ids()
                .iter()
                .any(|i| i == "syntax:S0007");
        std::process::exit(if controlled { 0 } else { 3 });
    }

    let exe = std::env::current_exe().expect("current_exe");
    let status = std::process::Command::new("sh")
        .arg("-c")
        .arg(format!(
            "ulimit -v 2000000; exec {:?} --exact deep_nested_blocks_do_not_abort_under_memory_cap",
            exe
        ))
        .env(CHILD_ENV, "8000")
        .status()
        .expect("spawn child");
    assert!(
        status.success(),
        "deep-block parse aborted/OOM under a 2 GiB cap (deep-nesting regression): {status:?}"
    );
}

#[test]
fn moderate_nesting_compiles_and_runs_and_drops_safely() {
    // A modestly deep but accepted structure compiles fully (parse + sema + const-eval + lowering),
    // and the AST is built and dropped inside the bounded-stack thread without overflow.
    let ok = in_bounded_stack(|| {
        let depth = 20;
        let parens = compiles(&format!(
            "fn main() {{ let x = {}1 + 2{} }}",
            "(".repeat(depth),
            ")".repeat(depth)
        ));
        let nested_calls = compiles(
            "fn add(a: Int, b: Int) -> Int { return a + b }\nfn main() { let x = add(add(add(1, 2), 3), add(4, 5)) }",
        );
        let nested_blocks = compiles(
            "fn main() {\n  if true {\n    if true {\n      if true { let x = 1 }\n    }\n  }\n}",
        );
        parens && nested_calls && nested_blocks
    });
    assert!(
        ok,
        "moderate nesting must compile; AST drop must not overflow"
    );
}

#[test]
fn accepted_near_limit_structure_traverses_full_pipeline_and_drops() {
    // §7 (semantic traversal + compiler traversal + AST destruction near the accepted boundary): a
    // structure just below the 256 syntactic-depth guard must be ACCEPTED and traverse the full
    // pipeline — parse, semantic analysis, const-eval, lowering — and have its AST dropped, all
    // without stack overflow. Run in a bounded-stack thread so any overflow surfaces here.
    let ok = in_bounded_stack(|| {
        // Deeply nested blocks (statement traversal), ~200 levels — accepted (blocks cost ~1 depth
        // unit per level, below the 256 guard); exercises deep sema + lowering recursion and AST drop.
        let blocks = compiles(&format!(
            "fn main() {{ {} let x = 1 {} }}",
            "if true { ".repeat(200),
            "}".repeat(200)
        ));
        // Deeply nested accepted expression (expression traversal). Parentheses cost several depth
        // units per level (nested parse_expr/parse_prefix), so fewer levels stay below the guard.
        let expr = compiles(&format!(
            "fn main() {{ let x = {}1 + 2{} }}",
            "(".repeat(60),
            ")".repeat(60)
        ));
        blocks && expr
    });
    assert!(
        ok,
        "an accepted near-limit structure must compile through lowering and drop without overflow"
    );
}

#[test]
fn accepted_below_limit_vs_rejected_above_limit() {
    // §7 (distinguish accepted-near-limit from rejected-above): the same block shape is accepted below
    // the guard and rejected (controlled S0007) above it.
    let (accepted, rejected) = in_bounded_stack(|| {
        let below = compiles(&format!(
            "fn main() {{ {} let x = 1 {} }}",
            "if true { ".repeat(200),
            "}".repeat(200)
        ));
        let (err, ids) = parse_ids(format!(
            "fn main() {{ {} let x = 1 {} }}",
            "if true { ".repeat(400),
            "}".repeat(400)
        ));
        (below, err && ids.iter().any(|i| i == "syntax:S0007"))
    });
    assert!(
        accepted,
        "a structure below the depth guard is accepted and compiles"
    );
    assert!(
        rejected,
        "a structure above the depth guard is rejected with a controlled S0007"
    );
}

/// `record B<T> { v: T }` plus a function whose parameter type is `B<…B<Int>…>` with `n` applications.
fn deep_type_signature(n: usize) -> String {
    format!(
        "record B<T> {{ v: T }}\nfn f(x: {}Int{}) {{ }}\nfn main() {{ }}",
        "B<".repeat(n),
        ">".repeat(n)
    )
}

/// A generic call whose explicit type argument is `B<…B<Int>…>` with `n` applications (turbofish).
fn deep_turbofish(n: usize) -> String {
    format!(
        "record B<T> {{ v: T }}\nfn id<T>(x: Int) -> Int {{ return x }}\nfn main() {{ let y = id::<{}Int{}>(1) }}",
        "B<".repeat(n),
        ">".repeat(n)
    )
}

#[test]
fn deep_type_applications_are_controlled_not_a_crash() {
    // Type applications recurse through the parser (`parse_type` ↔ the angle-bracket argument list), in
    // type position and inside a turbofish. Without the depth guard, ~100,000 levels overflowed the
    // stack and aborted the process; now they are a controlled S0007.
    for n in [5000usize, 200_000] {
        for (what, src) in [
            ("signature", deep_type_signature(n)),
            ("turbofish", deep_turbofish(n)),
        ] {
            let (err, ids) = in_bounded_stack(move || parse_ids(src));
            assert!(err, "{what} depth {n}: must be rejected");
            assert!(
                ids.iter().any(|i| i == "syntax:S0007"),
                "{what} depth {n}: {ids:?}"
            );
        }
    }
}

#[test]
fn type_application_depth_guard_exact_boundary() {
    // Every recursive descent counts toward MAX_SYNTAX_DEPTH = 256. A parameter type with n applications
    // occupies n + 1 levels (the applications plus `Int`) at item level: n = 255 is the deepest accepted
    // by the parser, n = 256 is S0007. Inside `main` the turbofish sits below three levels (block,
    // expression, prefix): n = 252 is accepted, n = 253 is S0007.
    for (what, ok, over) in [
        (
            "signature",
            deep_type_signature(255),
            deep_type_signature(256),
        ),
        ("turbofish", deep_turbofish(252), deep_turbofish(253)),
    ] {
        let (ok_ids, over_ids) = in_bounded_stack(move || (parse_ids(ok).1, parse_ids(over).1));
        assert!(
            ok_ids.is_empty(),
            "{what} at the boundary parses: {ok_ids:?}"
        );
        assert!(
            over_ids.iter().any(|i| i == "syntax:S0007"),
            "{what} one past the boundary: {over_ids:?}"
        );
    }
    // The deepest parser-accepted types are then rejected by semantic analysis with the application-depth
    // diagnostic (L4 = 32), without exhausting the stack.
    let (sig, turbo) = in_bounded_stack(|| {
        let sema_ids = |src: String| {
            let (_, parsed) = parse_source("t.pr", src);
            analyze(&parsed.program).diagnostics.semantic_ids()
        };
        (
            sema_ids(deep_type_signature(255)),
            sema_ids(deep_turbofish(252)),
        )
    });
    assert!(sig.iter().any(|i| i == "semantic:E0031"), "{sig:?}");
    assert!(turbo.iter().any(|i| i == "semantic:E0031"), "{turbo:?}");
}
