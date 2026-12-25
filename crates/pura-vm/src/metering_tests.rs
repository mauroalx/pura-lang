//! The step-accounting contract at every point where the counter is charged, read or handed over: one program per
//! family of points, each proving which mechanism ran (the test-only path counters) and checked against the exact
//! contract of finite execution:
//!
//! - ordinary execution counts nothing (the counter the run ends with is zero);
//! - the minimal budget is exact (success at `N` with the counter at `N`, the ordinary result and output);
//! - **every** budget below `N` is refused with `StepBudgetExceeded` carrying that budget, with an output that is a
//!   prefix of the full one, and with the counter at the failed charge's total (above the budget; the same total for
//!   every budget from the previous total up to this one minus one).
//!
//! The expected `N` of each program is a constant measured on the reference build (the general dispatch only), not
//! derived from the implementation under test.

use pura_bytecode::{verify, BytecodeModule, FuncIdx};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::exec::{INTEGRATED, PROVEN, REGION};
use crate::{Limits, NativeHost, StepBudget, StepPolicy};

fn finite(n: u64) -> Limits {
    Limits {
        steps: StepPolicy::Finite(StepBudget::new(n).expect("within the supported budget")),
        ..Limits::default()
    }
}

fn compile(src: &str) -> BytecodeModule {
    let (_, parsed) = parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
    let a = analyze(&parsed.program);
    assert!(
        !a.diagnostics.has_errors(),
        "analysis: {:?}\n{src}",
        a.diagnostics.semantic_ids()
    );
    let model = a.model.expect("valid model");
    let consts = evaluate_consts(&parsed.program, &model);
    assert!(!consts.diagnostics.has_errors(), "const-eval: {src}");
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    assert!(!r.diagnostics.has_errors(), "lower: {src}");
    r.module
}

/// Everything observable of one run, with the mechanism counters that prove which paths it took.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Run {
    /// `Debug` of the result (errors include their payload).
    result: String,
    output: String,
    /// The step counter the run ended with.
    steps: u64,
    /// Objects live after teardown.
    live: u32,
    /// Integrated (calls, returns).
    integrated: (u64, u64),
    /// Integrated (calls, returns) covered by load-time evidence (the fast transitions).
    proven: (u64, u64),
    /// Instructions run inside homogeneous regions, as (constants, moves).
    region: (u64, u64),
    /// Extension-tier operations entered, per family.
    ext: [u64; crate::ext::FAMILIES],
}

fn run(m: &BytecodeModule, limits: &Limits) -> Run {
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(m, &reg).unwrap_or_else(|e| panic!("verifies: {e:?}"));
    let main = m
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main") as u32;
    let mut out: Vec<u8> = Vec::new();
    INTEGRATED.with(|c| c.set((0, 0)));
    PROVEN.with(|c| c.set((0, 0)));
    REGION.with(|c| c.set((0, 0)));
    crate::ext::EXECUTED.with(|c| c.set([0; crate::ext::FAMILIES]));
    let res = crate::exec::execute(&v, &host, FuncIdx(main), &[], &mut out, limits);
    Run {
        result: format!("{res:?}"),
        output: String::from_utf8(out).expect("utf-8"),
        steps: crate::exec::test_hooks::last_steps(),
        live: crate::exec::test_hooks::last_live(),
        integrated: INTEGRATED.with(std::cell::Cell::get),
        proven: PROVEN.with(std::cell::Cell::get),
        region: REGION.with(std::cell::Cell::get),
        ext: crate::ext::EXECUTED.with(std::cell::Cell::get),
    }
}

/// The contract of the module doc for `src`, whose minimal budget is `n`. Returns the ordinary run and the run at `n`
/// (for the caller's mechanism assertions).
fn assert_step_contract(src: &str, n: u64, what: &str) -> (Run, Run) {
    let m = compile(src);
    let ordinary = run(&m, &Limits::default());
    assert_eq!(
        ordinary.steps, 0,
        "{what}: ordinary execution counts nothing"
    );
    assert_eq!(ordinary.live, 0, "{what}: objects left (ordinary)");
    let at = run(&m, &finite(n));
    assert_eq!(
        (&at.result, &at.output),
        (&ordinary.result, &ordinary.output),
        "{what}: the outcome at the minimal budget {n}"
    );
    assert_eq!(at.steps, n, "{what}: the counter at the minimal budget");
    assert_eq!(at.live, 0, "{what}: objects left (finite)");
    assert_eq!(
        (at.integrated, at.proven, at.region, at.ext),
        (
            ordinary.integrated,
            ordinary.proven,
            ordinary.region,
            ordinary.ext
        ),
        "{what}: both modes take the same paths"
    );
    let mut totals: Vec<u64> = Vec::new();
    for b in 0..n {
        let r = run(&m, &finite(b));
        assert!(
            r.result
                .contains(&format!("StepBudgetExceeded {{ max: {b} }}")),
            "{what}: budget {b} of {n}: {}",
            r.result
        );
        assert!(
            ordinary.output.starts_with(&r.output),
            "{what}: budget {b}: output {:?} is not a prefix of {:?}",
            r.output,
            ordinary.output
        );
        assert!(
            r.steps > b,
            "{what}: budget {b}: the failed charge's total is {}",
            r.steps
        );
        assert_eq!(r.live, 0, "{what}: budget {b}: objects left");
        totals.push(r.steps);
    }
    // The totals are the prefix sums of the program's charges: non-decreasing in the budget, the same for every budget a
    // charge fails under, and the last one is the minimal budget itself (the last charge, had it been accepted).
    for (b, &t) in totals.iter().enumerate() {
        assert!(
            t <= n,
            "{what}: budget {b}: total {t} above the minimal budget"
        );
        for (b2, &other) in totals.iter().enumerate().take(t as usize).skip(b) {
            assert_eq!(
                other, t,
                "{what}: budgets {b} and {b2} fail at the same charge"
            );
        }
    }
    assert_eq!(
        totals.last().copied().unwrap_or(n),
        n,
        "{what}: the last charge"
    );
    (ordinary, at)
}

const DIRECT: &str = "fn add3(a: Int, b: Int, c: Int) -> Int {\n    return a + b + c\n}\n\nfn main() {\n    var s = 0\n    var i = 0\n    while i < 5 {\n        s = add3(s, i, 1)\n        i = i + 1\n    }\n    print(s)\n}\n";
const INDIRECT: &str = "fn mul(a: Int, b: Int) -> Int {\n    return a * b\n}\n\nfn pick<T>(a: T, b: T) -> T {\n    return b\n}\n\nfn main() {\n    let f: fn(Int, Int) -> Int = mul\n    let k = 3\n    let g: fn(Int, Int) -> Int = fn(x: Int, y: Int) -> Int { return x + y + k }\n    let p: fn(Int, Int) -> Int = pick::<Int>\n    var s = 1\n    var i = 1\n    while i < 5 {\n        s = f(s, i) + g(s, i) + p(s, i)\n        i = i + 1\n    }\n    print(s)\n}\n";
const REGIONS: &str = "fn main() {\n    var a = 1\n    var b = 2\n    var c = 3\n    var d = 4\n    var e = 5\n    var f = 6\n    var t1 = a\n    var t2 = b\n    var t3 = c\n    var t4 = d\n    var t5 = e\n    var t6 = f\n    a = t6\n    b = t5\n    c = t4\n    d = t3\n    e = t2\n    f = t1\n    print(a, b, c, d, e, f, t1 + t2 + t3 + t4 + t5 + t6)\n}\n";
const UNWIND: &str = "fn boom(a: Int, b: Int) -> Int {\n    defer { print(\"inner\", a) }\n    var i = 0\n    var s = 0\n    while i < 3 {\n        s = s + i\n        i = i + 1\n    }\n    return s + a / b\n}\n\nfn main() {\n    defer { print(\"outer\") }\n    print(\"start\")\n    print(boom(10, 0))\n}\n";
const EXTENSION: &str = "fn main() {\n    let xs: List<Int> = [1, 2, 3]\n    let m: Map<Int, Int> = [1: 5, 2: 6]\n    var s = 0\n    var j = 0\n    while j < 4 {\n        s = s + xs.len() + xs[j % 3]\n        if m.contains_key(j) { s = s + m[j] }\n        j = j + 1\n    }\n    print(s)\n}\n";
const MIX: &str = "record P { x: Int, y: Int }\n\nfn add3(a: Int, b: Int, c: Int) -> Int {\n    return a + b + c\n}\n\nfn same<T>(a: T) -> T {\n    return a\n}\n\nfn fact(n: Int) -> Int {\n    if n < 2 { return 1 }\n    return n * fact(n - 1)\n}\n\nfn main() {\n    defer { print(\"done\") }\n    let xs: List<Int> = [4, 5, 6]\n    let f: fn(Int, Int, Int) -> Int = add3\n    let k = 2\n    let g: fn(Int) -> Int = fn(x: Int) -> Int { return x * k }\n    var p = P { x: 1, y: 2 }\n    var s = 0\n    var i = 0\n    while i < 3 {\n        s = s + add3(i, p.x, p.y) + f(i, i, i) + g(i) + xs[i] + xs.len() + same::<Int>(i)\n        p.x = p.x + 1\n        if s > 20 { print(\"big\", s) }\n        i = i + 1\n    }\n    print(s, fact(5), p.x == 4, 1.5 + 2.0)\n}\n";

/// Direct calls with three arguments and their returns, on the fast transitions (the driver's own charges: the call's
/// step, its argument window, the return's step).
#[test]
fn direct_calls_and_returns_on_the_fast_transitions_have_the_exact_step_contract() {
    let (_, at) = assert_step_contract(DIRECT, 80, "direct");
    assert_eq!(at.output, "15\n");
    assert_eq!(at.proven, (5, 5), "five fast calls and returns");
    assert_eq!(at.integrated, (5, 5), "nothing took the general call path");
}

/// Indirect calls through a function value, a closure and a generic function value (the driver's step for the
/// instruction, then the argument window and type arguments inside the call), with integrated returns.
#[test]
fn indirect_calls_have_the_exact_step_contract() {
    let (_, at) = assert_step_contract(INDIRECT, 140, "indirect");
    assert_eq!(at.output, "616\n");
    // Twelve indirect calls; the eight returns of the plain function and of the closure are integrated (the generic
    // function's return is resolved per activation, on the general path).
    assert_eq!(at.integrated, (0, 8), "integrated returns: {at:?}");
}

/// Runs of constants and of scalar moves executed by the out-of-line region helpers (each instruction charged there).
#[test]
fn homogeneous_regions_have_the_exact_step_contract() {
    let (_, at) = assert_step_contract(REGIONS, 38, "regions");
    assert_eq!(at.output, "6 5 4 3 2 1 21\n");
    assert!(
        at.region.0 >= 4 && at.region.1 >= 5,
        "both region kinds ran: {at:?}"
    );
}

/// An error raised by a simple instruction after other simple instructions of the same frame, followed by the
/// cleanups of two frames: the steps of the unwinding continue from the exact count at the error.
#[test]
fn an_error_in_a_simple_instruction_hands_the_exact_count_to_the_unwinding() {
    let (ordinary, at) = assert_step_contract(UNWIND, 48, "unwind");
    assert_eq!(at.output, "start\ninner 10\nouter\n");
    assert!(
        ordinary.result.contains("DivByZero") && !ordinary.result.contains("StepBudgetExceeded"),
        "{}",
        ordinary.result
    );
    // One step below, the budget ends the unwinding itself (after both cleanups printed).
    let m = compile(UNWIND);
    let below = run(&m, &finite(47));
    assert_eq!(below.output, "start\ninner 10\nouter\n");
    assert!(below.result.contains("DivByZero"), "{}", below.result);
}

/// Extension-tier operations (the instruction's step at the tier's entry, then the operation's own charges).
#[test]
fn extension_operations_have_the_exact_step_contract() {
    let (_, at) = assert_step_contract(EXTENSION, 101, "extension");
    assert_eq!(at.output, "30\n");
    assert!(
        at.ext[usize::from(crate::ext::FAM_COLL)] >= 4
            && at.ext[usize::from(crate::ext::FAM_MEMBER)] >= 4,
        "both families ran in the extension tier: {at:?}"
    );
}

/// Every transition in one program: fast and checked calls, recursion, indirect calls, a closure, a generic call
/// (general path), record fields, extension operations, natives with output, and a cleanup at the end.
#[test]
fn a_program_mixing_every_transition_has_the_exact_step_contract() {
    let (_, at) = assert_step_contract(MIX, 248, "mix");
    assert_eq!(at.output, "big 29\nbig 57\n57 120 true 3.5\ndone\n");
    assert!(
        at.proven.0 >= 3 && at.proven.1 >= 3,
        "fast transitions ran: {at:?}"
    );
    assert!(
        at.ext.iter().sum::<u64>() >= 6,
        "extension operations ran: {at:?}"
    );
}

/// A fast call refused by both limits at once is refused by the step budget: the call's step and its argument window
/// are charged before the frame is admitted. The call that the depth limit refuses has three arguments, so the last
/// charge accepted before that refusal is its three-step argument window: each of the three budgets below the count at
/// the refusal fails at that same charge (with the budget's error, never the depth's), and the budget below those
/// fails at the call's own step.
#[test]
fn a_fast_call_charges_its_steps_before_the_frame_is_admitted() {
    let m = compile(
        "fn down(a: Int, b: Int, c: Int) -> Int {\n    return down(a + 1, b, c)\n}\n\nfn main() {\n    print(down(0, 1, 2))\n}\n",
    );
    let depth = |steps: StepPolicy| Limits {
        steps,
        max_call_depth: 6,
        ..Limits::default()
    };
    let free = run(&m, &depth(finite(1_000_000).steps));
    assert!(
        free.result.contains("CallDepthExceeded { max: 6 }"),
        "{}",
        free.result
    );
    assert!(free.proven.0 >= 4, "the calls are fast: {free:?}");
    let at = free.steps;
    // Exactly the count at the refusal: the depth limit still decides.
    let exact = run(&m, &depth(finite(at).steps));
    assert!(
        exact.result.contains("CallDepthExceeded { max: 6 }"),
        "{}",
        exact.result
    );
    assert_eq!(exact.steps, at);
    // The refused call's argument window (three steps) is the last charge before the refusal.
    for b in [at - 1, at - 2, at - 3] {
        let below = run(&m, &depth(finite(b).steps));
        assert!(
            below
                .result
                .contains(&format!("StepBudgetExceeded {{ max: {b} }}")),
            "budget {b}: {}",
            below.result
        );
        assert_eq!(below.steps, at, "budget {b}: the argument window's total");
        // The path counter is incremented after the charges: the refused call is the one fast call not counted.
        assert_eq!(below.proven.0 + 1, free.proven.0, "budget {b}: same path");
    }
    // One below those: the refused call's own step.
    let step = run(&m, &depth(finite(at - 4).steps));
    assert!(
        step.result
            .contains(&format!("StepBudgetExceeded {{ max: {} }}", at - 4)),
        "{}",
        step.result
    );
    assert_eq!(step.steps, at - 3, "the call's own step");
}
