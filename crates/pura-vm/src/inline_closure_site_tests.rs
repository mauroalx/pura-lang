//! Inlining a call through a function value whose target is statically known (`pura_compile`, rule K
//! in `inline.rs`). Each program is lowered with rule K enabled and disabled (`set_closure_inlining_for_tests`; the leaf
//! rule stays on in both) and run in the same binary, in the extension tier and in the general dispatch. Required:
//! equal result, output and live objects at teardown; the rule ran (path counter, and no `CallIndirect` left at the
//! site); the heap limits (objects, bytes) have the same exact boundary (the closure instance is still created; only the
//! call protocol disappears); the step totals differ exactly by the specified rule. Negative cases prove each K
//! criterion excludes what it must (callee written twice, closure made in a loop, binding closed in a loop, reference
//! capture, non-scalar body, value capture rewritten after creation).

use pura_bytecode::{verify, BytecodeModule, FuncIdx, Instr};
use pura_compile::{
    evaluate_consts, lower_module, set_closure_inlining_for_tests, set_i6_rules_for_tests,
    take_closure_census_for_tests, take_closure_sites_for_tests,
};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::{Limits, NativeHost, StepBudget, StepPolicy};

/// Restores the rule-K switch and the tier/shadow switches when dropped (also when an assertion unwinds).
struct Restore;
impl Drop for Restore {
    fn drop(&mut self) {
        set_closure_inlining_for_tests(true);
        crate::ext::GENERAL_ONLY.with(|g| g.set(false));
        crate::exec::NO_SHADOW.with(|c| c.set(false));
    }
}

/// Rule I6 refinements A, B and C only (rule E, the residue clears, off); every rule is restored when dropped.
struct RulesWithoutE;
impl RulesWithoutE {
    fn set() -> RulesWithoutE {
        set_i6_rules_for_tests(7);
        RulesWithoutE
    }
}
impl Drop for RulesWithoutE {
    fn drop(&mut self) {
        set_i6_rules_for_tests(15);
    }
}

/// Lowers `src` with rule K on or off; returns the module and the number of sites rule K inlined.
fn lower(src: &str, k: bool) -> (BytecodeModule, u64) {
    let _g = Restore;
    set_closure_inlining_for_tests(k);
    let _ = take_closure_sites_for_tests();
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
    (r.module, take_closure_sites_for_tests())
}

/// The rule-K decision for each `CallIndirect` site of `src` (rule K on): `(function name, decision)` in site order.
fn census(src: &str) -> Vec<(String, String)> {
    let _ = take_closure_census_for_tests();
    let (m, _) = lower(src, true);
    take_closure_census_for_tests()
        .into_iter()
        .map(|(f, _, d)| (m.functions[f].name.clone(), d))
        .collect()
}

fn finite(n: u64) -> StepPolicy {
    StepPolicy::Finite(StepBudget::new(n).expect("within the supported budget"))
}

#[derive(Debug, PartialEq, Eq, Clone)]
struct Outcome {
    result: String,
    output: String,
    live: Option<u32>,
}

/// One run; `general` forces the general dispatch, `lean` disables the shadow (lean entry paths).
fn run_t(m: &BytecodeModule, limits: &Limits, general: bool, lean: bool) -> Outcome {
    let _g = Restore;
    crate::ext::GENERAL_ONLY.with(|g| g.set(general));
    crate::exec::NO_SHADOW.with(|c| c.set(lean));
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(m, &reg).unwrap_or_else(|e| panic!("verifies: {e:?}"));
    let main = m
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main") as u32;
    let mut out: Vec<u8> = Vec::new();
    crate::exec::test_hooks::LAST_LIVE.with(|l| l.set(None));
    let res = crate::exec::execute_value(&v, &host, FuncIdx(main), &[], &mut out, limits);
    Outcome {
        result: format!("{res:?}"),
        output: String::from_utf8(out).expect("utf-8"),
        live: crate::exec::test_hooks::LAST_LIVE.with(std::cell::Cell::get),
    }
}

/// All three execution configurations agree; returns their common outcome.
fn run(m: &BytecodeModule, limits: &Limits, what: &str) -> Outcome {
    let e = run_t(m, limits, false, false);
    let g = run_t(m, limits, true, false);
    let l = run_t(m, limits, false, true);
    assert_eq!(e, g, "{what}: extension and general tiers differ");
    assert_eq!(e, l, "{what}: lean run differs");
    e
}

/// The smallest value of `set(limits, x)` under which the program gives `reference`, by binary search in `[0, hi]`.
fn boundary(
    m: &BytecodeModule,
    reference: &Outcome,
    hi: u64,
    set: &dyn Fn(&mut Limits, u64),
) -> u64 {
    let ok = |x: u64| {
        let mut l = Limits::default();
        set(&mut l, x);
        run_t(m, &l, false, false) == *reference
    };
    assert!(ok(hi), "completes at the upper bound");
    let (mut lo, mut hi) = (0u64, hi);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if ok(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

fn steps(m: &BytecodeModule, r: &Outcome) -> u64 {
    boundary(m, r, 1 << 24, &|l, x| l.steps = finite(x))
}

fn indirect_calls(m: &BytecodeModule) -> usize {
    m.functions
        .iter()
        .flat_map(|f| f.code.iter())
        .filter(|i| matches!(i, Instr::CallIndirect { .. }))
        .count()
}

/// The equivalence battery for a program rule K inlines `sites` sites of: same outcome (three configurations), same
/// heap-limit boundaries. Returns (on, off, outcome).
fn equivalent(src: &str, sites: u64) -> (BytecodeModule, BytecodeModule, Outcome) {
    let (on, k_on) = lower(src, true);
    let (off, k_off) = lower(src, false);
    assert_eq!(k_off, 0, "rule K disabled inlines nothing");
    assert_eq!(k_on, sites, "sites inlined by rule K:\n{src}");
    assert_eq!(
        indirect_calls(&off) - indirect_calls(&on),
        sites as usize,
        "each inlined site removed one CallIndirect"
    );
    let r_on = run(&on, &Limits::default(), "rule K on");
    let r_off = run(&off, &Limits::default(), "rule K off");
    assert_eq!(r_on, r_off, "rule K changes an observable:\n{src}");
    assert_eq!(r_on.live, Some(0), "objects left at teardown");
    if r_on.result.starts_with("Ok") {
        let objs = |l: &mut Limits, x: u64| l.max_objects = x as u32;
        let bytes = |l: &mut Limits, x: u64| l.max_heap_bytes = x;
        assert_eq!(
            boundary(&on, &r_on, 1 << 16, &objs),
            boundary(&off, &r_off, 1 << 16, &objs),
            "object-limit boundary"
        );
        assert_eq!(
            boundary(&on, &r_on, 1 << 24, &bytes),
            boundary(&off, &r_off, 1 << 24, &bytes),
            "heap-bytes boundary"
        );
    }
    (on, off, r_on)
}

/// The closure_long shape: a cell capture read through an open upvalue in a loop.
#[test]
fn closure_site_open_upvalue_read_is_inlined_with_equal_observables_and_the_step_rule() {
    let src = "fn main() {\n var total = 0\n let bump = fn(x: Int) -> Int { return x + total }\n var i = 0\n var acc = 0\n while i < 40 { total = total + 1\n acc = acc + bump(i)\n i = i + 1 }\n print(total, acc)\n}\n";
    let (on, off, r) = equivalent(src, 1);
    assert_eq!(r.output, "40 1600\n");
    // Step rule (independent of the implementation): per call the call path charges CallIndirect (1) + argc (1) + the
    // body (GetUpval 1, IntArith 1) + Return (1) = 5; the inlined site charges Move (the read, 1) + IntArith (1) + the
    // result Move (1) = 3.
    let s_on = steps(&on, &r);
    let s_off = steps(&off, &r);
    assert_eq!(
        s_off - s_on,
        40 * (5 - 3),
        "step rule (on {s_on}, off {s_off})"
    );
}

/// A cell written by the inlined body (`SetUpval` → `Move v <- src`) and by a non-inlined holder of the same upvalue
/// (an escaping closure called through a parameter), interleaved: every write is visible to every reader.
#[test]
fn closure_site_shared_mutation_through_inlined_and_called_holders_is_visible() {
    // `inc` is inlined (its writes go to `n`'s register); `dbl` has two definitions (data-dependent), so its site keeps
    // the call and reaches `n` through the shared open upvalue. Each must observe the other's writes.
    let src = "fn main() {\n var n = 0\n var t = 3\n t = t * t\n let inc = fn() -> Int { n = n + 1\n return n }\n var dbl = fn() -> Int { n = n * 2\n return n }\n if t > 5 { dbl = fn() -> Int { n = n * 3\n return n } }\n var i = 0\n var s = 0\n while i < 10 { s = s + inc()\n s = s + dbl()\n n = n - 1\n i = i + 1 }\n print(n, s)\n}\n";
    let (_, _, r) = equivalent(src, 1);
    assert!(r.result.starts_with("Ok"), "{r:?}");
}

/// A closure that escapes through a function parameter while another holder of the same cell is inlined: the escaped
/// holder's writes (a real call) and the inlined writes share one variable. Whether the inlined site qualifies depends
/// on rule I6 (the escaping argument is a reference in a call window), so only equivalence is required here.
#[test]
fn closure_site_escape_through_a_parameter_keeps_shared_mutation() {
    let src = "fn call(f: fn() -> Int) -> Int { return f() }\nfn main() {\n var n = 0\n let inc = fn() -> Int { n = n + 1\n return n }\n let dbl = fn() -> Int { n = n * 2\n return n }\n var i = 0\n var s = 0\n while i < 10 { s = s + inc()\n s = s + call(dbl)\n n = n - 1\n i = i + 1 }\n print(n, s)\n}\n";
    let (_, k_on) = lower(src, true);
    assert!(k_on <= 1, "at most the direct site of inc");
    let (_, _, r) = equivalent(src, k_on);
    assert!(r.result.starts_with("Ok"), "{r:?}");
}

/// A value capture (`let` binding copied at creation) and a plain function value (`MakeFunc`) are both static targets.
#[test]
fn closure_site_value_capture_and_plain_function_value_are_inlined() {
    let src = "fn sq(x: Int) -> Int { return x * x }\nfn main() {\n let k = 7\n let f = fn(x: Int) -> Int { return x + k }\n let g = sq\n var i = 0\n var s = 0\n while i < 20 { s = s + f(i) + g(i)\n i = i + 1 }\n print(s)\n}\n";
    let (_, _, r) = equivalent(src, 2);
    assert_eq!(
        r.output,
        format!("{}\n", (0..20).map(|i| i + 7 + i * i).sum::<i64>())
    );
}

/// The closure escapes after inlined calls: it is returned and called later, after the frame closed the upvalue; the
/// closed cell holds the last value written by the inlined code.
#[test]
fn closure_site_escaping_closure_sees_the_closed_cell_after_inlined_writes() {
    let src = "fn mk() -> fn() -> Int {\n var c = 0\n let step = fn() -> Int { c = c + 3\n return c }\n var i = 0\n while i < 5 { step()\n i = i + 1 }\n return step\n}\nfn main() {\n let f = mk()\n print(f(), f())\n}\n";
    let (_, _, r) = equivalent(src, 1);
    assert_eq!(r.output, "18 21\n");
}

/// An error raised by inlined closure code: same error kind, located at the closure's expression.
#[test]
fn closure_site_overflow_in_inlined_closure_code_is_the_same_error() {
    let src = "fn main() {\n var t = 9223372036854775800\n let f = fn(a: Int) -> Int { return a + t }\n var i = 0\n while i < 3 { print(f(i * 4))\n i = i + 1 }\n}\n";
    let (on, _) = lower(src, true);
    let (off, _) = lower(src, false);
    let r_on = run(&on, &Limits::default(), "on");
    let r_off = run(&off, &Limits::default(), "off");
    assert!(
        r_on.result.contains("IntOverflow") && r_off.result.contains("IntOverflow"),
        "{r_on:?} / {r_off:?}"
    );
    assert_eq!(r_on.output, r_off.output, "same output before the error");
    assert_eq!(r_on.live, r_off.live);
}

/// Negative cases: each violates one K criterion and must not be inlined (outcomes still equal). The closure created
/// inside the loop passes K1′ and is refused by I6 only (its temporary is a possible reference in the would-be window):
/// with rule E (residue clears) it is inlined, with the equivalence battery; without rule E it is refused.
#[test]
fn closure_site_criteria_exclude_unproven_targets() {
    let cases = [
        // K1: callee register written twice (a `var` holding a function).
        "fn main() {\n var t = 3\n t = t * t\n var f = fn(x: Int) -> Int { return x + 1 }\n if t > 5 { f = fn(x: Int) -> Int { return x + 2 } }\n var i = 0\n var s = 0\n while i < 5 { s = s + f(i)\n i = i + 1 }\n print(s)\n}\n",
        // K1: closure created inside the loop (not in the entry block).
        "fn main() {\n var t = 1\n var i = 0\n var s = 0\n while i < 5 { let f = fn(x: Int) -> Int { return x + t }\n s = s + f(i)\n i = i + 1 }\n print(s)\n}\n",
        // K3: captured binding declared in a loop (its upvalue is closed every iteration).
        "fn main() {\n var i = 0\n var s = 0\n while i < 5 { var c = i\n let f = fn() -> Int { return c }\n s = s + f()\n i = i + 1 }\n print(s)\n}\n",
        // K2: reference-typed capture.
        "fn main() {\n let xs: List<Int> = [4, 5]\n let f = fn(x: Int) -> Int { return x + xs[0] }\n var i = 0\n var s = 0\n while i < 5 { s = s + f(i)\n i = i + 1 }\n print(s)\n}\n",
        // K2: non-scalar result.
        "fn main() {\n let f = fn(x: Int) -> String { return \"s\" }\n var i = 0\n while i < 3 { print(f(i))\n i = i + 1 }\n}\n",
    ];
    {
        let _e = RulesWithoutE::set();
        for src in cases {
            equivalent(src, 0);
        }
    }
    for (n, src) in cases.iter().enumerate() {
        equivalent(src, u64::from(n == 1));
    }
}

/// K3 (a): the inlined body writes the shared cell (an inlined `SetUpval` is a write of the open register) and a holder
/// of the same cell that is NOT inlined (its site has two creations) reads it through the cell. Expected output computed
/// by hand: n = 5, 10, 15, 20; s = ((0+5)*10+5), ... = 67870.
#[test]
fn closure_site_inlined_cell_write_is_seen_by_a_non_inlined_holder() {
    let src = "fn main() {\n var n = 0\n var t = 3\n t = t * t\n let inc = fn() -> Int { n = n + 5\n return n }\n var rd = fn() -> Int { return n }\n if t > 5 { rd = fn() -> Int { return n + 0 } }\n var i = 0\n var s = 0\n while i < 4 { s = s + inc()\n s = s * 10 + rd()\n i = i + 1 }\n print(n, s)\n}\n";
    let c = census(src);
    assert_eq!(
        c,
        vec![
            ("main".to_string(), "inlined".to_string()),
            ("main".to_string(), "NoUniqueDefinition".to_string())
        ],
        "inc inlined, rd refused by K1′ (two creations reach its site)"
    );
    let (_, _, r) = equivalent(src, 1);
    assert_eq!(r.output, "20 67870\n", "rule K changes an observable");
}

/// K3 (b): a captured `var` declared in a loop body is a fresh binding per iteration (its upvalue is closed at each
/// declaration). Its closure is created in the loop, so rule K refuses the site already at K1 (the creation is not in the
/// entry block). The lowering never closes an upvalue whose closure was created in the entry block, so the K3 close
/// check (`CellClosed`) is only reachable with hand-built bytecode (`inline::closure_site_tests`, mutant `k_no_close`).
#[test]
fn closure_site_per_iteration_cells_are_refused_and_keep_their_own_values() {
    let src = "fn main() {\n var i = 0\n var s = 0\n var keep = fn() -> Int { return 0 }\n while i < 4 { var c = i * 3\n let f = fn() -> Int { c = c + 1\n return c }\n s = s + f()\n if i == 1 { keep = f }\n i = i + 1 }\n print(s, keep(), keep())\n}\n";
    let c = census(src);
    assert!(!c.is_empty(), "the fixture has indirect sites");
    assert!(
        c.iter().all(|(_, d)| d != "inlined"),
        "no site of a per-iteration cell is inlined: {c:?}"
    );
    let (_, _, r) = equivalent(src, 0);
    assert_eq!(r.output, "22 5 6\n");
}

/// K3 (c): an inlined site next to a strong and a weak reference to a heap value captured by another (refused) closure;
/// the outcome, output and teardown are identical with rule K on and off at EVERY object limit up to the boundary + 2
/// and at every heap-byte limit in a window around the boundary (not only at the boundary).
#[test]
fn closure_site_weak_and_strong_references_under_limit_sweeps_are_identical() {
    let src = "fn main() {\n var xs: List<Int> = [1, 2, 3]\n let w = weak(xs)\n var n = 0\n let keep = fn() -> Int { return xs.len() }\n let inc = fn(x: Int) -> Int { n = n + x\n return n }\n var i = 0\n var s = 0\n while i < 6 { s = s + inc(i) + keep()\n if i == 3 { xs = [9] }\n i = i + 1 }\n print(n, s, w.upgrade())\n}\n";
    let c = census(src);
    assert_eq!(
        c,
        vec![
            ("main".to_string(), "inlined".to_string()),
            ("main".to_string(), "BodyIneligible".to_string())
        ],
        "inc inlined, keep (heap capture, member call) refused by K2"
    );
    let (on, off, r) = equivalent(src, 1);
    assert!(r.result.starts_with("Ok"), "{r:?}");
    let objs = |l: &mut Limits, x: u64| l.max_objects = x as u32;
    let bytes = |l: &mut Limits, x: u64| l.max_heap_bytes = x;
    let bo = boundary(&on, &r, 1 << 16, &objs);
    assert!(bo >= 2, "the fixture allocates objects");
    for x in 0..=bo + 2 {
        let mut l = Limits::default();
        objs(&mut l, x);
        assert_eq!(
            run_t(&on, &l, false, false),
            run_t(&off, &l, false, false),
            "objects = {x}"
        );
    }
    let bb = boundary(&on, &r, 1 << 24, &bytes);
    for x in bb.saturating_sub(512)..=bb + 16 {
        let mut l = Limits::default();
        bytes(&mut l, x);
        assert_eq!(
            run_t(&on, &l, false, false),
            run_t(&off, &l, false, false),
            "heap bytes = {x}"
        );
    }
}

/// K1′: a closure created inside a loop (a fresh instance per iteration, capturing a cell opened once) and a closure
/// created before a branch are both inlined; hand-computed output. Without rule E the loop's site is refused by I6;
/// with rule E (residue clears) both sites are inlined, with the equivalence battery.
#[test]
fn closure_site_closure_created_in_a_loop_is_inlined_per_iteration() {
    let src = "fn main() {\n var n = 0\n var t = 3\n t = t * t\n var f = fn(x: Int) -> Int { return x + n }\n if t > 5 { n = 2 }\n var i = 0\n var s = 0\n while i < 6 { let g = fn(x: Int) -> Int { n = n + x\n return n }\n s = s + g(i) + f(i)\n i = i + 1 }\n print(n, s)\n}\n";
    {
        let _e = RulesWithoutE::set();
        let c = census(src);
        // The loop's `g` site passes K1′ (the refusal is the later I6 check: the closure's temporary is a possible
        // reference in the would-be inlined window, flow-insensitively; a K1′ refusal would read NoUniqueDefinition or
        // NotACreation); `f` is inlined.
        assert_eq!(
            c,
            vec![
                ("main".to_string(), "I6Reference".to_string()),
                ("main".to_string(), "inlined".to_string())
            ],
            "g resolved by K1′ and refused by I6, f inlined"
        );
        let (_, _, r) = equivalent(src, 1);
        assert_eq!(r.output, "17 109\n", "rule K changes an observable");
    }
    let c = census(src);
    assert_eq!(
        c,
        vec![
            ("main".to_string(), "inlined".to_string()),
            ("main".to_string(), "inlined".to_string())
        ],
        "with rule E, g's residue is cleared and both sites are inlined"
    );
    let (_, _, r) = equivalent(src, 2);
    assert_eq!(r.output, "17 109\n", "rule K changes an observable");
}

/// K2u: a `Unit`-result closure site that is inlined writes `Unit` (equivalence), and the `Unit` constant is added to
/// the pool only then: a module whose `Unit` closure site is refused keeps exactly the pool it has with rule K off.
#[test]
fn closure_site_unit_body_interns_the_unit_constant_only_when_inlined() {
    let inlined = "fn main() {\n var n = 0\n let inc = fn(x: Int) { n = n + x }\n var i = 0\n while i < 5 { inc(i)\n i = i + 1 }\n print(n)\n}\n";
    let (on, k) = lower(inlined, true);
    let (off, _) = lower(inlined, false);
    assert_eq!(k, 1, "the Unit site is inlined");
    let unit = |m: &BytecodeModule| {
        m.consts
            .entries()
            .iter()
            .filter(|c| matches!(c, pura_bytecode::Const::Unit))
            .count()
    };
    assert_eq!(unit(&on), 1, "the inlined return needs the Unit constant");
    let (_, _, r) = equivalent(inlined, 1);
    assert_eq!(r.output, "10\n");
    // Two creations reach the site: refused by K1′; the pool must be the rule-K-off pool.
    let refused = "fn main() {\n var n = 0\n var t = 3\n t = t * t\n var inc = fn(x: Int) { n = n + x }\n if t > 5 { inc = fn(x: Int) { n = n + 2 * x } }\n var i = 0\n while i < 5 { inc(i)\n i = i + 1 }\n print(n)\n}\n";
    let (on, k) = lower(refused, true);
    let (off2, _) = lower(refused, false);
    assert_eq!(k, 0, "refused");
    assert_eq!(
        on.consts.entries(),
        off2.consts.entries(),
        "a refused Unit site leaves the pool unchanged"
    );
    let _ = off;
}

/// Rule E's step guard applies to rule-K sites. `h` (one argument: the indirect call
/// saves `CallIndirect` 1 + argc 1 + `Return` 1 = 3 steps) returns from a register other than the site's result
/// register (one result `Move`), so up to two clears are admitted and three or four would add steps (refused by the
/// guard; more than four by the clear limit). A 1–7-string `print` window family overlaps a growing number of `h`'s
/// non-argument registers: every inlined size has `steps_on <= steps_off`, every kept site is an `I6Reference`
/// refusal, and the family contains both.
#[test]
fn closure_site_a_site_whose_clears_add_steps_keeps_the_indirect_call() {
    let mk = |n: usize| {
        let strings: Vec<String> = (0..n).map(|i| format!("\"s{i}\"")).collect();
        format!(
            "fn main() {{\n    let h = fn(a: Int) -> Int {{\n        let b = a + 1\n        let c = b + 2\n        let d = c + 3\n        let e = d + 4\n        return e\n    }}\n    var i = 0\n    var s = 0\n    while i < 3 {{\n        print({})\n        s = s + h(i)\n        i = i + 1\n    }}\n    print(s)\n}}\n",
            strings.join(", ")
        )
    };
    let mut seen = Vec::new();
    for n in 1..=7usize {
        let src = mk(n);
        let (on, _) = lower(&src, true);
        let (off, _) = lower(&src, false);
        assert_eq!(indirect_calls(&off), 1, "{n} strings: one indirect site");
        let r_on = run(&on, &Limits::default(), "rule K on");
        let r_off = run(&off, &Limits::default(), "rule K off");
        assert_eq!(r_on, r_off, "{n} strings: same outcome");
        assert_eq!(
            r_on.output.lines().last(),
            Some("33"),
            "{n} strings: h(i) = i + 10 summed over i < 3"
        );
        let inlined = indirect_calls(&on) == 0;
        let (son, soff) = (steps(&on, &r_on), steps(&off, &r_off));
        eprintln!("KGUARD strings={n} inlined={inlined} steps on={son} off={soff}");
        assert!(
            son <= soff,
            "{n} strings: an admitted rule-K inlining never adds steps ({son} > {soff})"
        );
        if !inlined {
            assert_eq!(
                census(&src),
                vec![("main".to_string(), "I6Reference".to_string())],
                "{n} strings: the kept site is an I6 refusal"
            );
        }
        seen.push(inlined);
    }
    assert!(seen.iter().any(|&s| s), "some window size is inlined");
    assert!(
        seen.iter().any(|&s| !s),
        "some window size (clears would add steps) keeps the indirect call"
    );
}

/// Production configuration (the compiled map match on): rule K's census and fusion on the
/// map workload shape with the leaf replaced by a value-capturing closure. Derived before running: the compiled match
/// leaves no `Option` temporary in the site's window, so the site is inlined with rules A–C alone and with every rule;
/// with the compiled form off, the `Option` temporary is a possible reference in the window (the leaf form's refusal,
/// `inline_typed_evidence_tests::option_result_kept_across_the_call_still_blocks_inlining`): an `I6Reference` refusal with rules A–C,
/// and inlined by rule E (residue clears) with every rule. The compiled form holds exactly one `MapMatch`, the generic
/// one none; every form gives the same observables as rule K off (equivalence battery).
#[test]
fn closure_site_census_and_fusion_with_the_compiled_map_match_on() {
    struct MmOn;
    impl Drop for MmOn {
        fn drop(&mut self) {
            pura_compile::set_map_match_for_tests(true);
        }
    }
    let _mm = MmOn;
    let src = "fn main() {\n    let m: Map<Int, Int> = [:]\n    var j = 0\n    while j < 64 {\n        m[j] = j\n        j = j + 1\n    }\n    let c = 12345\n    let f = fn(x: Int) -> Int { return (x * 1103515245 + c) % 2147483648 }\n    var x = 1\n    var s = 0\n    var i = 0\n    while i < 40 {\n        x = f(x)\n        match m.get(x % 128) {\n            Some(v) => { s = s + v }\n            None => { }\n        }\n        i = i + 1\n    }\n    print(x, s)\n}\n";
    let mm_count = |m: &BytecodeModule| {
        m.functions
            .iter()
            .flat_map(|f| f.code.iter())
            .filter(|i| matches!(i, Instr::MapMatch { .. }))
            .count()
    };
    let site = |d: &str| vec![("main".to_string(), d.to_string())];
    let mut outputs = Vec::new();
    for (mm, want_abc, want_all) in [
        (true, "inlined", "inlined"),
        (false, "I6Reference", "inlined"),
    ] {
        pura_compile::set_map_match_for_tests(mm);
        {
            let _e = RulesWithoutE::set();
            assert_eq!(census(src), site(want_abc), "rules A–C, compiled form {mm}");
        }
        assert_eq!(
            census(src),
            site(want_all),
            "every rule, compiled form {mm}"
        );
        let (on, off, r) = equivalent(src, 1);
        let want_mm = if mm { 1 } else { 0 };
        assert_eq!(
            (mm_count(&on), mm_count(&off)),
            (want_mm, want_mm),
            "compiled form {mm}"
        );
        outputs.push(r.output);
    }
    assert_eq!(
        outputs[0], outputs[1],
        "the compiled and generic forms agree"
    );
}
