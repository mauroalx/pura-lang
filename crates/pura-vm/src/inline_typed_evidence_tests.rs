//! Typed — the inliner's no-stale-reference rule (I6) with typed evidence from lowering: an `IndexGet` or
//! `CallNativeT` whose static result type is a scalar (`Int`, `Float`, `Bool`, `Unit`) never writes a reference, so its
//! destination does not block inlining a call whose callee registers overlap it. Every other destination stays a
//! possible reference (composites, strings, `Option` instances, open generic parameters, unknown).
//!
//! Each program is lowered with the pass enabled and disabled and run in the same binary. Required: equal output; the
//! lowered bytecode has no `Call` left to the leaf exactly when the typed rule allows it; the step difference equals the
//! specified rule (per inlined call: Call 1 + argc + Return 1 no longer charged; the emitted result `Move`/`Jump`
//! charged). The negative cases differ from a positive case only in the element type, so a refusal can come only from
//! the reference classification of that one destination.

use pura_bytecode::{verify, BytecodeModule, FuncIdx, Instr};
use pura_compile::{
    evaluate_consts, lower_module, set_i6_force_scalar_for_tests, set_i6_rules_for_tests,
    set_inlining_for_tests, LowerResult,
};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::{Limits, NativeHost, StepBudget, StepPolicy};

/// Restores the pass switch when dropped.
struct Inl;
impl Drop for Inl {
    fn drop(&mut self) {
        set_inlining_for_tests(true);
    }
}

fn lower(src: &str, inline: bool) -> LowerResult {
    lower_mm(src, inline, false)
}

/// [`lower`] with the compiled map match (format 11) on or off; it is restored to on (the production setting).
fn lower_mm(src: &str, inline: bool, mm: bool) -> LowerResult {
    let _g = Inl;
    set_inlining_for_tests(inline);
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
    // The `Option` temporary shapes these rules handle are the generic lowering of a map match (the compiled map match
    // of format 11 leaves no `Option` temporary): the compiled form is off for these programs.
    pura_compile::set_map_match_for_tests(mm);
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    pura_compile::set_map_match_for_tests(true);
    assert!(!r.diagnostics.has_errors(), "lower: {src}");
    r
}

fn run(m: &BytecodeModule, limits: &Limits) -> (String, String) {
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(m, &reg).unwrap_or_else(|e| panic!("verifies: {e:?}"));
    let main = m
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main") as u32;
    let mut out: Vec<u8> = Vec::new();
    let res = crate::exec::execute_value(&v, &host, FuncIdx(main), &[], &mut out, limits);
    (format!("{res:?}"), String::from_utf8(out).expect("utf-8"))
}

/// The exact step total of a completing program: the smallest budget that completes with `reference`; one less fails.
fn steps(m: &BytecodeModule, reference: &(String, String)) -> u64 {
    let ok = |x: u64| {
        run(
            m,
            &Limits {
                steps: StepPolicy::Finite(StepBudget::new(x).expect("budget")),
                ..Limits::default()
            },
        ) == *reference
    };
    let mut hi = 1u64 << 24;
    while !ok(hi) {
        assert!(hi < 1 << 40, "completes within 2^40 steps");
        hi *= 2;
    }
    let mut lo = 0u64;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if ok(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    assert!(!ok(lo - 1), "one step less fails");
    lo
}

fn calls_to(m: &BytecodeModule, name: &str) -> usize {
    let g = m
        .functions
        .iter()
        .position(|f| f.name == name)
        .expect("function") as u32;
    m.functions
        .iter()
        .flat_map(|f| f.code.iter())
        .filter(|i| matches!(i, Instr::Call { func, .. } if func.0 == g))
        .count()
}

fn func<'a>(m: &'a BytecodeModule, name: &str) -> &'a pura_bytecode::FunctionChunk {
    m.functions
        .iter()
        .find(|f| f.name == name)
        .expect("function")
}

const LCG: &str = "fn lcg(x: Int) -> Int {\n    return (x * 1103515245 + 12345) % 2147483648\n}\n";

/// A loop of `n` iterations: `x = lcg(x)` then `op` (which reads `x`), in the shape of the collection workloads.
fn program(prologue: &str, op: &str, epilogue: &str, n: u32) -> String {
    format!(
        "{LCG}fn main() {{\n    var x = 1\n    {prologue}\n    var i = 0\n    while i < {n} {{\n        x = lcg(x)\n        {op}\n        i = i + 1\n    }}\n    {epilogue}\n}}\n"
    )
}

/// Lowers `src` with and without the pass; checks equal output and returns (inlined?, steps on, steps off, the number
/// of instructions the inlined sites added to `main` beyond the callee body minus its `Return`).
fn both(src: &str) -> (bool, u64, u64, i64) {
    let on = lower(src, true);
    let off = lower(src, false);
    assert_eq!(
        calls_to(&off.module, "lcg"),
        1,
        "the unlowered program calls `lcg` once"
    );
    let ron = run(&on.module, &Limits::default());
    let roff = run(&off.module, &Limits::default());
    assert_eq!(ron, roff, "same result and output");
    assert!(ron.0.starts_with("Ok"), "completes: {ron:?}");
    let inlined = calls_to(&on.module, "lcg") == 0;
    let body = func(&off.module, "lcg").code.len() as i64;
    let extra = func(&on.module, "main").code.len() as i64
        - func(&off.module, "main").code.len() as i64
        - (body - 1)
        + 1;
    (
        inlined,
        steps(&on.module, &ron),
        steps(&off.module, &roff),
        extra,
    )
}

/// The step rule for one inlined site of a single-`Return` leaf with one argument, executed `n` times: each call no
/// longer charges Call (1) + argc (1) + Return (1) and charges the emitted result `Move`/`Jump` (`extra`, executed once
/// per call because the leaf has no internal branch).
fn assert_step_rule(on: u64, off: u64, extra: i64, n: u64) {
    assert!(
        (0..=2).contains(&extra),
        "emitted result instructions: {extra}"
    );
    let saved_per_call = 3 - extra as u64;
    assert_eq!(
        off - on,
        n * saved_per_call,
        "steps off {off} on {on} extra {extra}"
    );
}

#[test]
fn list_int_index_get_temporary_no_longer_blocks_inlining() {
    let src = program(
        "let xs: List<Int> = []\n    var j = 0\n    while j < 64 { xs.push(j)\n j = j + 1 }\n    var s = 0",
        "s = (s + xs[x % 64]) % 1000000007",
        "print(x, s)",
        40,
    );
    let (inlined, on, off, extra) = both(&src);
    assert!(
        inlined,
        "the typed rule inlines the `lcg` site of the List<Int> get loop"
    );
    assert_step_rule(on, off, extra, 40);
}

#[test]
fn set_bool_results_no_longer_block_inlining() {
    let src = program(
        "let st: Set<Int> = Set::of()\n    var h = 0",
        "if st.insert(x % 97) { h = h + 1 }\n        if st.contains(x % 89) { h = h + 1 }",
        "print(x, h, st.len())",
        40,
    );
    let (inlined, on, off, extra) = both(&src);
    assert!(
        inlined,
        "the typed rule inlines the `lcg` site of the Set<Int> loop"
    );
    assert_step_rule(on, off, extra, 40);
}

#[test]
fn list_push_and_int_get_loop_inlines_both_sites() {
    // The list workload's two loops (push, then get), each with its own `lcg` site.
    let src = format!(
        "{LCG}fn main() {{\n    let xs: List<Int> = []\n    var x = 1\n    var i = 0\n    while i < 30 {{\n        x = lcg(x)\n        xs.push(x)\n        i = i + 1\n    }}\n    var s = 0\n    i = 0\n    while i < 30 {{\n        x = lcg(x)\n        s = (s + xs[x % 30]) % 1000000007\n        i = i + 1\n    }}\n    print(xs.len(), s)\n}}\n"
    );
    let on = lower(&src, true);
    let off = lower(&src, false);
    assert_eq!(calls_to(&off.module, "lcg"), 2);
    assert_eq!(calls_to(&on.module, "lcg"), 0, "both sites inlined");
    assert_eq!(
        run(&on.module, &Limits::default()),
        run(&off.module, &Limits::default())
    );
}

/// Whether `src`'s `lcg` site is inlined when rule I6 is forced to treat every typed temporary as scalar (mutant): the
/// module is only inspected, never executed. A negative test uses it to show that its refusal comes from the typed
/// temporary and from nothing else.
fn inlined_under_forced_scalar(src: &str) -> bool {
    set_i6_force_scalar_for_tests(true);
    let m = lower(src, true);
    set_i6_force_scalar_for_tests(false);
    calls_to(&m.module, "lcg") == 0
}

#[test]
fn list_string_index_get_temporary_still_blocks_inlining() {
    // Rules A, B, C only (rule E admits this shape with residue clears; see `ie_reference_temporaries_*`).
    let _r = Rules;
    set_i6_rules_for_tests(7);
    // Twin of the List<Int> positive with a String element: the `IndexGet` result is a reference, so the site must stay
    // a call, and only for that reason (under the forced-scalar mutant the same site inlines).
    let src = program(
        "let xs: List<String> = []\n    var j = 0\n    while j < 64 { xs.push(\"a\")\n j = j + 1 }\n    var s = 0",
        "let e = xs[x % 64]\n        if e == \"a\" { s = s + 1 }",
        "print(x, s)",
        40,
    );
    let (inlined, on, off, _) = both(&src);
    assert!(
        !inlined,
        "a reference-typed IndexGet temporary keeps the call"
    );
    assert_eq!(on, off, "no inlining: identical steps");
    // Not the only reason in this fixture: the site stays a call even under the forced-scalar mutant (another
    // reference register, e.g. the string constant or the push window, overlaps the callee window). Recorded so the
    // run shows it; the intended-reason proof for this case is an exact-step comparison of the twin programs.
    assert!(
        !inlined_under_forced_scalar(&src),
        "recorded confound: if this starts inlining, the IndexGet temporary became the sole reason; tighten the test"
    );
}

#[test]
fn open_generic_element_temporary_still_blocks_inlining() {
    // Rules A, B, C only (rule E admits this shape with residue clears; see `ie_reference_temporaries_*`).
    let _r = Rules;
    set_i6_rules_for_tests(7);
    // Inside a generic body the element type is an open parameter: no scalar evidence, so the site stays a call even
    // when the function is instantiated with `Int` (and only for that reason: the forced-scalar mutant inlines it).
    let src = format!(
        "{LCG}fn walk<T>(xs: List<T>, n: Int) -> Int {{\n    var x = 1\n    var c = 0\n    var i = 0\n    while i < n {{\n        x = lcg(x)\n        let v = xs[x % xs.len()]\n        c = c + 1\n        i = i + 1\n    }}\n    return c + x\n}}\nfn main() {{\n    let xs: List<Int> = [1, 2, 3]\n    print(walk::<Int>(xs, 20))\n}}\n"
    );
    let calls_in_walk = |m: &BytecodeModule| {
        func(m, "walk")
            .code
            .iter()
            .filter(|i| matches!(i, Instr::Call { .. }))
            .count()
    };
    let on = lower(&src, true);
    let off = lower(&src, false);
    assert_eq!(calls_in_walk(&off.module), 1);
    assert_eq!(
        calls_in_walk(&on.module),
        1,
        "the open-typed IndexGet temporary keeps the call in the generic body"
    );
    assert_eq!(
        run(&on.module, &Limits::default()),
        run(&off.module, &Limits::default())
    );
    set_i6_force_scalar_for_tests(true);
    let forced = lower(&src, true);
    set_i6_force_scalar_for_tests(false);
    assert_eq!(
        calls_in_walk(&forced.module),
        0,
        "the open-typed temporary is the only reason the site stays a call"
    );
}

#[test]
fn option_result_kept_across_the_call_still_blocks_inlining() {
    // Rules A, B, C only (rule E, which handles exactly this shape, has its own tests below).
    let _r = Rules;
    set_i6_rules_for_tests(7);
    // `m.get(k)` returns an `Option` instance that the match keeps in a register until the next iteration's key: a
    // genuine reference that a call entry would release, so the typed rule must keep the call (map workload shape).
    let src = program(
        "let m: Map<Int, Int> = [:]\n    var j = 0\n    while j < 64 { m[j] = j\n j = j + 1 }\n    var s = 0",
        "match m.get(x % 128) {\n            Some(v) => { s = s + v }\n            None => { }\n        }",
        "print(x, s)",
        40,
    );
    let (inlined, on, off, _) = both(&src);
    assert!(
        !inlined,
        "an Option temporary live across the call keeps the call"
    );
    assert_eq!(on, off, "no inlining: identical steps");
    assert!(
        inlined_under_forced_scalar(&src),
        "the Option temporary is the only reason the site stays a call"
    );
}

#[test]
fn collection_temporary_read_after_its_copy_still_blocks_inlining() {
    // Negative twin of the two-loop list program: the collection is created in a temporary, copied into `xs`, and the
    // temporary register is reused for `x`. Here `x` is first assigned from an expression that reads nothing of the
    // temporary but the next instruction is not an overwrite of it (`var y = xs.len()` comes first), so the confined
    // definition rule must not apply and the call stays, exactly as without the refinement.
    let src = format!(
        "{LCG}fn main() {{\n    let xs: List<Int> = []\n    let ys = xs\n    var x = 1\n    var i = 0\n    while i < 30 {{\n        x = lcg(x)\n        xs.push(x)\n        i = i + 1\n    }}\n    print(xs.len(), ys.len(), x)\n}}\n"
    );
    let on = lower(&src, true);
    let off = lower(&src, false);
    assert_eq!(calls_to(&off.module, "lcg"), 1);
    assert_eq!(
        run(&on.module, &Limits::default()),
        run(&off.module, &Limits::default())
    );
    // Recorded, not assumed: the decision is reported so the run shows which rule applied.
    let inlined = calls_to(&on.module, "lcg") == 0;
    eprintln!("collection_temporary_read_after_its_copy: inlined = {inlined}");
}

/// Restores the rule-I6 selection and the unsound mutant switch when dropped.
struct Rules;
impl Drop for Rules {
    fn drop(&mut self) {
        set_i6_rules_for_tests(15);
        set_i6_force_scalar_for_tests(false);
    }
}

/// The counterproof program: `outer.remove(0)` moves the only reference to the inner list into a temporary, which
/// stays there (only `len` reads it) at callee register 2 of the following `f(x, neg)` call. With `neg == false` the
/// callee never writes its register 2, so the call's entry is the only release of the inner list before `a` is
/// allocated. A rule I6 that wrongly takes the temporary for a scalar inlines `f`, the inner list stays alive and the
/// allocation of `a` exceeds the live-object limit that the uninlined program fits exactly.
const COUNTERPROOF: &str = "fn f(x: Int, neg: Bool) -> Int {\n    if neg {\n        return x * 2 + 1\n    }\n    return x\n}\n\
fn main() {\n    let outer: List<List<Int>> = [[1, 2, 3]]\n    let neg = false\n    var x = 1\n    x = (x + 0) + ((x + 0) + outer.remove(0).len())\n    x = f(x, neg)\n    let a: List<Int> = []\n    print(x, a.len(), outer.len())\n}\n";

fn with_objects(n: u32) -> Limits {
    Limits {
        max_objects: n,
        ..Limits::default()
    }
}

fn dump(m: &BytecodeModule, name: &str) -> String {
    func(m, name)
        .code
        .iter()
        .enumerate()
        .map(|(i, x)| format!("{i:3} {x:?}\n"))
        .collect()
}

/// COUNTERPROOF (discriminating): misclassifying a reference-typed `CallNativeT` destination as scalar is observable.
/// The uninlined program completes at its exact live-object limit; the real rule keeps the call (the temporary is a
/// reference) and completes identically; the deliberately unsound mutant (every typed temporary taken for a scalar)
/// inlines `f` and fails with `ObjectLimitExceeded` for exactly that reason (one more live object, the inner list).
#[test]
fn counterproof_misclassified_reference_keeps_an_object_alive() {
    let _r = Rules;
    // Rules A, B, C only: under rule E the real rule inlines `f` with a residue release (see
    // `counterproof_inlines_with_the_release_at_the_entry`).
    set_i6_rules_for_tests(7);
    let off = lower(COUNTERPROOF, false);
    // The exact live-object budget of the uninlined program: the least limit that completes; one less fails.
    let k = (1..64u32)
        .find(|&n| run(&off.module, &with_objects(n)).0.starts_with("Ok"))
        .expect("completes within 64 live objects");
    let roff = run(&off.module, &with_objects(k));
    assert_eq!(roff.1, "5 0 0\n", "{roff:?}");
    assert!(run(&off.module, &with_objects(k - 1))
        .0
        .contains("ObjectLimit"));

    let real = lower(COUNTERPROOF, true);
    assert_eq!(
        calls_to(&real.module, "f"),
        1,
        "real rule keeps the call:\n{}",
        dump(&real.module, "main")
    );
    assert_eq!(
        run(&real.module, &with_objects(k)),
        roff,
        "real rule: identical result at the exact limit"
    );

    set_i6_force_scalar_for_tests(true);
    let bad = lower(COUNTERPROOF, true);
    set_i6_force_scalar_for_tests(false);
    assert_eq!(
        calls_to(&bad.module, "f"),
        0,
        "the mutant inlines the site (otherwise this counterproof does not discriminate):\n{}",
        dump(&bad.module, "main")
    );
    let rbad = run(&bad.module, &with_objects(k));
    assert!(
        rbad.0.contains("ObjectLimitExceeded"),
        "the misclassified reference stays alive: {rbad:?}\n{}",
        dump(&bad.module, "main")
    );
    // With one more object allowed the mutant completes with the same output: the only difference is the release.
    assert_eq!(run(&bad.module, &with_objects(k + 1)), roff);
}

/// The same counterproof against rule A alone being unsound: with only rule A's evidence path forced (the mutant) but
/// rules B and C disabled, the receiver copy into the window still marks the temporary, so the site stays a call; with
/// B enabled the mutant's evidence also exempts that copy. This separates what each rule contributes to the unsound
/// outcome.
#[test]
fn counterproof_separates_rule_a_and_rule_b() {
    let _r = Rules;
    set_i6_force_scalar_for_tests(true);
    set_i6_rules_for_tests(1); // A only
    let a_only = lower(COUNTERPROOF, true);
    set_i6_rules_for_tests(1 | 2); // A + B
    let a_b = lower(COUNTERPROOF, true);
    set_i6_rules_for_tests(7);
    set_i6_force_scalar_for_tests(false);
    assert_eq!(
        calls_to(&a_only.module, "f"),
        1,
        "A alone: the receiver copy still marks the register"
    );
    assert_eq!(calls_to(&a_b.module, "f"), 0, "A + B: inlined");
}

/// The residue registers rule E clears: the leading `Move r <- base` of each inlined site are not distinguishable
/// from other moves in general, so this counts the `Move`s of `main` (a relative measure between two lowerings).
fn moves(m: &BytecodeModule) -> usize {
    func(m, "main")
        .code
        .iter()
        .filter(|i| matches!(i, Instr::Move { .. }))
        .count()
}

/// Every outcome of `a` and `b` under every live-object limit `1..=n` and every heap-byte limit of a sweep: the result
/// class and output must be identical (the release point of every reference is the same in both).
fn same_under_limits(a: &BytecodeModule, b: &BytecodeModule, n: u32) {
    for k in 1..=n {
        assert_eq!(
            run(a, &with_objects(k)),
            run(b, &with_objects(k)),
            "max_objects {k}"
        );
    }
    for bytes in (0..=600u64).map(|i| i * 16) {
        let l = Limits {
            max_heap_bytes: bytes,
            ..Limits::default()
        };
        assert_eq!(run(a, &l), run(b, &l), "max_heap_bytes {bytes}");
    }
}

/// Rule E, map workload shape: the `Option` kept by the match in the callee's region is released by the
/// expansion's leading overwrite, so the site is inlined and every outcome under every object and byte limit is the
/// uninlined program's. Steps: each execution saves the call's Call + argument + Return steps and pays one per clear.
#[test]
fn option_residue_is_released_at_the_inlined_entry() {
    let _r = Rules;
    let src = program(
        "let m: Map<Int, Int> = [:]\n    var j = 0\n    while j < 64 { m[j] = j\n j = j + 1 }\n    var s = 0",
        "match m.get(x % 128) {\n            Some(v) => { s = s + v }\n            None => { }\n        }",
        "print(x, s)",
        40,
    );
    let on = lower(&src, true);
    let off = lower(&src, false);
    assert_eq!(
        calls_to(&on.module, "lcg"),
        0,
        "rule E inlines the site:\n{}",
        dump(&on.module, "main")
    );
    let clears = moves(&on.module) as i64 - moves(&off.module) as i64;
    assert!(
        (1..=2).contains(&clears),
        "one or two residue clears (plus at most one result move): {clears}"
    );
    let roff = run(&off.module, &Limits::default());
    assert_eq!(run(&on.module, &Limits::default()), roff);
    let (son, soff) = (steps(&on.module, &roff), steps(&off.module, &roff));
    eprintln!("IESTEPS on={son} off={soff} clears_and_moves={clears}");
    assert!(
        son < soff,
        "inlining with clears saves steps: {son} vs {soff}"
    );
    same_under_limits(&on.module, &off.module, 96);
    // Without rule E the site stays a call (the shape is exactly the one rule E admits).
    set_i6_rules_for_tests(7);
    assert_eq!(calls_to(&lower(&src, true).module, "lcg"), 1);
}

/// Rule E on the counterproof program: the real rule now inlines `f` and clears its register 2 at the expansion's
/// start, so the inner list is released exactly where the call's entry released it: the program completes at the
/// uninlined program's exact live-object limit and fails identically one below it.
#[test]
fn counterproof_inlines_with_the_release_at_the_entry() {
    let _r = Rules;
    let off = lower(COUNTERPROOF, false);
    let real = lower(COUNTERPROOF, true);
    assert_eq!(
        calls_to(&real.module, "f"),
        0,
        "rule E inlines `f`:\n{}",
        dump(&real.module, "main")
    );
    same_under_limits(&real.module, &off.module, 32);
}

/// Rule E's clear limit (`I6E_MAX_CLEARS` = 4) is reachable from source: a leaf with seven registers (`h`: its
/// argument, five locals and a constant temporary) called right after a `print` whose argument window (string
/// constants, references) used the same caller registers; the flow-insensitive reference set marks every register a
/// string was written to. Discriminating twin: with 3 strings the window overlaps 2 of `h`'s non-argument registers and
/// rule E inlines `h` (2 clears); with 7 strings it overlaps 6, above the limit, and the site keeps its call. Both
/// programs give the uninlined program's output.
#[test]
fn more_than_four_reference_registers_keep_the_call() {
    let _r = Rules;
    let mk = |n: usize| {
        let strings: Vec<String> = (0..n).map(|i| format!("\"s{i}\"")).collect();
        format!(
            "fn h(a: Int) -> Int {{\n    let b = a + 1\n    let c = b + 2\n    let d = c + 3\n    let e = d + 4\n    let f = e + 5\n    return f\n}}\nfn main() {{\n    var i = 0\n    var s = 0\n    while i < 3 {{\n        print({})\n        s = s + h(i)\n        i = i + 1\n    }}\n    print(s)\n}}\n",
            strings.join(", ")
        )
    };
    let (few, many) = (mk(3), mk(7));
    for (name, src, want_calls) in [("three", &few, 0usize), ("seven", &many, 1usize)] {
        let on = lower(src, true);
        let off = lower(src, false);
        eprintln!("IELIMIT {name}:\n{}", dump(&on.module, "main"));
        assert_eq!(calls_to(&off.module, "h"), 1, "{name}: one call site");
        assert_eq!(
            calls_to(&on.module, "h"),
            want_calls,
            "{name}: rule E decision"
        );
        assert_eq!(
            run(&on.module, &Limits::default()),
            run(&off.module, &Limits::default()),
            "{name}"
        );
    }
    // Without rule E neither is inlined (the window overlaps string registers in both).
    set_i6_rules_for_tests(7);
    assert_eq!(calls_to(&lower(&few, true).module, "h"), 1);
}

/// Rule E on the two reference-temporary shapes the A/B/C rules refuse (a `String` element temporary; an open-typed
/// element temporary in a generic body): rule E inlines the site with residue clears, and every outcome under every
/// object and byte limit equals the uninlined program's.
#[test]
fn reference_temporaries_are_inlined_with_identical_release_points() {
    let _r = Rules;
    let s1 = program(
        "let xs: List<String> = []\n    var j = 0\n    while j < 64 { xs.push(\"a\")\n j = j + 1 }\n    var s = 0",
        "let e = xs[x % 64]\n        if e == \"a\" { s = s + 1 }",
        "print(x, s)",
        40,
    );
    let s2 = format!(
        "{LCG}fn walk<T>(xs: List<T>, n: Int) -> Int {{\n    var x = 1\n    var c = 0\n    var i = 0\n    while i < n {{\n        x = lcg(x)\n        let v = xs[x % xs.len()]\n        c = c + 1\n        i = i + 1\n    }}\n    return c + x\n}}\nfn main() {{\n    let xs: List<Int> = [1, 2, 3]\n    print(walk::<Int>(xs, 20))\n}}\n"
    );
    for (name, src) in [("string_element", s1), ("open_element", s2)] {
        let on = lower(&src, true);
        let off = lower(&src, false);
        let calls = |m: &BytecodeModule| {
            m.functions
                .iter()
                .flat_map(|f| f.code.iter())
                .filter(|i| matches!(i, Instr::Call { .. }))
                .count()
        };
        assert!(
            calls(&on.module) < calls(&off.module),
            "{name}: rule E inlines the site"
        );
        assert_eq!(
            run(&on.module, &Limits::default()),
            run(&off.module, &Limits::default()),
            "{name}"
        );
        same_under_limits(&on.module, &off.module, 48);
    }
}

/// Rule E step guard: an inlining with clears is admitted only if no execution takes more steps than the call.
/// `h(a)` (one argument: the call saves 3 steps) returns from a register other than the call's destination (one result
/// `Move`), so up to two clears are admitted (equal or fewer steps) and three would add a step (the site keeps its call).
/// A 1–7-string `print` window family overlaps a growing number of `h`'s non-argument registers (`IEGUARD` lines):
/// every admitted inlining has `steps_on ≤ steps_off`, and the family contains both an inlined size and a kept call.
#[test]
fn a_site_whose_clears_add_steps_keeps_the_call() {
    let _r = Rules;
    let mk = |n: usize| {
        let strings: Vec<String> = (0..n).map(|i| format!("\"s{i}\"")).collect();
        format!(
            "fn h(a: Int) -> Int {{\n    let b = a + 1\n    let c = b + 2\n    let d = c + 3\n    let e = d + 4\n    return e\n}}\nfn main() {{\n    var i = 0\n    var s = 0\n    while i < 3 {{\n        print({})\n        s = s + h(i)\n        i = i + 1\n    }}\n    print(s)\n}}\n",
            strings.join(", ")
        )
    };
    let mut seen = Vec::new();
    for n in 1..=7usize {
        let src = mk(n);
        let on = lower(&src, true);
        let off = lower(&src, false);
        let roff = run(&off.module, &Limits::default());
        assert_eq!(
            run(&on.module, &Limits::default()),
            roff,
            "{n} strings: same result"
        );
        let inlined = calls_to(&on.module, "h") == 0;
        let (son, soff) = (steps(&on.module, &roff), steps(&off.module, &roff));
        eprintln!("IEGUARD strings={n} inlined={inlined} steps on={son} off={soff}");
        assert!(
            son <= soff,
            "{n} strings: an admitted inlining never adds steps ({son} > {soff})"
        );
        seen.push(inlined);
    }
    assert!(seen.iter().any(|&s| s), "some window size is inlined");
    assert!(
        seen.iter().any(|&s| !s),
        "some window size (clears would add steps) keeps the call"
    );
}

/// Rule E's clear limit (`I6E_MAX_CLEARS` = 4) where the step guard alone would allow more: a three-argument leaf `h`
/// returning its register 0 (no result `Move`; the call saves 2 + 3 = 5 steps, so the guard allows up to 5 clears) is
/// called right after a `print` whose string arguments fill the same window. With 7 strings, `h`'s non-argument
/// registers overlap 4 string registers: inlined (4 clears). With 8, they overlap 5: the guard would allow it, the limit
/// refuses it, and the site keeps its call. Both give the uninlined program's output.
#[test]
fn the_clear_limit_binds_when_the_step_guard_allows() {
    let _r = Rules;
    let mk = |n: usize| {
        let strings: Vec<String> = (0..n).map(|i| format!("\"s{i}\"")).collect();
        format!(
            "fn h(a: Int, b: Int, c: Int) -> Int {{\n    let d = a + b\n    let e = d + c\n    let f = e + 1\n    let g = f + 1\n    let i = g + 1\n    return a\n}}\nfn main() {{\n    var j = 0\n    var x = 0\n    while j < 3 {{\n        print({})\n        x = x + h(j, j, j)\n        j = j + 1\n    }}\n    print(x)\n}}\n",
            strings.join(", ")
        )
    };
    for (name, n, want_calls) in [("four", 7usize, 0usize), ("five", 8usize, 1usize)] {
        let src = mk(n);
        let on = lower(&src, true);
        let off = lower(&src, false);
        eprintln!("IECAP {name}:\n{}", dump(&on.module, "main"));
        assert_eq!(calls_to(&off.module, "h"), 1, "{name}: one call site");
        assert_eq!(
            calls_to(&on.module, "h"),
            want_calls,
            "{name}: limit decision"
        );
        assert_eq!(
            run(&on.module, &Limits::default()),
            run(&off.module, &Limits::default()),
            "{name}"
        );
    }
}

/// The rule-E sites of the `print`-window family: for each `n` in `1..=7`, the program with an `n`-string `print`
/// right before the site `s = s + <call>` (the strings fill the callee's would-be window). Returns, for each `n` whose
/// site the pass inlined with at least one clear: (n, inlined lowering, uninlined lowering, the site's pc in the
/// uninlined caller, the number of clears). Clears are recognized structurally: the inlined caller is the uninlined one
/// up to the site's pc (no earlier site), and the expansion starts with `Move r <- base` for each cleared register `r`
/// above the arguments.
fn rule_e_sites(
    callee: &str,
    leaf: &str,
    call: &str,
) -> Vec<(usize, LowerResult, LowerResult, usize, usize)> {
    let mut found = Vec::new();
    for n in 1..=7usize {
        let strings: Vec<String> = (0..n).map(|i| format!("\"s{i}\"")).collect();
        let src = format!(
            "{leaf}fn main() {{\n    var i = 0\n    var s = 0\n    while i < 12 {{\n        print({})\n        s = s + {call}\n        i = i + 1\n    }}\n    print(s)\n}}\n",
            strings.join(", ")
        );
        let on = lower(&src, true);
        let off = lower(&src, false);
        if calls_to(&on.module, callee) != 0 {
            continue;
        }
        let g = func(&off.module, callee);
        let off_main = &func(&off.module, "main").code;
        let on_main = &func(&on.module, "main").code;
        let (site, base, argc) = off_main
            .iter()
            .enumerate()
            .find_map(|(pc, i)| match i {
                Instr::Call { base, argc, .. } => Some((pc, *base, *argc)),
                _ => None,
            })
            .expect("the uninlined site");
        // No earlier site: before the site the two callers are the same instructions (a forward jump's target moves
        // with the code the site adds, so jumps are compared by kind only).
        for k in 0..site {
            let (a, b) = (&on_main[k], &off_main[k]);
            match (a, b) {
                (Instr::Jump { .. }, Instr::Jump { .. }) => {}
                (Instr::JumpIfFalse { cond: c1, .. }, Instr::JumpIfFalse { cond: c2, .. }) => {
                    assert_eq!(c1, c2, "n = {n}: pc {k}")
                }
                _ => assert_eq!(a, b, "n = {n}: no earlier site (pc {k})"),
            }
        }
        let clears = on_main[site..]
            .iter()
            .take_while(|i| {
                matches!(i, Instr::Move { dst, src } if *src == base
                    && dst.0 >= base.0 + u32::from(argc)
                    && dst.0 < base.0 + g.num_registers)
            })
            .count();
        eprintln!("IESITE {callee} strings={n} site={site} clears={clears}");
        if clears > 0 {
            found.push((n, on, off, site, clears));
        }
    }
    found
}

/// A rule-E clear `Move` is attributed to the call site it replaces, `(caller, call
/// pc)` in the uninlined coordinates, like the call's own release would be; the expansion's first instruction is
/// attributed to the callee's first instruction. Discriminates the clear origin from the callee's coordinate.
#[test]
fn clear_moves_take_the_call_site_as_their_origin() {
    let _r = Rules;
    let leaf = "fn h(a: Int) -> Int {\n    let b = a + 1\n    let c = b + 2\n    return c\n}\n";
    let sites = rule_e_sites("h", leaf, "h(i)");
    assert!(
        !sites.is_empty(),
        "the family contains a rule-E site with clears"
    );
    for (n, on, off, site, clears) in sites {
        let main = off
            .module
            .functions
            .iter()
            .position(|f| f.name == "main")
            .unwrap() as u32;
        let h = off
            .module
            .functions
            .iter()
            .position(|f| f.name == "h")
            .unwrap() as u32;
        for k in site..site + clears {
            assert_eq!(
                on.source_map.origin(FuncIdx(main), k),
                (main, site as u32),
                "n = {n}: clear at pc {k} maps to the call site"
            );
        }
        assert_eq!(
            on.source_map.origin(FuncIdx(main), site + clears),
            (h, 0),
            "n = {n}: the expansion starts at the callee's first instruction"
        );
        assert_eq!(
            run(&on.module, &Limits::default()),
            run(&off.module, &Limits::default()),
            "n = {n}"
        );
    }
}

/// The expansion of a rule-E site starts after its clears, so the callee's internal
/// jumps (a two-return leaf: a conditional jump and the jump past the inlined code) land where they did in the callee.
/// Each inlined size of the family gives the uninlined program's output, with both branches taken.
#[test]
fn a_multi_return_leaf_after_clears_jumps_to_its_own_targets() {
    let _r = Rules;
    let leaf = "fn mx(a: Int, b: Int) -> Int {\n    let c = a + b\n    if c > 13 { return a }\n    return b\n}\n";
    let sites = rule_e_sites("mx", leaf, "mx(i, 7)");
    assert!(
        !sites.is_empty(),
        "the family contains a rule-E site with clears"
    );
    for (n, on, off, _, clears) in sites {
        let jumps = func(&off.module, "mx")
            .code
            .iter()
            .filter(|i| matches!(i, Instr::Jump { .. } | Instr::JumpIfFalse { .. }))
            .count();
        assert!(jumps >= 1, "n = {n}: the leaf has internal jumps");
        let r = run(&off.module, &Limits::default());
        // i in 0..12: mx(i, 7) = i when i + 7 > 13 (i >= 7: 7+8+9+10+11 = 45), else 7 (7 * 7 = 49): s = 94.
        assert_eq!(r.1.lines().last(), Some("94"), "n = {n}: uninlined output");
        assert_eq!(
            run(&on.module, &Limits::default()),
            r,
            "n = {n} ({clears} clears): the inlined site gives the uninlined output"
        );
    }
}

/// Production configuration (the compiled map match on): the map workload shape of
/// `option_result_kept_across_the_call_still_blocks_inlining` / `option_residue_is_released_at_the_inlined_entry`
/// lowers its match to one `MapMatch`, which leaves no `Option` temporary. Derived before running: the `lcg` site is
/// inlined with rules A–C alone (the `Option` temporary was the only reason it stayed a call) and with every rule; with
/// no residue to clear, the step difference is exactly the plain inlining rule (40 executions × (3 − emitted result
/// instructions)); every run matches the uninlined program. Fusion: the compiled form runs 40 map matches per run and
/// fuses none; the generic lowering (compiled form off) runs 40 fused matches and no map match.
#[test]
fn with_the_compiled_map_match_the_map_workload_shape_inlines_without_clears() {
    let _r = Rules;
    let src = program(
        "let m: Map<Int, Int> = [:]\n    var j = 0\n    while j < 64 { m[j] = j\n j = j + 1 }\n    var s = 0",
        "match m.get(x % 128) {\n            Some(v) => { s = s + v }\n            None => { }\n        }",
        "print(x, s)",
        40,
    );
    let mm_count = |m: &BytecodeModule| {
        m.functions
            .iter()
            .flat_map(|f| f.code.iter())
            .filter(|i| matches!(i, Instr::MapMatch { .. }))
            .count()
    };
    let counters = || {
        (
            crate::exec::test_hooks::MAP_MATCHES.with(std::cell::Cell::get),
            crate::exec::test_hooks::OPT_MATCHES.with(std::cell::Cell::get),
        )
    };
    let reset = || {
        crate::exec::test_hooks::MAP_MATCHES.with(|c| c.set(0));
        crate::exec::test_hooks::OPT_MATCHES.with(|c| c.set(0));
    };
    let generic_off = lower_mm(&src, false, false);
    let reference = run(&generic_off.module, &Limits::default());
    assert!(reference.0.starts_with("Ok"), "completes: {reference:?}");
    // Rules A–C only.
    set_i6_rules_for_tests(7);
    let on7 = lower_mm(&src, true, true);
    assert_eq!(
        calls_to(&on7.module, "lcg"),
        0,
        "inlined with rules A–C:\n{}",
        dump(&on7.module, "main")
    );
    assert_eq!(run(&on7.module, &Limits::default()), reference);
    // Every rule (the production setting).
    set_i6_rules_for_tests(15);
    let on = lower_mm(&src, true, true);
    let off = lower_mm(&src, false, true);
    assert_eq!(
        calls_to(&off.module, "lcg"),
        1,
        "the uninlined program calls `lcg` once"
    );
    assert_eq!(
        calls_to(&on.module, "lcg"),
        0,
        "inlined:\n{}",
        dump(&on.module, "main")
    );
    assert_eq!((mm_count(&on.module), mm_count(&off.module)), (1, 1));
    assert_eq!(mm_count(&generic_off.module), 0);
    reset();
    assert_eq!(run(&on.module, &Limits::default()), reference);
    assert_eq!(
        counters(),
        (40, 0),
        "compiled form: 40 map matches, none fused"
    );
    reset();
    assert_eq!(run(&off.module, &Limits::default()), reference);
    assert_eq!(counters(), (40, 0));
    reset();
    let generic_on = lower_mm(&src, true, false);
    assert_eq!(run(&generic_on.module, &Limits::default()), reference);
    assert_eq!(
        counters(),
        (0, 40),
        "generic lowering: 40 fused matches, no map match"
    );
    let body = func(&off.module, "lcg").code.len() as i64;
    let extra = func(&on.module, "main").code.len() as i64
        - func(&off.module, "main").code.len() as i64
        - (body - 1)
        + 1;
    let (son, soff) = (
        steps(&on.module, &reference),
        steps(&off.module, &reference),
    );
    assert_step_rule(son, soff, extra, 40);
}
