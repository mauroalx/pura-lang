//! Collections through real source programs: the frontend's lowering is executed under explicit limits, with the
//! teardown count and (in test builds) the heap's admission-coverage check observing ownership and accounting.
//!
//! Boundaries are found by search on the program itself (the smallest limit that runs), then checked at the limit
//! and one below it: the expected effect (or its absence) at the failing limit is what discriminates the property.

#![cfg(test)]

use pura_bytecode::{verify, BytecodeModule, FuncIdx};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::{Limits, NativeHost, StepBudget, StepPolicy, Value, VmError};

fn finite(n: u64) -> StepPolicy {
    StepPolicy::Finite(StepBudget::new(n).expect("within the supported budget"))
}

fn compile(src: &str) -> BytecodeModule {
    let (_, parsed) = parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
    let a = analyze(&parsed.program);
    assert!(
        !a.diagnostics.has_errors(),
        "analysis: {:?}",
        a.diagnostics.semantic_ids()
    );
    let model = a.model.expect("valid model");
    let consts = evaluate_consts(&parsed.program, &model);
    assert!(!consts.diagnostics.has_errors(), "const-eval: {src}");
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    assert!(!r.diagnostics.has_errors(), "lower: {src}");
    r.module
}

/// Runs `main` under `limits`; every object must be released at teardown (whatever the outcome).
fn run_with(m: &BytecodeModule, limits: &Limits) -> (Result<Value, VmError>, String) {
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
    let live = crate::exec::test_hooks::LAST_LIVE.with(std::cell::Cell::get);
    assert_eq!(live, Some(0), "every object released at teardown ({res:?})");
    (res, String::from_utf8(out).expect("utf-8"))
}

fn run(src: &str) -> (Result<Value, VmError>, String) {
    run_with(&compile(src), &Limits::default())
}

/// The smallest value of a limit (set by `set`) under which the program runs to completion, by binary search over
/// `0..=hi` (the program must succeed at `hi`).
fn threshold(m: &BytecodeModule, hi: u64, set: impl Fn(&mut Limits, u64)) -> u64 {
    let ok = |x: u64| {
        let mut l = Limits::default();
        set(&mut l, x);
        run_with(m, &l).0.is_ok()
    };
    assert!(ok(hi), "succeeds at the upper bound");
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

const LOUD: &str = "fn loud(v: Int) -> Int {\n    print(v)\n    return v\n}\n";

/// A literal and `Set::of` admit their whole storage before any entry is evaluated: at one byte (or one object) below
/// the smallest limit that runs, the construction is refused and **no** entry expression has run.
#[test]
fn constructions_admit_their_storage_before_evaluating_any_entry() {
    for body in [
        "let xs: List<Int> = [loud(1), loud(2), loud(3)]",
        "let m: Map<Int, Int> = [loud(1): loud(2), loud(3): loud(4)]",
        "let s: Set<Int> = Set::of(loud(1), loud(2), loud(3))",
    ] {
        let m = compile(&format!("{LOUD}fn main() {{\n    {body}\n}}\n"));
        let bytes = threshold(&m, 1 << 20, |l, x| l.max_heap_bytes = x);
        let objects = threshold(&m, 1 << 10, |l, x| l.max_objects = x as u32);
        assert!(bytes > 0 && objects > 0, "{body}");
        let at = |set: &dyn Fn(&mut Limits)| {
            let mut l = Limits::default();
            set(&mut l);
            run_with(&m, &l)
        };
        let (ok, out) = at(&|l| l.max_heap_bytes = bytes);
        assert!(ok.is_ok() && out.lines().count() >= 3, "{body}: {out:?}");
        let (e, out) = at(&|l| l.max_heap_bytes = bytes - 1);
        assert!(
            matches!(e, Err(VmError::HeapBytesExceeded { .. })),
            "{body}: {e:?}"
        );
        assert_eq!(out, "", "{body}: nothing evaluated before the refusal");
        let (e, out) = at(&|l| l.max_objects = objects as u32 - 1);
        assert!(
            matches!(e, Err(VmError::ObjectLimitExceeded { .. })),
            "{body}: {e:?}"
        );
        assert_eq!(out, "", "{body}: nothing evaluated before the refusal");
    }
}

/// A growing collection is refused at the exact byte boundary, and the refusal leaves every earlier effect (and no
/// leak: the teardown check) — the push that fails prints nothing after it.
#[test]
fn growth_is_refused_at_the_exact_heap_boundary() {
    let m = compile(
        "fn main() {\n    let xs: List<Int> = []\n    var i = 0\n    while i < 40 {\n        xs.push(i)\n        i = i + 1\n    }\n    print(xs.len())\n}\n",
    );
    let bytes = threshold(&m, 1 << 20, |l, x| l.max_heap_bytes = x);
    let at = |b: u64| Limits {
        max_heap_bytes: b,
        ..Limits::default()
    };
    assert_eq!(run_with(&m, &at(bytes)).1, "40\n");
    let (e, out) = run_with(&m, &at(bytes - 1));
    assert!(matches!(e, Err(VmError::HeapBytesExceeded { .. })), "{e:?}");
    assert_eq!(out, "");
}

/// The step budget bounds collection work from source: the smallest budget runs; one step less is the controlled
/// `StepBudgetExceeded`, in a construction, a keyed loop and an iteration.
#[test]
fn the_step_budget_bounds_collection_work_at_its_exact_limit() {
    for body in [
        "let xs: List<Int> = [1, 2, 3, 4]\n    print(xs)",
        "let m: Map<String, Int> = [:]\n    for k in [\"a\", \"b\", \"a\"] { m[k] = 1 }\n    print(m)",
        "var t = 0\n    for i, x in [5, 6, 7].enumerate() { t = t + i * x }\n    print(t)",
    ] {
        let m = compile(&format!("fn main() {{\n    {body}\n}}\n"));
        let steps = threshold(&m, 1 << 16, |l, x| l.steps = finite(x));
        let at = |n: u64| Limits {
            steps: finite(n),
            ..Limits::default()
        };
        assert!(run_with(&m, &at(steps)).0.is_ok(), "{body}");
        let (e, _) = run_with(&m, &at(steps - 1));
        assert!(matches!(e, Err(VmError::StepBudgetExceeded { .. })), "{body}: {e:?}");
    }
}

/// The per-operation key-work limit applies to source index steps in ordinary execution: the smallest limit runs and
/// one unit less is the controlled `KeyWorkLimitExceeded` (a 64-byte key costs more than 64 units).
#[test]
fn key_work_is_limited_per_operation_from_source() {
    let key = "k".repeat(64);
    let m = compile(&format!(
        "fn main() {{\n    let m: Map<String, Int> = [:]\n    m[\"{key}\"] = 1\n    print(m[\"{key}\"])\n}}\n"
    ));
    let w = threshold(&m, 1 << 20, |l, x| l.max_key_work = x);
    assert!(w > 64, "{w}");
    let at = |n: u64| Limits {
        max_key_work: n,
        ..Limits::default()
    };
    assert_eq!(run_with(&m, &at(w)).1, "1\n");
    let (e, _) = run_with(&m, &at(w - 1));
    assert!(
        matches!(e, Err(VmError::KeyWorkLimitExceeded { .. })),
        "{e:?}"
    );
}

/// The loop's hidden reference is released on every exit — exhaustion, `break`, `return`, an error inside the body —
/// and a weak reference to the collection observes it once the variable no longer holds it.
#[test]
fn the_hidden_reference_is_released_on_every_exit() {
    let (r, out) = run(
        "fn find(xs: List<Int>, v: Int) -> Bool {\n    for x in xs {\n        if x == v { return true }\n    }\n    return false\n}\n\
         fn main() {\n\
             var a: List<Int> = [1, 2]\n    let wa = weak(a)\n    for x in a { }\n    a = []\n\
             var b: List<Int> = [1, 2]\n    let wb = weak(b)\n    for x in b { break }\n    b = []\n\
             var c: List<Int> = [1, 2]\n    let wc = weak(c)\n    print(find(c, 1))\n    c = []\n\
             var d: List<Int> = [1, 2]\n    let wd = weak(d)\n    for x in d { if x == 1 { continue } }\n    d = []\n\
             print(wa.upgrade(), wb.upgrade(), wc.upgrade(), wd.upgrade())\n}\n",
    );
    assert!(r.is_ok(), "{r:?}");
    assert_eq!(
        out,
        "true\nOption::None Option::None Option::None Option::None\n"
    );
    // `break` alone. Nothing between the loop and the observation writes a register (the replacement list is built
    // before the loop), so no later temporary overwrites the iteration state: the release must be the `break`'s own.
    let (r, out) = run(
        "fn alive(w: Weak<List<Int>>) -> Bool {\n    return match w.upgrade() {\n        Some(l) => true\n        None => false\n    }\n}\n\
         fn main() {\n    var b: List<Int> = [1, 2]\n    let wb = weak(b)\n    let e: List<Int> = []\n    for x in b { break }\n    b = e\n    print(alive(wb))\n}\n",
    );
    assert!(r.is_ok(), "{r:?}");
    assert_eq!(
        out, "false\n",
        "the loop's reference is released by `break`"
    );
    // An error inside the body ends the run; teardown releases the hidden reference (checked by `run_with`).
    let (r, out) = run("fn main() {\n    let xs: List<Int> = [1, 2]\n    for x in xs {\n        print(x)\n        print(xs[5])\n    }\n}\n");
    assert!(matches!(r, Err(VmError::IndexOutOfBounds { .. })), "{r:?}");
    assert_eq!(out, "1\n");
}

/// A discriminating counterpart: while the loop runs, the hidden reference keeps the collection alive even after its
/// variable is reassigned; it is released at the loop's end. Liveness is observed through a function whose own
/// temporaries end with its activation (a temporary holding an upgraded reference may otherwise legitimately keep the
/// collection alive until the end of the activation that holds it).
#[test]
fn the_hidden_reference_keeps_the_collection_alive_during_the_loop() {
    let (r, out) = run(
        "fn alive(w: Weak<List<Int>>) -> Bool {\n    return match w.upgrade() {\n        Some(l) => true\n        None => false\n    }\n}\n\
         fn main() {\n    var e: List<Int> = [1, 2]\n    let w = weak(e)\n    for x in e {\n        e = []\n        print(x, alive(w))\n    }\n    print(alive(w))\n}\n",
    );
    assert!(r.is_ok(), "{r:?}");
    assert_eq!(out, "1 true\n2 true\nfalse\n");
}

/// `continue` keeps the iteration state: every element is visited once, in order, with its index.
#[test]
fn continue_preserves_the_iteration_state() {
    let (r, out) = run(
        "fn main() {\n    for i, x in [\"a\", \"b\", \"c\", \"d\"].enumerate() {\n        if i % 2 == 0 { continue }\n        print(i, x)\n    }\n    \
         let m: Map<Int, Int> = [1: 10, 2: 20, 3: 30]\n    for k, v in m.entries() {\n        if k == 2 { continue }\n        print(k, v)\n    }\n}\n",
    );
    assert!(r.is_ok(), "{r:?}");
    assert_eq!(out, "1 b\n3 d\n1 10\n3 30\n");
}

/// Nested loops over the same collection through aliases: value replacement in the inner loop is allowed, a
/// structural change through an alias is the controlled error at the outer loop's next step.
#[test]
fn mutation_through_aliases_in_nested_loops() {
    let (r, out) = run(
        "fn main() {\n    let xs: List<Int> = [1, 2]\n    let ys = xs\n    for a in xs {\n        for b in ys { ys[0] = a + b }\n    }\n    print(xs)\n}\n",
    );
    assert!(r.is_ok(), "{r:?}");
    assert_eq!(out, "[4, 2]\n");
    let (r, out) = run(
        "fn main() {\n    let xs: List<Int> = [1, 2]\n    let ys = xs\n    for a in xs {\n        print(a)\n        for b in [0] { ys.push(b) }\n    }\n}\n",
    );
    assert!(
        matches!(r, Err(VmError::CollectionModifiedDuringIteration { .. })),
        "{r:?}"
    );
    assert_eq!(out, "1\n");
}

/// A weak reference never upgrades to a later collection that reuses the released one's storage slot (generation).
#[test]
fn a_weak_reference_never_names_a_later_collection() {
    let (r, out) = run(
        "fn main() {\n    var a: List<Int> = [1]\n    let w = weak(a)\n    a = []\n    let b: List<Int> = [2]\n    let c: List<Int> = [3]\n    print(w.upgrade(), w == weak(b), w == weak(c))\n}\n",
    );
    assert!(r.is_ok(), "{r:?}");
    assert_eq!(out, "Option::None false false\n");
}

/// `defer` inside a loop body runs at the end of every iteration, also one left by `continue` or `break`, before the
/// loop moves on; a `return` from inside the loop runs it, then the function's own cleanups.
#[test]
fn cleanups_run_on_every_loop_exit() {
    let (r, out) = run(
        "fn f(xs: List<Int>) -> Int {\n    defer { print(\"f done\") }\n    for x in xs {\n        defer { print(\"end\", x) }\n        if x == 1 { continue }\n        if x == 2 { break }\n    }\n    for x in xs {\n        defer { print(\"ret\", x) }\n        if x == 3 { return x }\n    }\n    return 0\n}\n\
         fn main() { print(f([1, 2, 3])) }\n",
    );
    assert!(r.is_ok(), "{r:?}");
    assert_eq!(out, "end 1\nend 2\nret 1\nret 2\nret 3\nf done\n3\n");
}

/// A strong cycle can only pass through a closure stored in a collection element (records and enums cannot reach
/// themselves through a collection). No collector runs in a run; the cycle is released with the run's heap.
#[test]
fn a_closure_cycle_through_a_list_element_is_the_only_cycle_form() {
    let m = compile(
        "fn main() {\n    let fs: List<fn() -> Int> = []\n    let f = fn() -> Int { return fs.len() }\n    fs.push(f)\n    print(fs[0]())\n}\n",
    );
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(&m, &reg).expect("verifies");
    let mut out: Vec<u8> = Vec::new();
    crate::exec::test_hooks::LAST_LIVE.with(|l| l.set(None));
    let res = crate::exec::execute_value(&v, &host, FuncIdx(0), &[], &mut out, &Limits::default());
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(String::from_utf8(out).expect("utf-8"), "1\n");
    // The list and the closure keep each other alive after every root is released: the documented cycle form.
    let live = crate::exec::test_hooks::LAST_LIVE.with(std::cell::Cell::get);
    assert_eq!(
        live,
        Some(2),
        "the list and the closure form the only remaining cycle"
    );
}

/// The smallest `max_eq_work` that runs `src` to completion with output `want`; at one unit less the comparison is the
/// controlled `EqLimitExceeded` with nothing printed by the comparison and nothing left alive (checked by `run_with`).
fn eq_boundary(src: &str, want: &str) -> u64 {
    let m = compile(src);
    let w = threshold(&m, crate::limits::MAX_SUPPORTED_OPERATION_WORK, |l, x| {
        l.max_eq_work = x
    });
    let at = |n: u64| Limits {
        max_eq_work: n,
        ..Limits::default()
    };
    let (ok, out) = run_with(&m, &at(w));
    assert!(ok.is_ok(), "{ok:?}");
    assert_eq!(out, want);
    let (e, _) = run_with(&m, &at(w - 1));
    assert!(matches!(e, Err(VmError::EqLimitExceeded { .. })), "{e:?}");
    w
}

/// Equality of lists, maps and sets has an exact, content-determined work boundary: equal contents in different
/// insertion orders (maps and sets compare as unordered), unequal contents with an early and a late mismatch (the
/// comparison stops at the first difference), strings, nested collections and NaN. The default (2^20) and the
/// supported maximum (2^26) are unchanged.
#[test]
fn collection_equality_has_exact_work_boundaries() {
    let n = 1000;
    let fill = |name: &str, ty: &str, ins: &str| {
        format!("    let {name}: {ty} = {}\n    var i_{name} = 0\n    while i_{name} < {n} {{\n        {ins}\n        i_{name} = i_{name} + 1\n    }}\n",
            if ty.starts_with("Map") { "[:]" } else if ty.starts_with("Set") { "Set::new()" } else { "[]" })
    };
    let prog = |body: String, cmp: &str| format!("fn main() {{\n{body}    print({cmp})\n}}\n");
    // Lists: equal; mismatch at the first and at the last element.
    let l_eq = eq_boundary(
        &prog(
            fill("a", "List<Int>", "a.push(i_a)") + &fill("b", "List<Int>", "b.push(i_b)"),
            "a == b",
        ),
        "true\n",
    );
    let l_first = eq_boundary(
        &prog(
            fill("a", "List<Int>", "a.push(i_a)")
                + &fill("b", "List<Int>", "b.push(i_b)")
                + "    b[0] = 7\n",
            "a == b",
        ),
        "false\n",
    );
    let l_last = eq_boundary(
        &prog(
            fill("a", "List<Int>", "a.push(i_a)")
                + &fill("b", "List<Int>", "b.push(i_b)")
                + &format!("    b[{}] = -1\n", n - 1),
            "a == b",
        ),
        "false\n",
    );
    assert!(
        l_first < l_last && l_last <= l_eq,
        "early {l_first} < late {l_last} <= equal {l_eq}"
    );
    // Maps and sets: equal in reversed insertion order; one value / one element different.
    let m_rev = eq_boundary(
        &prog(
            fill("a", "Map<Int, Int>", "a[i_a] = i_a")
                + &fill(
                    "b",
                    "Map<Int, Int>",
                    &format!("b[{} - i_b] = {} - i_b", n - 1, n - 1),
                ),
            "a == b",
        ),
        "true\n",
    );
    let m_diff = eq_boundary(
        &prog(
            fill("a", "Map<Int, Int>", "a[i_a] = i_a")
                + &fill("b", "Map<Int, Int>", "b[i_b] = i_b")
                + "    b[999] = 0\n",
            "a == b",
        ),
        "false\n",
    );
    let s_rev = eq_boundary(
        &prog(
            fill("a", "Set<Int>", "let _ = a.insert(i_a)")
                + &fill(
                    "b",
                    "Set<Int>",
                    &format!("let _ = b.insert({} - i_b)", n - 1),
                ),
            "a == b",
        ),
        "true\n",
    );
    assert!(m_diff <= m_rev && s_rev > 0);
    // Strings and nesting cost their content; NaN never equals itself, so a list holding it is unequal to itself.
    eq_boundary("fn main() {\n    let a: List<String> = [\"alpha\", \"beta\"]\n    let b: List<String> = [\"alpha\", \"beta\"]\n    print(a == b)\n}\n", "true\n");
    eq_boundary("fn main() {\n    let a: List<List<Int>> = [[1, 2], [3]]\n    let b: List<List<Int>> = [[1, 2], [3]]\n    print(a == b)\n}\n", "true\n");
    eq_boundary(
        "fn main() {\n    let z = 0.0\n    let a: List<Float> = [z / z]\n    print(a == a)\n}\n",
        "false\n",
    );
    assert_eq!(crate::value::MAX_EQ_WORK, 1 << 20);
    assert_eq!(crate::limits::MAX_SUPPORTED_OPERATION_WORK, 1 << 26);
}

/// The extension tier runs `m[k]`, `xs[i]`, `xs[i] = v`, `len` (collection family) and the inline-result members
/// (member family), and its observable behavior equals the general dispatch's: the exact minimal step budget (20776,
/// the value an interpreter without the extension tier reports for this program), the refusal one step below, the
/// output, and the family path counters (the operations really ran in the extension tier).
#[test]
fn the_extension_tier_runs_members_and_indexing_with_the_baseline_step_boundary() {
    let _generic = crate::coll_key_tests::GenericLowering::on();
    let src = "fn main() {\n    let xs: List<Int> = []\n    let m: Map<Int, Int> = [:]\n    let s: Set<Int> = Set::of()\n    var i = 0\n    var c = 0\n    while i < 300 {\n        xs.push(i)\n        m[i % 37] = i\n        if s.insert(i % 41) { c = c + 1 }\n        if m.contains_key(i % 53) { c = c + 2 }\n        if s.contains(i % 29) { c = c + 3 }\n        if s.remove(i % 31) { c = c + 5 }\n        if xs.is_empty() { c = c + 7 }\n        if m.is_empty() { c = c + 11 }\n        if s.is_empty() { c = c + 13 }\n        i = i + 1\n    }\n    print(c, xs.len(), m.len(), s.len())\n}\n";
    let m = compile(src);
    crate::ext::EXECUTED.with(|c| c.set([0; crate::ext::FAMILIES]));
    let (r, out) = run(src);
    assert!(r.is_ok(), "{r:?}");
    assert_eq!(out, "2546 300 37 23\n");
    let ran = crate::ext::EXECUTED.with(std::cell::Cell::get);
    assert!(
        ran[usize::from(crate::ext::FAM_COLL)] >= 300,
        "collection family ran: {ran:?}"
    );
    assert!(
        ran[usize::from(crate::ext::FAM_MEMBER)] >= 300 * 7,
        "member family ran: {ran:?}"
    );
    assert_eq!(
        threshold(&m, 1 << 40, |l, x| l.steps = finite(x)),
        20776,
        "the baseline's exact step boundary"
    );
    let l = Limits {
        steps: finite(20775),
        ..Limits::default()
    };
    let (r, _) = run_with(&m, &l);
    assert!(
        matches!(r, Err(VmError::StepBudgetExceeded { .. })),
        "{r:?}"
    );
}

/// The same program with the proven key operations as `CollKey` (format v10): same output; the collection family
/// (which runs `CollKey`) and the member family (`push`, `is_empty`) both run; the exact step boundary is the generic
/// boundary minus exactly the work that no longer executes, per trip: the window copies of the four converted calls
/// (the module size difference), their 2 argument steps each, and the return-type resolution step of each generic call
/// whose result type is an open reference.
#[test]
fn coll_key_operations_keep_the_output_and_remove_exactly_the_protocol_steps() {
    let src = "fn main() {\n    let xs: List<Int> = []\n    let m: Map<Int, Int> = [:]\n    let s: Set<Int> = Set::of()\n    var i = 0\n    var c = 0\n    while i < 300 {\n        xs.push(i)\n        m[i % 37] = i\n        if s.insert(i % 41) { c = c + 1 }\n        if m.contains_key(i % 53) { c = c + 2 }\n        if s.contains(i % 29) { c = c + 3 }\n        if s.remove(i % 31) { c = c + 5 }\n        if xs.is_empty() { c = c + 7 }\n        if m.is_empty() { c = c + 11 }\n        if s.is_empty() { c = c + 13 }\n        i = i + 1\n    }\n    print(c, xs.len(), m.len(), s.len())\n}\n";
    let generic = {
        let _g = crate::coll_key_tests::GenericLowering::on();
        compile(src)
    };
    let m = compile(src);
    // `xs.push(i)` (an `Int` element) is the fifth proven operation (`CollKey` `ListPush`).
    assert_eq!(coll_key_count(&m), 5, "the five proven key operations");
    assert_eq!(coll_key_count(&generic), 0);
    crate::ext::EXECUTED.with(|c| c.set([0; crate::ext::FAMILIES]));
    let (r, out) = run_with(&m, &Limits::default());
    assert!(r.is_ok(), "{r:?}");
    assert_eq!(out, "2546 300 37 23\n");
    let ran = crate::ext::EXECUTED.with(std::cell::Cell::get);
    assert!(
        ran[usize::from(crate::ext::FAM_COLL)] >= 300 * 5,
        "collection family ran (IndexSet and the five CollKey per trip): {ran:?}"
    );
    assert!(
        ran[usize::from(crate::ext::FAM_MEMBER)] >= 300 * 3,
        "member family ran (three is_empty per trip): {ran:?}"
    );
    let copies = generic
        .functions
        .iter()
        .map(|f| f.code.len())
        .sum::<usize>() as u64
        - m.functions.iter().map(|f| f.code.len()).sum::<usize>() as u64;
    let resolve = generic
        .functions
        .iter()
        .flat_map(|f| f.code.iter())
        .filter(|i| {
            matches!(
                i,
                pura_bytecode::Instr::CallNativeT {
                    ret: pura_bytecode::TypeRef::Open(_),
                    ..
                }
            )
        })
        .count() as u64
        - m.functions
            .iter()
            .flat_map(|f| f.code.iter())
            .filter(|i| {
                matches!(
                    i,
                    pura_bytecode::Instr::CallNativeT {
                        ret: pura_bytecode::TypeRef::Open(_),
                        ..
                    }
                )
            })
            .count() as u64;
    let b = threshold(&m, 1 << 40, |l, x| l.steps = finite(x));
    assert_eq!(
        b,
        20776 - 300 * (copies + 5 * 2 + resolve),
        "generic boundary 20776 minus the removed protocol work (copies {copies}, resolution steps {resolve})"
    );
    let (r, _) = run_with(
        &m,
        &Limits {
            steps: finite(b - 1),
            ..Limits::default()
        },
    );
    assert!(
        matches!(r, Err(VmError::StepBudgetExceeded { .. })),
        "{r:?}"
    );
}

fn coll_key_count(m: &BytecodeModule) -> usize {
    m.functions
        .iter()
        .flat_map(|f| f.code.iter())
        .filter(|i| matches!(i, pura_bytecode::Instr::CollKey { .. }))
        .count()
}

/// Natives that share a signature are told apart by what they do: `Map.get` and `Map.remove` (key → `Option` of the
/// value), and `Set.insert`, `Set.remove` and `Set.contains` (element → `Bool`). The catalog can only check that a
/// native is bound to a function of the right shape; binding one of these to a sibling's function changes at least
/// one line of this output, whichever two are exchanged.
#[test]
fn collection_natives_with_one_signature_are_distinguished_by_their_behaviour() {
    let src = "fn show(o: Option<Int>) -> Int {\n    return match o {\n        Some(v) => v\n        None => -1\n    }\n}\n\
fn main() {\n    let m: Map<Int, Int> = [1: 10, 2: 20]\n    print(show(m.get(1)), m.len())\n    print(show(m.get(1)), m.len())\n    \
print(show(m.remove(1)), m.len())\n    print(show(m.remove(1)), m.len())\n    print(show(m.get(1)), m.len())\n    \
let s: Set<Int> = Set::of()\n    print(s.contains(5), s.len())\n    print(s.insert(5), s.len())\n    print(s.insert(5), s.len())\n    \
print(s.contains(5), s.len())\n    print(s.remove(5), s.len())\n    print(s.remove(5), s.len())\n    print(s.contains(5), s.len())\n}\n";
    let (res, out) = run(src);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(
        out,
        "10 2\n10 2\n10 1\n-1 1\n-1 1\nfalse 0\ntrue 1\nfalse 1\ntrue 1\ntrue 0\nfalse 0\nfalse 0\n"
    );
}
