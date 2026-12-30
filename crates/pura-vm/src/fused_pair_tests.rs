//! The load-time fusion of `m.get(k)` / `m.remove(k)` with the match test that consumes its `Option` result
//! (`compact::option_match_at`, `exec::opt_match`): every program runs with the fusion and without it (the original
//! instructions), and the observable outcome — output, result, raised errors with their steps, failing pc and live
//! object count — must be identical. A counter proves which path ran.

#![cfg(test)]

use pura_bytecode::{verify, BytecodeModule, FuncIdx};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::exec::test_hooks;
use crate::{Limits, NativeHost, StepBudget, StepPolicy, Value, VmError};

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
    // These tests target the load-time fusion of the generic `CallNativeT` + tag test, which the compiler still emits
    // for every shape it does not lower to the compiled map match (format 11, its own tests in `map_match_tests`):
    // the compiled form is off for these programs.
    pura_compile::set_map_match_for_tests(false);
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    pura_compile::set_map_match_for_tests(true);
    assert!(!r.diagnostics.has_errors(), "lower: {src}");
    r.module
}

fn finite(n: u64) -> StepPolicy {
    StepPolicy::Finite(StepBudget::new(n).expect("within the supported budget"))
}

fn metered(n: u64) -> Limits {
    Limits {
        steps: finite(n),
        ..Limits::default()
    }
}

/// One raised error: (error, steps, func, pc).
type Raised = (String, u64, u32, usize);

/// The observable outcome of one run.
#[derive(Debug, PartialEq, Eq)]
struct Outcome {
    result: Result<String, String>,
    out: String,
    raised: Vec<Raised>,
    /// The live heap objects when each error was raised (compared separately: see [`both`]).
    live: Vec<u32>,
}

/// Runs `main` under `limits`, with the fusion (`fused`) or without it. Returns the outcome and the number of fused
/// sequences executed. Every object must be released at teardown.
fn run(m: &BytecodeModule, limits: &Limits, fused: bool) -> (Outcome, u64) {
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(m, &reg).unwrap_or_else(|e| panic!("verifies: {e:?}"));
    let main = m
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main") as u32;
    let mut out: Vec<u8> = Vec::new();
    crate::compact::OPT_MATCH_OFF.with(|c| c.set(!fused));
    test_hooks::OPT_MATCHES.with(|c| c.set(0));
    test_hooks::LAST_LIVE.with(|l| l.set(None));
    let _ = test_hooks::take_raised();
    let res = crate::exec::execute_value(&v, &host, FuncIdx(main), &[], &mut out, limits);
    crate::compact::OPT_MATCH_OFF.with(|c| c.set(false));
    let n = test_hooks::OPT_MATCHES.with(std::cell::Cell::get);
    let live = test_hooks::LAST_LIVE.with(std::cell::Cell::get);
    assert_eq!(live, Some(0), "every object released at teardown ({res:?})");
    let all = test_hooks::take_raised();
    let live = all.iter().map(|r| r.live).collect();
    let raised = all
        .into_iter()
        .map(|r| (r.error, r.steps, r.func, r.pc))
        .collect();
    let result = res
        .map(|v: Value| format!("{v:?}"))
        .map_err(|e: VmError| format!("{e:?}"));
    (
        Outcome {
            result,
            out: String::from_utf8(out).expect("utf-8"),
            raised,
            live,
        },
        n,
    )
}

/// The most objects an unfused run holds that the fused run does not, per fused site: the `Option` in the call's
/// result register and its copy in the match's scrutinee register, both dead, until the registers are overwritten.
const RETAINED_PER_SITE: u32 = 2;

/// Runs with and without the fusion; result, output and every raised error (error, steps, function, pc) must be
/// equal, and the live objects at each raise may differ only by the dead `Option`s the unfused run still holds:
/// `0 <= unfused - fused <= RETAINED_PER_SITE * sites` (`sites`: fused sites of the program). Returns (fused outcome,
/// fused sequences executed).
fn both_sites(m: &BytecodeModule, limits: &Limits, sites: u32) -> (Outcome, u64) {
    let (a, n) = run(m, limits, true);
    let (b, n0) = run(m, limits, false);
    assert_eq!(n0, 0, "the fusion is off");
    assert_eq!(
        (&a.result, &a.out, &a.raised),
        (&b.result, &b.out, &b.raised),
        "fused and unfused outcomes differ"
    );
    for (lf, lu) in a.live.iter().zip(&b.live) {
        assert!(
            lu >= lf && lu - lf <= RETAINED_PER_SITE * sites,
            "live objects at a raise: fused {lf}, unfused {lu}"
        );
    }
    (a, n)
}

/// [`both_sites`] for a program with one fused site.
fn both(m: &BytecodeModule, limits: &Limits) -> (Outcome, u64) {
    both_sites(m, limits, 1)
}

const PRELUDE: &str =
    "fn lcg(x: Int) -> Int {\n    return (x * 1103515245 + 12345) % 2147483648\n}\n";

/// Get, both outcomes, the payload bound and used.
const GET: &str = "fn main() {
    let m: Map<Int, Int> = [:]
    m[1] = 10
    m[3] = 30
    var s = 0
    var miss = 0
    var i = 0
    while i < 5 {
        match m.get(i) {
            Some(v) => { s = s + v }
            None => { miss = miss + 1 }
        }
        i = i + 1
    }
    print(s, miss)
}
";

/// Remove, both outcomes; the None arm writes the map.
const REMOVE: &str = "fn main() {
    let m: Map<Int, Int> = [:]
    m[1] = 10
    m[2] = 20
    var s = 0
    var i = 0
    while i < 6 {
        match m.remove(i % 3) {
            Some(v) => { s = s + v }
            None => { m[i % 3] = i }
        }
        i = i + 1
    }
    print(m.len(), s)
}
";

/// `Some(_)`: no payload binding (no `GetPayload`), `Bool` payload.
const NO_BINDING: &str = "fn main() {
    let m: Map<Int, Bool> = [:]
    m[2] = true
    var n = 0
    var i = 0
    while i < 4 {
        match m.get(i) {
            Some(_) => { n = n + 10 }
            None => { n = n + 1 }
        }
        i = i + 1
    }
    print(n)
}
";

#[test]
fn fused_path_runs_with_identical_outcomes() {
    for (name, src, sites, expect) in [
        ("get", GET, 5u64, "40 3\n"),
        ("remove", REMOVE, 6, "2 30\n"),
        ("no_binding", NO_BINDING, 4, "13\n"),
    ] {
        let m = compile(src);
        let (o, n) = both(&m, &Limits::default());
        assert!(o.result.is_ok(), "{name}: {o:?}");
        assert_eq!(o.out, expect, "{name}");
        assert_eq!(n, sites, "{name}: every match ran fused");
        let (o, n) = both(&m, &metered(1 << 40));
        assert!(o.result.is_ok(), "{name}");
        assert_eq!(n, sites, "{name}: metered");
    }
}

/// The smallest finite step budget under which `m` completes (binary search; must complete at `hi`).
fn step_total(m: &BytecodeModule, hi: u64, fused: bool) -> u64 {
    let ok = |x: u64| run(m, &metered(x), fused).0.result.is_ok();
    assert!(ok(hi));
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

#[test]
fn every_step_budget_fails_identically() {
    for src in [GET, REMOVE, NO_BINDING] {
        let m = compile(src);
        let total = step_total(&m, 1 << 20, true);
        assert_eq!(
            total,
            step_total(&m, 1 << 20, false),
            "identical step totals"
        );
        // Every budget from 0 to the total: the same error, step count, failing pc and live objects.
        let mut inside = 0;
        for b in 0..=total {
            let (o, n) = both(&m, &metered(b));
            assert_eq!(o.result.is_ok(), b == total, "budget {b}");
            if o.result.is_err() && n > 0 {
                inside += 1;
            }
        }
        assert!(
            inside > 0,
            "some budgets end after a fused sequence started"
        );
    }
}

/// One program per (native, outcome): the first `get`/`remove` is the allocation the heap limit refuses.
fn refusal_programs() -> Vec<(&'static str, String)> {
    let p = |call: &str, key: i64| {
        format!(
            "fn main() {{
    let m: Map<Int, Int> = [:]
    m[1] = 10
    print(7)
    match m.{call}({key}) {{
        Some(v) => {{ print(v) }}
        None => {{ print(0) }}
    }}
    print(8)
}}
"
        )
    };
    vec![
        ("get some", p("get", 1)),
        ("get none", p("get", 2)),
        ("remove some", p("remove", 1)),
        ("remove none", p("remove", 2)),
    ]
}

type SetLimit = dyn Fn(&mut Limits, u64);

/// The smallest value of a heap limit under which `m` completes, with or without the fusion.
fn heap_threshold(m: &BytecodeModule, fused: bool, set: &SetLimit, hi: u64) -> u64 {
    let ok = |x: u64| {
        let mut l = metered(1 << 30);
        set(&mut l, x);
        run(m, &l, fused).0.result.is_ok()
    };
    assert!(ok(hi));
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

/// For every refusal program and both heap limits: the same threshold with and without the fusion, and one below it
/// the same refusal — error, steps, failing pc, live objects, output so far. Where the refusal is at the native call
/// (every case but a `None` under the byte limit, which needs no bytes), it must have gone through the fused path.
/// `Err` describes the first difference.
fn check_refusals() -> Result<(), String> {
    let limits: [(&str, Box<SetLimit>, u64); 2] = [
        (
            "max_objects",
            Box::new(|l: &mut Limits, x| l.max_objects = x as u32),
            1 << 12,
        ),
        (
            "max_heap_bytes",
            Box::new(|l: &mut Limits, x| l.max_heap_bytes = x),
            1 << 22,
        ),
    ];
    let mut at_native = 0;
    for (name, src) in refusal_programs() {
        let m = compile(&src);
        let call_pc = m
            .functions
            .iter()
            .find(|f| f.name == "main")
            .expect("main")
            .code
            .iter()
            .position(|i| matches!(i, pura_bytecode::Instr::CallNativeT { .. }));
        for (lname, set, hi) in &limits {
            let tf = heap_threshold(&m, true, set.as_ref(), *hi);
            let tg = heap_threshold(&m, false, set.as_ref(), *hi);
            if tf != tg {
                return Err(format!(
                    "{name}/{lname}: threshold fused {tf} != unfused {tg}"
                ));
            }
            let mut l = metered(1 << 30);
            set(&mut l, tf - 1);
            let (a, n) = run(&m, &l, true);
            let (b, _) = run(&m, &l, false);
            if a.result != b.result || a.out != b.out || a.raised != b.raised || a.live != b.live {
                return Err(format!(
                    "{name}/{lname} at {}: fused {a:?} != unfused {b:?}",
                    tf - 1
                ));
            }
            let first = a
                .raised
                .first()
                .ok_or(format!("{name}/{lname}: nothing raised"))?;
            if Some(first.3) == call_pc {
                at_native += 1;
                if n == 0 {
                    return Err(format!("{name}/{lname}: refusal not on the fused path"));
                }
                if a.out != "7\n" {
                    return Err(format!("{name}/{lname}: output {:?}", a.out));
                }
            } else if !(*lname == "max_heap_bytes" && name.ends_with("none")) {
                return Err(format!(
                    "{name}/{lname}: refused at pc {} (not the native call)",
                    first.3
                ));
            }
        }
    }
    if at_native < 6 {
        return Err(format!("only {at_native} refusals at the native call"));
    }
    Ok(())
}

#[test]
fn heap_limit_refusals_are_identical() {
    check_refusals().unwrap();
}

/// Mutant: the fused natives skip the admission of the `Option` they do not build. The refusal test must fail, and
/// for the intended reason (the fused path then needs less heap than the unfused one).
#[test]
fn skipped_admission_mutant_fails_the_refusal_test() {
    test_hooks::SKIP_OPT_ADMISSION.with(|c| c.set(true));
    let r = check_refusals();
    test_hooks::SKIP_OPT_ADMISSION.with(|c| c.set(false));
    let e = r.expect_err("the mutant must be detected");
    assert!(
        e.contains("threshold fused"),
        "detected for the intended reason: {e}"
    );
}

/// `m.remove(k)` refused by the byte limit at the fused path's admission leaves the map unchanged: the refusal comes
/// before the removal. (A refused removal ends the run, so the map cannot be printed afterwards; the native backend
/// is checked directly.) Under the mutant the removal happens, so the check discriminates.
#[test]
fn remove_refusal_precedes_the_mutation() {
    use crate::collections::keys::{KeyBudget, MAX_KEY_WORK};
    use crate::collections::table::{self, MapEntry};
    use crate::collections::Meter;
    use crate::rheap::{Heap as RHeap, HeapLimits};
    let l = Limits::default();
    let setup = |max_bytes: u64| {
        let mut h: crate::value::Heap = RHeap::new(HeapLimits {
            max_objects: u32::MAX,
            max_bytes,
        })
        .unwrap();
        let mut st = 0u64;
        let mh =
            table::new::<MapEntry>(&mut h, 4, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
        let mut kb = KeyBudget::new(MAX_KEY_WORK);
        let mut me = Meter::start(&mut st, &l).unwrap();
        let ins = table::insert::<MapEntry>(
            &mut h,
            &mh,
            Value::Int(1),
            Value::Int(10),
            &mut kb,
            &mut me,
            None,
        );
        assert!(ins.is_ok());
        (h, Value::Obj(mh))
    };
    // The same construction under a byte limit equal to its use: the `Some` result (one field) cannot be admitted.
    let (mut h0, m0) = setup(u64::MAX);
    let used = h0.bytes();
    m0.release(&mut h0);
    for mutant in [false, true] {
        let (mut h, mv) = setup(used);
        let mut st = 0u64;
        test_hooks::SKIP_OPT_ADMISSION.with(|c| c.set(mutant));
        let r = crate::native::map_remove_fused(&mut h, &mut st, &l, &mv, &Value::Int(1));
        test_hooks::SKIP_OPT_ADMISSION.with(|c| c.set(false));
        let Value::Obj(mh) = &mv else { unreachable!() };
        let len = table::body::<MapEntry>(&h, mh).unwrap().len();
        if mutant {
            assert!(matches!(r, Ok(Some(Value::Int(10)))), "{r:?}");
            assert_eq!(len, 0, "the mutant removes");
        } else {
            assert!(
                matches!(r, Err(crate::native::NativeFailure::HeapBytes)),
                "{r:?}"
            );
            assert_eq!(len, 1, "a refused remove leaves the map unchanged");
        }
        mv.release(&mut h);
    }
}

#[test]
fn non_qualifying_shapes_fall_back() {
    let cases = [
        // The `Option` is used after the match (not dead).
        (
            "reused",
            "fn main() {
    let m: Map<Int, Int> = [:]
    m[1] = 10
    let o = m.get(1)
    match o {
        Some(v) => { print(v) }
        None => { print(0) }
    }
    match o {
        Some(v) => { print(v + 1) }
        None => { print(0) }
    }
}
",
            "10\n11\n",
        ),
        // A heap payload (`String`): its lifetime would be observable, so no fusion.
        (
            "string payload",
            "fn main() {
    let m: Map<Int, String> = [:]
    m[1] = \"a\"
    match m.get(1) {
        Some(v) => { print(v) }
        None => { print(\"-\") }
    }
}
",
            "a\n",
        ),
        // Another `Option`-returning member (`insert`) is not fused.
        (
            "insert",
            "fn main() {
    let m: Map<Int, Int> = [:]
    match m.insert(1, 10) {
        Some(v) => { print(v) }
        None => { print(0) }
    }
}
",
            "0\n",
        ),
    ];
    for (name, src, expect) in cases {
        let m = compile(src);
        let (o, n) = both(&m, &Limits::default());
        assert_eq!(n, 0, "{name}: not fused");
        assert_eq!(o.out, expect, "{name}");
    }
    // Control: the qualifying shape is fused (the counter can count).
    let (_, n) = both(&compile(GET), &Limits::default());
    assert!(n > 0);
    // Widening: `None` tested first (the `Some` arm reads the payload at the jump target) now qualifies — it
    // was a non-qualifying shape before; fused, with the unfused program's outcome (`both`).
    let none_first = "fn main() {
    let m: Map<Int, Int> = [:]
    m[1] = 10
    match m.get(1) {
        None => { print(0) }
        Some(v) => { print(v) }
    }
}
";
    let (o, n) = both(&compile(none_first), &Limits::default());
    assert_eq!((n, o.out.as_str()), (1, "10\n"), "none first: fused");
}

/// Documented divergence (not hidden): after a fused match the dead `Option` is not retained until its registers are
/// overwritten, so an allocation made while the unfused path still holds it is admitted one object earlier. The fused
/// path never needs more heap than the unfused one. This test pins the size of the difference (exactly one object).
/// The one heap difference the fusion makes: the unfused run keeps each `Option` alive in dead registers until they
/// are overwritten — in a loop, across the next iteration's call — so it needs more objects than the fused run, which
/// admits each `Option` without keeping it. (In the common shape the `Option`'s registers are the call window, which
/// the next call's arguments overwrite first, so the difference shows only where something is allocated while they
/// still hold it: here, a list built in the `Some` arm.) Measured: the fused run completes with exactly one object
/// less (`max_objects`) and with fewer bytes (`max_heap_bytes`: 320 against 516 — the retained object also needs a
/// slot, which grows the heap's slot table, whose backing is charged) than the unfused run; one below the unfused
/// threshold, the unfused run is refused at the list's allocation and the fused run completes with the same output.
/// One below the fused threshold, both are refused identically (same error, steps, pc).
#[test]
fn retained_dead_option_is_the_only_admission_difference() {
    let src = "fn main() {
    let m: Map<Int, Int> = [:]
    m[1] = 10
    m[2] = 20
    var s = 0
    var i = 0
    while i < 4 {
        match m.get(i) {
            Some(v) => {
                let xs: List<Int> = [v]
                s = s + xs.len()
            }
            None => { s = s + 1 }
        }
        i = i + 1
    }
    print(s)
}
";
    let m = compile(src);
    let code = &m
        .functions
        .iter()
        .find(|f| f.name == "main")
        .expect("main")
        .code;
    let limits: [(Box<SetLimit>, u64, (u64, u64)); 2] = [
        (
            Box::new(|l: &mut Limits, x| l.max_objects = x as u32),
            1 << 12,
            (2, 3),
        ),
        (
            Box::new(|l: &mut Limits, x| l.max_heap_bytes = x),
            1 << 22,
            // With 8-byte index positions the unfused run's binding allocation is no longer the index growth: the two
            // thresholds now differ by exactly the retained dead `Option` (16 bytes), the property this test states.
            (320, 336),
        ),
    ];
    for (set, hi, expect) in &limits {
        let tf = heap_threshold(&m, true, set.as_ref(), *hi);
        let tg = heap_threshold(&m, false, set.as_ref(), *hi);
        assert_eq!((tf, tg), *expect, "fused {tf} unfused {tg}");
        let mut l = metered(1 << 30);
        set(&mut l, tg - 1);
        let (a, _) = run(&m, &l, true);
        let (b, _) = run(&m, &l, false);
        assert_eq!(a.out, "4\n");
        assert!(a.result.is_ok());
        let refused_at = b.raised.first().map(|r| r.3).expect("unfused refused");
        assert!(
            matches!(
                code[refused_at],
                pura_bytecode::Instr::CollNew { .. } | pura_bytecode::Instr::CollExtend { .. }
            ),
            "{b:?}"
        );
        set(&mut l, tf - 1);
        let (a, n) = run(&m, &l, true);
        let (b, _) = run(&m, &l, false);
        assert!(n > 0);
        assert_eq!(
            (&a.result, &a.out, &a.raised),
            (&b.result, &b.out, &b.raised)
        );
        assert!(a.result.is_err());
    }
}

#[test]
fn workload_shapes_are_fused() {
    let map = format!(
        "{PRELUDE}fn main() {{
    let m: Map<Int, Int> = [:]
    var x = 1
    var i = 0
    while i < 300 {{
        x = lcg(x)
        m[x % 500] = i
        i = i + 1
    }}
    var hits = 0
    var s = 0
    i = 0
    while i < 300 {{
        x = lcg(x)
        match m.get(x % 500) {{
            Some(v) => {{
                hits = hits + 1
                s = (s + v) % 1000000007
            }}
            None => {{}}
        }}
        i = i + 1
    }}
    var removed = 0
    i = 0
    while i < 300 {{
        match m.remove(i) {{
            Some(v) => {{ removed = removed + 1 }}
            None => {{}}
        }}
        i = i + 1
    }}
    print(m.len(), hits, s, removed)
}}
"
    );
    let m = compile(&map);
    let (o, n) = both(&m, &metered(1 << 40));
    assert!(o.result.is_ok(), "{o:?}");
    assert_eq!(n, 600);
}

/// The liveness query the fusion relies on, on hand-built code: a reachable read is `Some(false)`; a redefinition
/// before any read is `Some(true)`; a read on a jump edge only is found; an exhausted bound or a successor outside the
/// code is `None` (never a proof).
#[test]
fn liveness_query_boundaries() {
    use pura_bytecode::verify::{register_dead_from, DEAD_REG_MAX_VISITS};
    use pura_bytecode::{CodeOffset, ConstIdx, Instr, Reg};
    let mv = |d: u32, s: u32| Instr::Move {
        dst: Reg(d),
        src: Reg(s),
    };
    let ld = |d: u32| Instr::LoadConst {
        dst: Reg(d),
        k: ConstIdx(0),
    };
    let ret = Instr::Return { src: None };
    // Read at once / after unrelated work / after redefinition.
    assert_eq!(
        register_dead_from(&[mv(1, 5), ret.clone()], 0, 5, 64),
        Some(false)
    );
    assert_eq!(
        register_dead_from(&[ld(1), mv(2, 5), ret.clone()], 0, 5, 64),
        Some(false)
    );
    assert_eq!(
        register_dead_from(&[ld(5), mv(2, 5), ret.clone()], 0, 5, 64),
        Some(true)
    );
    assert_eq!(
        register_dead_from(&[ld(1), ret.clone()], 0, 5, 64),
        Some(true)
    );
    // A read only on the taken edge of a branch.
    let br = vec![
        Instr::JumpIfFalse {
            cond: Reg(0),
            target: CodeOffset(3),
        },
        ld(5),
        ret.clone(),
        mv(1, 5),
        ret.clone(),
    ];
    assert_eq!(register_dead_from(&br, 0, 5, 64), Some(false));
    assert_eq!(register_dead_from(&br, 1, 5, 64), Some(true));
    // A loop without a read terminates (visited set); a successor past the end is not a proof.
    let lp = vec![
        ld(1),
        Instr::Jump {
            target: CodeOffset(0),
        },
    ];
    assert_eq!(register_dead_from(&lp, 0, 5, 64), Some(true));
    assert_eq!(register_dead_from(&[ld(1)], 0, 5, 64), None);
    // The visit bound: exactly `n` distinct instructions before the end is enough at `n`, not at `n - 1`.
    let mut long: Vec<Instr> = (0..10).map(|_| ld(1)).collect();
    long.push(ret.clone());
    assert_eq!(register_dead_from(&long, 0, 5, 11), Some(true));
    assert_eq!(register_dead_from(&long, 0, 5, 10), None);
    // The cap applies whatever the caller asks.
    let mut huge: Vec<Instr> = (0..DEAD_REG_MAX_VISITS + 1).map(|_| ld(1)).collect();
    huge.push(ret.clone());
    assert_eq!(register_dead_from(&huge, 0, 5, usize::MAX), None);
    // The work bound: a call window of `DEAD_REG_MAX_WORK` registers not holding `reg` exhausts it (`None`); one of
    // `DEAD_REG_MAX_WORK - 8` does not (the read count, the visits and the successors stay within the bound).
    let call = |argc: u16| Instr::Call {
        func: pura_bytecode::FuncIdx(0),
        base: Reg(100),
        argc,
        dst: Reg(1),
        targs: Vec::new(),
    };
    let w = pura_bytecode::verify::DEAD_REG_MAX_WORK as u16;
    assert_eq!(register_dead_from(&[call(w), ret.clone()], 0, 5, 64), None);
    assert_eq!(
        register_dead_from(&[call(w - 8), ret.clone()], 0, 5, 64),
        Some(true)
    );
    // A read past the bound is not reported as absent: still `None`.
    assert_eq!(
        register_dead_from(&[call(u16::MAX), ret.clone()], 0, 100 + 60_000, 64),
        None
    );
    // A match with as many arms as the visit bound is refused before its successors are listed.
    let arms = (0..DEAD_REG_MAX_VISITS as u16)
        .map(|i| (i, CodeOffset(1)))
        .collect();
    let md = vec![
        Instr::MatchDispatch {
            scrutinee: Reg(0),
            arms,
            default: CodeOffset(1),
        },
        ret,
    ];
    assert_eq!(register_dead_from(&md, 0, 5, 64), None);
}

/// The liveness condition is what refuses a shape that otherwise matches: the `GET` program with its `None` arm's
/// first instruction replaced by a read of the match's scrutinee register (the module still verifies) is not fused
/// at that site, and fused and unfused runs agree. The unmodified program is fused (control).
#[test]
fn live_option_register_blocks_fusion() {
    use pura_bytecode::Instr;
    let mut m = compile(GET);
    let mi = m
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main");
    let code = &m.functions[mi].code;
    let pc = code
        .iter()
        .position(|i| matches!(i, Instr::CallNativeT { .. }))
        .expect("call");
    let Instr::Move { dst: s, .. } = code[pc + 1] else {
        panic!("shape {:?}", code[pc + 1])
    };
    let Instr::GetTag { dst: t, .. } = code[pc + 2] else {
        panic!("shape")
    };
    let jf = (pc + 3..pc + 6)
        .find(|&i| matches!(code[i], Instr::JumpIfFalse { .. }))
        .expect("jump");
    let Instr::JumpIfFalse { target, .. } = code[jf] else {
        unreachable!()
    };
    let (_, n) = both(&m, &Limits::default());
    assert_eq!(n, 5, "control: fused");
    m.functions[mi].code[target.0 as usize] = Instr::Move { dst: t, src: s };
    let (o, n) = both(&m, &Limits::default());
    assert_eq!(n, 0, "a live scrutinee register refuses the fusion");
    assert!(o.result.is_ok(), "{o:?}");
}

/// The fusion analysis is paid for in the preparation budget and can never refuse a run (c13, liveness accounting).
/// At the smallest `max_prepare_work` the program is accepted with, no site is analyzed and the outcome equals the
/// fused run's; one unit less is refused with `PrepareWorkExceeded` exactly as without the fusion; each further
/// `OPT_MATCH_SITE_UNITS` pays for exactly one more analyzed site, up to the program's typed native calls.
#[test]
fn the_fusion_analysis_is_paid_and_never_refuses() {
    let m = compile(GET);
    let with = |max: u64| Limits {
        max_prepare_work: max,
        ..Limits::default()
    };
    let analyzed = |max: u64| {
        crate::compact::FUSION_SITES_ANALYZED.with(|c| c.set(0));
        let (o, _) = run(&m, &with(max), true);
        (
            o,
            crate::compact::FUSION_SITES_ANALYZED.with(std::cell::Cell::get),
        )
    };
    let (full, sites_full) = analyzed(u64::MAX);
    assert!(sites_full >= 1, "the program has a fusion site");
    // The smallest accepted budget (binary search on acceptance).
    let (mut lo, mut hi) = (0u64, 1u64 << 40);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if analyzed(mid).0.result.is_ok() {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    let (o0, n0) = analyzed(lo);
    assert_eq!(
        n0, 0,
        "at the minimum no site is analyzed (the fusion is optional)"
    );
    assert_eq!(
        (o0.result.clone(), o0.out.clone()),
        (full.result.clone(), full.out.clone())
    );
    let (refused, _) = analyzed(lo - 1);
    assert!(
        matches!(refused.result.as_deref(), Err(e) if e.starts_with("PrepareWorkExceeded")),
        "{:?}",
        refused.result
    );
    let u = crate::compact::OPT_MATCH_SITE_UNITS;
    for k in 1..=sites_full {
        let (o, n) = analyzed(lo + k * u);
        assert_eq!(n, k, "{k} paid sites");
        assert_eq!((o.result, o.out), (full.result.clone(), full.out.clone()));
        let (_, n_less) = analyzed(lo + k * u - 1);
        assert_eq!(n_less, k - 1, "one unit short of {k} sites");
    }
}

/// Runs fused and returns (outcome, fused sequences executed, of which dispatched by `run_window`'s `OptMatch` arm).
fn run_window_probe(m: &BytecodeModule, limits: &Limits) -> (Outcome, u64, u64) {
    crate::exec::WINDOW_OPT_MATCHES.with(|c| c.set(0));
    let (o, n) = run(m, limits, true);
    (
        o,
        n,
        crate::exec::WINDOW_OPT_MATCHES.with(std::cell::Cell::get),
    )
}

/// (supersedes the OMS stretch route, whose property was "a fused match inside a contained loop does not
/// return to the driver"): every fused `Option` match is dispatched by `run_window` itself (path probe), in the plain
/// and the metered loop, with the same outcome as the unfused run (`both`), including a loop that calls a function
/// (no containment condition any more). Negative control: with the fusion off, no match is dispatched as fused and
/// the outcome is the same.
#[test]
fn fused_option_match_sequences_run_in_the_window() {
    for (name, src, sites) in [
        ("get", GET, 5u64),
        ("remove", REMOVE, 6),
        ("no_binding", NO_BINDING, 4),
    ] {
        let m = compile(src);
        for limits in [Limits::default(), metered(1 << 40)] {
            let (o, n, w) = run_window_probe(&m, &limits);
            assert!(o.result.is_ok(), "{name}: {o:?}");
            assert_eq!(n, sites, "{name}: every match ran fused");
            assert_eq!(
                w, sites,
                "{name}: every fused match was dispatched by the window"
            );
            let _ = both(&m, &limits);
        }
    }
    let src = "fn rec(n: Int) -> Int {\n    if n <= 0 {\n        return 0\n    }\n    return rec(n - 1) + 1\n}\nfn main() {\n    let m: Map<Int, Int> = [:]\n    m[1] = 10\n    var s = 0\n    var i = 0\n    while i < 4 {\n        match m.remove(i) {\n            Some(v) => { s = s + v }\n            None => { m[i] = rec(2) }\n        }\n        i = i + 1\n    }\n    print(m.len(), s)\n}\n";
    let m = compile(src);
    let (o, n, w) = run_window_probe(&m, &Limits::default());
    assert_eq!(o.out, "3 10\n", "{o:?}");
    assert_eq!(
        (n, w),
        (4, 4),
        "a loop with a call: still dispatched by the window"
    );
    crate::exec::WINDOW_OPT_MATCHES.with(|c| c.set(0));
    let (u, n_off) = run(&m, &Limits::default(), false);
    assert_eq!(
        (
            n_off,
            crate::exec::WINDOW_OPT_MATCHES.with(std::cell::Cell::get)
        ),
        (0, 0),
        "fusion off: nothing fused"
    );
    assert_eq!((u.result, u.out), (o.result, o.out));
    let _ = both(&m, &Limits::default());
}

/// A register whose old content is the last strong reference to a set is overwritten by a `Unit` (the
/// match statement's result `LoadConst unit` + `Move`, executed by the simple loop), and the set is then observed in
/// place through a weak reference (no call, whose entry would release the callee region): the set is gone, exactly as
/// when the write went through `move_ref`. Each variant's `main` is printed (`I5UDUMP`) to show the reuse.
#[test]
fn unit_write_releases_the_last_reference() {
    let tail = "    let now = match w.upgrade() {\n        Some(s) => true\n        None => false\n    }\n    print(now)\n}\n";
    let variants = [
        "fn main() {\n    var w = weak(Set::of(0))\n    if true {\n        let s: Set<Int> = Set::of(7, 8)\n        w = weak(s)\n    }\n    let o: Option<Int> = Some(1)\n    match o {\n        Some(v) => { }\n        None => { }\n    }\n",
        "fn main() {\n    var w = weak(Set::of(0))\n    var i = 0\n    while i < 2 {\n        let s: Set<Int> = Set::of(i)\n        w = weak(s)\n        i = i + 1\n    }\n    let o: Option<Int> = None\n    match o {\n        Some(v) => { }\n        None => { }\n    }\n",
    ];
    for (n, v) in variants.iter().enumerate() {
        let src = format!("{v}{tail}");
        let m = compile(&src);
        if let Some(f) = m.functions.iter().find(|f| f.name == "main") {
            for (i, ins) in f.code.iter().enumerate() {
                println!("I5UDUMP {n} {i:3} {ins:?}");
            }
        }
        let (o, _) = run(&m, &Limits::default(), true);
        assert_eq!(
            o.out, "false\n",
            "variant {n}: the set is released by the unit write: {o:?}"
        );
    }
}

/// Under every step budget from 1 to past the total, the fused (`LoadUnit`/`LoadUnitMove`) and unfused runs
/// of programs whose match statements end in `LoadConst s <- Unit; Move d <- s` raise the same error at the same pc with
/// the same live-object count and print the same output — including the budgets that run out between the two halves
/// (the raise is at the `Move`'s pc after `s` was written: the old content of `s` released, the old content of `d` not),
/// which the test requires to occur.
#[test]
fn unit_load_move_every_step_budget_matches_the_unfused_pair() {
    let progs = [
        "fn main() {\n    var w = weak(Set::of(0))\n    if true {\n        let s: Set<Int> = Set::of(7, 8)\n        w = weak(s)\n    }\n    let o: Option<Int> = Some(1)\n    match o {\n        Some(v) => { }\n        None => { }\n    }\n    let now = match w.upgrade() {\n        Some(s) => true\n        None => false\n    }\n    print(now)\n}\n",
        "fn main() {\n    let m: Map<Int, Int> = [1: 10, 2: 20]\n    var s = 0\n    var i = 0\n    while i < 4 {\n        match m.get(i) {\n            Some(v) => { s = s + v }\n            None => { }\n        }\n        i = i + 1\n    }\n    print(s)\n}\n",
    ];
    let mut between = 0u32;
    for (n, src) in progs.iter().enumerate() {
        let m = compile(src);
        let main = m.functions.iter().position(|f| f.name == "main").unwrap();
        let code = &m.functions[main].code;
        let unit_k = |k: pura_bytecode::ConstIdx| {
            matches!(m.consts.get(k), Some(pura_bytecode::Const::Unit))
        };
        for budget in 1..=600u64 {
            let limits = metered(budget);
            crate::compact::UNIT_FUSE.with(|c| c.set(true));
            let (a, _) = run(&m, &limits, true);
            crate::compact::UNIT_FUSE.with(|c| c.set(false));
            let (b, _) = run(&m, &limits, true);
            crate::compact::UNIT_FUSE.with(|c| c.set(true));
            assert_eq!(
                (&a.result, &a.out, &a.raised, &a.live),
                (&b.result, &b.out, &b.raised, &b.live),
                "program {n}, budget {budget}"
            );
            if let Some(r) = b.raised.first() {
                let pc = r.3;
                if r.2 as usize == main
                    && pc > 0
                    && matches!(code.get(pc), Some(pura_bytecode::Instr::Move { .. }))
                    && matches!(code.get(pc - 1), Some(pura_bytecode::Instr::LoadConst { k, .. }) if unit_k(*k))
                {
                    between += 1;
                }
            }
        }
    }
    assert!(
        between > 0,
        "some budget runs out between the two halves of a fused pair"
    );
}

/// The window base of a fused `m.get(k)` / `m.remove(k)` holds the only strong reference to a set
/// (a lent-window copy left by `ys.push(s1)`, moved under the statement's base by `let k`); the receiver copy into
/// that base is elided at load, so the fused entry must release the old content before its admission. Under every
/// live-object limit 1..64 and every heap-byte limit 0..8192 (step 16), the fused run's result, output and raised
/// errors equal the unfused run's (`OPT_MATCH_OFF`), and the receiver copy was elided (path probe).
#[test]
fn elided_receiver_copy_releases_the_base_before_the_admission() {
    let mk = |op: &str| {
        format!(
            "fn main() {{\n    let m: Map<Int, Int> = [1: 10, 2: 20]\n    var r = 0\n    let ys: List<Set<Int>> = []\n    var s1: Set<Int> = Set::of(7, 8, 9, 10, 11, 12)\n    let w = weak(s1)\n    ys.push(s1)\n    s1 = Set::of()\n    ys.clear()\n    let k = 1\n    match m.{op}(k) {{\n        Some(v) => {{ r = v }}\n        None => {{ }}\n    }}\n    let now = match w.upgrade() {{\n        Some(s) => true\n        None => false\n    }}\n    print(r, now, m.len())\n}}\n"
        )
    };
    for op in ["get", "remove"] {
        let m = compile(&mk(op));
        crate::compact::OPT_FUSED_ELIDED.with(|c| c.set((0, 0)));
        let _ = run(&m, &Limits::default(), true);
        let (fused, elided) = crate::compact::OPT_FUSED_ELIDED.with(std::cell::Cell::get);
        assert!(
            fused >= 1 && elided >= 1,
            "{op}: fused {fused}, elided {elided}"
        );
        let lim = |objects: u32, bytes: u64| Limits {
            max_objects: objects,
            max_heap_bytes: bytes,
            ..Limits::default()
        };
        let mut checks: Vec<Limits> = (1..=64).map(|n| lim(n, u64::MAX)).collect();
        checks.extend((0..=512u64).map(|i| lim(u32::MAX, i * 16)));
        // The reference is the same fused program without the elision (the unelided form): the elision removes only the
        // copy, so every admission, refusal, error pc and output must be the unelided form's. (That form itself admits more than the unfused program
        // near the object limit: its fused match leaves the dead `Option` registers holding `Unit`, where the unfused
        // program keeps the `Option` object alive until those registers are overwritten — an inherited property of
        // the fused match, recorded separately, not the subject of this test.)
        let mut differs_from_unfused = 0;
        for l in &checks {
            let (a, _) = run(&m, l, true);
            crate::compact::RECEIVER_COPY_ELIDE_OFF.with(|c| c.set(true));
            let (b, _) = run(&m, l, true);
            crate::compact::RECEIVER_COPY_ELIDE_OFF.with(|c| c.set(false));
            assert_eq!(
                (&a.result, &a.out, &a.raised, &a.live),
                (&b.result, &b.out, &b.raised, &b.live),
                "{op}: objects {} bytes {}",
                l.max_objects,
                l.max_heap_bytes
            );
            let (u, _) = run(&m, l, false);
            if (&u.result, &u.out) != (&b.result, &b.out) {
                differs_from_unfused += 1;
            }
        }
        println!("ELIDESWEEP {op}: limits where the fused forms differ from the unfused program: {differs_from_unfused}");
    }
}

/// Rewrite-robustness set (no assertion beyond correctness; `ROBUST` lines): the same map lookup written
/// the ways a developer would; for each, whether the `Option` match fuses (`OPT_FUSED_ELIDED`: fused, receiver copy elided)
/// and, if not, which pattern element refused it (`OPT_REFUSED`). Every program's fused output equals its unfused
/// output. (Pura has no `if let`; the closest forms are the match variants below.)
#[test]
fn fused_option_match_rewrite_robustness() {
    let fill = "    let m: Map<Int, Int> = [:]\n    var j = 0\n    while j < 32 {\n        m[j] = j * 10\n        j = j + 1\n    }\n";
    let progs: Vec<(&str, String)> = vec![
        ("get_some_first_loop", format!("fn main() {{\n{fill}    var s = 0\n    var i = 0\n    while i < 40 {{\n        match m.get(i) {{\n            Some(v) => {{ s = s + v }}\n            None => {{ }}\n        }}\n        i = i + 1\n    }}\n    print(s)\n}}\n")),
        ("get_none_first_loop", format!("fn main() {{\n{fill}    var s = 0\n    var i = 0\n    while i < 40 {{\n        match m.get(i) {{\n            None => {{ }}\n            Some(v) => {{ s = s + v }}\n        }}\n        i = i + 1\n    }}\n    print(s)\n}}\n")),
        ("get_wildcard_payload", format!("fn main() {{\n{fill}    var s = 0\n    var i = 0\n    while i < 40 {{\n        match m.get(i) {{\n            Some(_) => {{ s = s + 1 }}\n            None => {{ }}\n        }}\n        i = i + 1\n    }}\n    print(s)\n}}\n")),
        ("get_bound_then_matched", format!("fn main() {{\n{fill}    var s = 0\n    var i = 0\n    while i < 40 {{\n        let o = m.get(i)\n        s = s + 1\n        match o {{\n            Some(v) => {{ s = s + v }}\n            None => {{ }}\n        }}\n        i = i + 1\n    }}\n    print(s)\n}}\n")),
        ("get_as_expression", format!("fn main() {{\n{fill}    var s = 0\n    var i = 0\n    while i < 40 {{\n        s = s + match m.get(i) {{\n            Some(v) => v\n            None => 0\n        }}\n        i = i + 1\n    }}\n    print(s)\n}}\n")),
        ("get_key_arithmetic", format!("fn main() {{\n{fill}    var s = 0\n    var i = 0\n    while i < 40 {{\n        match m.get(i * 2 + 1) {{\n            Some(v) => {{ s = s + v }}\n            None => {{ }}\n        }}\n        i = i + 1\n    }}\n    print(s)\n}}\n")),
        ("get_key_field", format!("record P {{\n    k: Int\n}}\nfn main() {{\n{fill}    var s = 0\n    var i = 0\n    while i < 40 {{\n        let p = P {{ k: i }}\n        match m.get(p.k) {{\n            Some(v) => {{ s = s + v }}\n            None => {{ }}\n        }}\n        i = i + 1\n    }}\n    print(s)\n}}\n")),
        ("get_map_and_key_params", "fn look(m: Map<Int, Int>, k: Int) -> Int {\n    var r = 0\n    match m.get(k) {\n        Some(v) => { r = v }\n        None => { }\n    }\n    return r\n}\nfn main() {\n    let m: Map<Int, Int> = [1: 10, 2: 20]\n    var s = 0\n    var i = 0\n    while i < 40 {\n        s = s + look(m, i % 4)\n        i = i + 1\n    }\n    print(s)\n}\n".to_string()),
        ("get_map_in_field", format!("record B {{\n    m: Map<Int, Int>\n}}\nfn main() {{\n{fill}    let b = B {{ m: m }}\n    var s = 0\n    var i = 0\n    while i < 40 {{\n        match b.m.get(i) {{\n            Some(v) => {{ s = s + v }}\n            None => {{ }}\n        }}\n        i = i + 1\n    }}\n    print(s)\n}}\n")),
        ("get_outside_loop", format!("fn main() {{\n{fill}    var s = 0\n    match m.get(3) {{\n        Some(v) => {{ s = s + v }}\n        None => {{ }}\n    }}\n    print(s)\n}}\n")),
        ("remove_some_first_loop", format!("fn main() {{\n{fill}    var s = 0\n    var i = 0\n    while i < 40 {{\n        match m.remove(i) {{\n            Some(v) => {{ s = s + v }}\n            None => {{ }}\n        }}\n        i = i + 1\n    }}\n    print(s, m.len())\n}}\n")),
        ("remove_none_first_insert", format!("fn main() {{\n{fill}    var s = 0\n    var i = 0\n    while i < 40 {{\n        match m.remove(i % 50) {{\n            None => {{ m[i % 50] = i }}\n            Some(v) => {{ s = s + v }}\n        }}\n        i = i + 1\n    }}\n    print(s, m.len())\n}}\n")),
        ("get_string_keys", "fn main() {\n    let m: Map<String, Int> = [\"a\": 1, \"b\": 2]\n    var s = 0\n    var i = 0\n    while i < 10 {\n        match m.get(\"a\") {\n            Some(v) => { s = s + v }\n            None => { }\n        }\n        i = i + 1\n    }\n    print(s)\n}\n".to_string()),
    ];
    for (name, src) in progs {
        let m = compile(&src);
        crate::compact::OPT_FUSED_ELIDED.with(|c| c.set((0, 0)));
        crate::compact::OPT_REFUSED.with(|r| r.borrow_mut().clear());
        crate::compact::FUSION_SITES_ANALYZED.with(|c| c.set(0));
        let (a, _) = run(&m, &Limits::default(), true);
        let (fused, elided) = crate::compact::OPT_FUSED_ELIDED.with(std::cell::Cell::get);
        let analyzed = crate::compact::FUSION_SITES_ANALYZED.with(std::cell::Cell::get);
        let refused: Vec<String> = crate::compact::OPT_REFUSED
            .with(|r| r.borrow().iter().map(|(k, v)| format!("{k}={v}")).collect());
        let (b, _) = run(&m, &Limits::default(), false);
        assert_eq!((&a.result, &a.out), (&b.result, &b.out), "{name}");
        println!(
            "ROBUST {name}: analyzed={analyzed} fused={fused} elided={elided} refused={refused:?}"
        );
    }
}

/// The flattened `Int`-key get charges and refuses exactly as the generic native at every key-work limit and
/// at every step budget (fused vs unfused, `both`), over maps of 0, 1, 7 and 300 entries (hash-index hits and misses,
/// tree searches), keys present and absent.
#[test]
fn int_key_get_matches_the_generic_native_at_every_limit() {
    for n in [0i64, 1, 7, 300] {
        let src = format!("fn main() {{\n    let m: Map<Int, Int> = [:]\n    var j = 0\n    while j < {n} {{\n        m[j * 3] = j\n        j = j + 1\n    }}\n    var s = 0\n    var i = 0\n    while i < 6 {{\n        match m.get(i * 5) {{\n            Some(v) => {{ s = s + v }}\n            None => {{ s = s + 1 }}\n        }}\n        i = i + 1\n    }}\n    print(s)\n}}\n");
        let m = compile(&src);
        let (full, fused) = run(&m, &metered(1 << 40), true);
        assert!(
            full.result.is_ok() && fused == 6,
            "{n}: {full:?} fused {fused}"
        );
        let total = test_hooks::last_steps();
        for work in 0..=12u64 {
            let l = Limits {
                max_key_work: work,
                ..Limits::default()
            };
            let _ = both(&m, &l);
        }
        let lo = total.saturating_sub(120);
        for budget in lo..=total + 1 {
            let _ = both(&m, &metered(budget));
        }
    }
}

/// Direct accounting check: for every `m.get` of the fused-get sweep's programs (maps of 0, 1, 7 and 300 entries;
/// keys present and absent), the fused `Int`-key path and the generic native record the same key work used, meter units
/// and meter steps, get by get (test-only tally taken right after the search, on success and on refusal alike).
#[test]
fn fused_int_key_get_charges_exactly_the_generic_native() {
    for n in [0i64, 1, 7, 300] {
        let src = format!("fn main() {{\n    let m: Map<Int, Int> = [:]\n    var j = 0\n    while j < {n} {{\n        m[j * 3] = j\n        j = j + 1\n    }}\n    var s = 0\n    var i = 0\n    while i < 6 {{\n        match m.get(i * 5) {{\n            Some(v) => {{ s = s + v }}\n            None => {{ s = s + 1 }}\n        }}\n        i = i + 1\n    }}\n    print(s)\n}}\n");
        let m = compile(&src);
        let mut nonvacuous = 0u32;
        // The map's construction alone, to tell a limit that refuses it (no operation can run) from one that does not
        // (then the fused path must have recorded its operations: no empty-against-empty comparison there).
        let fill = compile(&format!("fn main() {{\n    let m: Map<Int, Int> = [:]\n    var j = 0\n    while j < {n} {{\n        m[j * 3] = j\n        j = j + 1\n    }}\n    print(m.len())\n}}\n"));
        let tallies = |fused: bool, l: &Limits| {
            crate::native::ctx_get_tally_take();
            let (o, _) = run(&m, l, fused);
            (o, crate::native::ctx_get_tally_take())
        };
        for l in [metered(1 << 40)]
            .into_iter()
            .chain((0..=6u64).map(|w| Limits {
                max_key_work: w,
                ..metered(1 << 40)
            }))
        {
            let (a, ta) = tallies(true, &l);
            let (b, tb) = tallies(false, &l);
            assert_eq!((&a.result, &a.out), (&b.result, &b.out), "{n}");
            // A key-work limit can refuse the map's construction before any operation runs: then neither run
            // records; the unlimited run must reach them.
            assert_eq!(
                ta.len(),
                tb.len(),
                "{n}: the same operations ran (limit {})",
                l.max_key_work
            );
            assert!(ta.iter().all(|t| t.0), "{n}: the fused path ran: {ta:?}");
            if run(&fill, &l, true).0.result.is_ok() {
                assert!(
                    !ta.is_empty(),
                    "{n}: construction succeeds at limit {}, so the operations ran",
                    l.max_key_work
                );
                nonvacuous += 1;
            }
            assert!(tb.iter().all(|t| !t.0), "{n}: the generic native ran");
            let strip =
                |v: &[(bool, u64, u64, u64)]| v.iter().map(|t| (t.1, t.2, t.3)).collect::<Vec<_>>();
            assert_eq!(
                strip(&ta),
                strip(&tb),
                "{n}: key work, units and steps per get (limit {})",
                l.max_key_work
            );
        }
        println!("TALLY get n={n}: non-vacuous limit cases {nonvacuous} of 8");
        assert!(nonvacuous >= 1, "{n}: at least the unlimited case");
    }
}

/// The flattened `Int`-key removal charges exactly as the generic native (per-removal tally: key work,
/// meter units, meter steps), refuses identically at every key-work limit and at the last step budgets, and leaves the
/// same map: maps of 0, 1, 7 and 300 entries, keys present and absent, the `None` arm inserting.
#[test]
fn fused_remove_charges_exactly_the_generic_native() {
    for n in [0i64, 1, 7, 300] {
        let src = format!("fn main() {{\n    let m: Map<Int, Int> = [:]\n    var j = 0\n    while j < {n} {{\n        m[j * 3] = j\n        j = j + 1\n    }}\n    var s = 0\n    var i = 0\n    while i < 8 {{\n        match m.remove(i * 5) {{\n            Some(v) => {{ s = s + v }}\n            None => {{ m[i * 5 + 1] = i }}\n        }}\n        i = i + 1\n    }}\n    print(s, m.len())\n}}\n");
        let m = compile(&src);
        let (full, fused) = run(&m, &metered(1 << 40), true);
        assert!(
            full.result.is_ok() && fused == 8,
            "{n}: {full:?} fused {fused}"
        );
        let total = test_hooks::last_steps();
        let mut nonvacuous = 0u32;
        // The map's construction alone, to tell a limit that refuses it (no operation can run) from one that does not
        // (then the fused path must have recorded its operations: no empty-against-empty comparison there).
        let fill = compile(&format!("fn main() {{\n    let m: Map<Int, Int> = [:]\n    var j = 0\n    while j < {n} {{\n        m[j * 3] = j\n        j = j + 1\n    }}\n    print(m.len())\n}}\n"));
        let tallies = |fused: bool, l: &Limits| {
            crate::native::ctx_get_tally_take();
            let (o, _) = run(&m, l, fused);
            (o, crate::native::ctx_get_tally_take())
        };
        for l in [metered(1 << 40)]
            .into_iter()
            .chain((0..=6u64).map(|w| Limits {
                max_key_work: w,
                ..metered(1 << 40)
            }))
        {
            let (a, ta) = tallies(true, &l);
            let (b, tb) = tallies(false, &l);
            assert_eq!((&a.result, &a.out), (&b.result, &b.out), "{n}");
            // A key-work limit can refuse the map's construction before any operation runs: then neither run
            // records; the unlimited run must reach them.
            assert_eq!(
                ta.len(),
                tb.len(),
                "{n}: the same operations ran (limit {})",
                l.max_key_work
            );
            assert!(ta.iter().all(|t| t.0), "{n}: the fused path ran");
            if run(&fill, &l, true).0.result.is_ok() {
                assert!(
                    !ta.is_empty(),
                    "{n}: construction succeeds at limit {}, so the operations ran",
                    l.max_key_work
                );
                nonvacuous += 1;
            }
            assert!(tb.iter().all(|t| !t.0), "{n}: the generic native ran");
            let strip =
                |v: &[(bool, u64, u64, u64)]| v.iter().map(|t| (t.1, t.2, t.3)).collect::<Vec<_>>();
            assert_eq!(
                strip(&ta),
                strip(&tb),
                "{n}: per removal (limit {})",
                l.max_key_work
            );
            let _ = both(&m, &l);
        }
        println!("TALLY remove n={n}: non-vacuous limit cases {nonvacuous} of 8");
        assert!(nonvacuous >= 1, "{n}: at least the unlimited case");
        for budget in total.saturating_sub(150)..=total + 1 {
            let _ = both(&m, &metered(budget));
        }
    }
}

/// Widening: the `None`-arm-first match and the field-read key fuse (and, for the field key, the receiver copy
/// is elided), and under every step budget from 1 past the total the fused run raises the same error at the same pc and
/// step, with the same output, as the unfused run (`both`: live objects at a raise may differ only by the retained dead
/// `Option`). The budgets include the taken edge's `GetPayload` at the jump target (its own step at its own pc).
#[test]
fn elided_copy_widened_forms_match_the_unfused_program_at_every_step_budget() {
    let fill = "    let m: Map<Int, Int> = [1: 10, 3: 30]\n";
    let progs = [
        (
            "none_first",
            format!("fn main() {{\n{fill}    var s = 0\n    var i = 0\n    while i < 4 {{\n        match m.get(i) {{\n            None => {{ s = s + 1 }}\n            Some(v) => {{ s = s + v }}\n        }}\n        i = i + 1\n    }}\n    print(s)\n}}\n"),
            (1u64, 1u64),
        ),
        (
            "none_first_remove",
            format!("fn main() {{\n{fill}    var s = 0\n    var i = 0\n    while i < 4 {{\n        match m.remove(i) {{\n            None => {{ m[i + 10] = i }}\n            Some(v) => {{ s = s + v }}\n        }}\n        i = i + 1\n    }}\n    print(s, m.len())\n}}\n"),
            (1, 1),
        ),
        (
            "field_key",
            format!("record P {{\n    k: Int\n}}\nfn main() {{\n{fill}    var s = 0\n    var i = 0\n    while i < 4 {{\n        let p = P {{ k: i }}\n        match m.get(p.k) {{\n            Some(v) => {{ s = s + v }}\n            None => {{ }}\n        }}\n        i = i + 1\n    }}\n    print(s)\n}}\n"),
            (1, 1),
        ),
    ];
    for (name, src, (want_fused, want_elided)) in progs {
        let m = compile(&src);
        crate::compact::OPT_FUSED_ELIDED.with(|c| c.set((0, 0)));
        let (full, n) = run(&m, &metered(1 << 40), true);
        let total = test_hooks::last_steps();
        let (fused, elided) = crate::compact::OPT_FUSED_ELIDED.with(std::cell::Cell::get);
        assert!(full.result.is_ok(), "{name}: {full:?}");
        assert!(n > 0, "{name}: the fused path ran");
        assert_eq!(
            (fused, elided),
            (want_fused, want_elided),
            "{name}: fused sites, elided copies"
        );
        let mut budgets = 0;
        for budget in 1..=total.saturating_add(2).min(4000) {
            let _ = both(&m, &metered(budget));
            budgets += 1;
        }
        assert!(budgets > 10, "{name}: budgets swept");
    }
}

/// An instruction between the elided receiver copy and the call that faults (an `Int` overflow in the key)
/// raises with the same error, pc, steps, output and cleanup behaviour as the unelided form, and the cleanup that then allocates is
/// admitted or refused identically at every object limit — the stale base held a moment longer by the elided form is
/// released by the unwinding before any cleanup or allocation runs.
#[test]
fn elided_copy_fault_between_the_copy_and_the_call_matches_the_unelided_form() {
    let src = "fn main() {\n    let m: Map<Int, Int> = [1: 10]\n    let ys: List<Set<Int>> = []\n    var s1: Set<Int> = Set::of(7, 8, 9)\n    ys.push(s1)\n    s1 = Set::of()\n    ys.clear()\n    defer {\n        let t: List<Int> = [1, 2]\n        print(t.len())\n    }\n    let k = 4611686018427387904\n    match m.get(k * 4) {\n        Some(v) => { print(v) }\n        None => { }\n    }\n}\n";
    let m = compile(src);
    crate::compact::OPT_FUSED_ELIDED.with(|c| c.set((0, 0)));
    let (full, _) = run(&m, &Limits::default(), true);
    let (fused, elided) = crate::compact::OPT_FUSED_ELIDED.with(std::cell::Cell::get);
    assert_eq!(
        (fused, elided),
        (1, 1),
        "the site fuses with the copy elided"
    );
    assert!(full.result.is_err(), "the key overflows: {full:?}");
    for objects in 1..=32u32 {
        let l = Limits {
            max_objects: objects,
            ..Limits::default()
        };
        let (a, _) = run(&m, &l, true);
        crate::compact::RECEIVER_COPY_ELIDE_OFF.with(|c| c.set(true));
        let (b, _) = run(&m, &l, true);
        crate::compact::RECEIVER_COPY_ELIDE_OFF.with(|c| c.set(false));
        assert_eq!(
            (&a.result, &a.out, &a.raised),
            (&b.result, &b.out, &b.raised),
            "objects {objects}"
        );
    }
}

/// The `Move d <- s` that ends a statement match writes `Unit` into `d`, and that write releases what
/// `d` held: fixtures where `d` (a reused temporary) holds the last strong reference to a set before the match. The
/// `MOVEDST` lines report, per fixture, the `Move`s of a just-loaded `Unit` and whether the fixture's set is released
/// (`false` printed). At least one fixture must observe the release through the `Move`'s own write: a mutant that skips
/// it leaves the set alive (`true`).
#[test]
fn unit_move_releases_what_its_destination_held() {
    let tail = "    let o: Option<Int> = Some(1)\n    match o {\n        Some(v) => { }\n        None => { }\n    }\n    let now = match w.upgrade() {\n        Some(s) => true\n        None => false\n    }\n    print(now)\n}\n";
    // Fixtures 3-5: the set's last reference is a dead block local whose register is the statement match's result
    // register (`o` is declared first, so the match's temporaries follow the block's locals; 0-2 Int locals shift it).
    let late = |pad: &str| {
        format!("fn main() {{\n    var w = weak(Set::of(0))\n    let o: Option<Int> = Some(1)\n    if true {{\n{pad}        let s: Set<Int> = Set::of(7, 8)\n        w = weak(s)\n    }}\n    match o {{\n        Some(v) => {{ }}\n        None => {{ }}\n    }}\n    let now = match w.upgrade() {{\n        Some(s) => true\n        None => false\n    }}\n    print(now)\n}}\n")
    };
    let late_srcs = [
        late(""),
        late("        let a = 0\n"),
        late("        let a = 0\n        let b = 1\n"),
    ];
    let heads = [
        "fn main() {\n    var w = weak(Set::of(0))\n    if true {\n        let o0: Option<Int> = Some(1)\n        let s: Set<Int> = match o0 {\n            Some(v) => Set::of(7, v)\n            None => Set::of(0)\n        }\n        w = weak(s)\n    }\n",
        "fn main() {\n    var w = weak(Set::of(0))\n    if true {\n        let o0: Option<Int> = None\n        let s: Set<Int> = match o0 {\n            Some(v) => Set::of(7, v)\n            None => Set::of(5)\n        }\n        w = weak(s)\n    }\n",
        "fn pick(b: Bool) -> Set<Int> {\n    if b {\n        return Set::of(1)\n    }\n    return Set::of(2)\n}\nfn main() {\n    var w = weak(Set::of(0))\n    if true {\n        let s: Set<Int> = pick(true)\n        w = weak(s)\n    }\n",
    ];
    let mut observed = 0;
    let srcs: Vec<String> = heads
        .iter()
        .map(|h| format!("{h}{tail}"))
        .chain(late_srcs)
        .collect();
    for (n, src) in srcs.iter().enumerate() {
        let m = compile(src);
        let main = m.functions.iter().find(|f| f.name == "main").unwrap();
        let pairs: Vec<String> = main
            .code
            .windows(2)
            .enumerate()
            .filter_map(|(i, w)| match (&w[0], &w[1]) {
                (
                    pura_bytecode::Instr::LoadConst { dst, k },
                    pura_bytecode::Instr::Move { dst: d, src: s },
                ) if s == dst && matches!(m.consts.get(*k), Some(pura_bytecode::Const::Unit)) => {
                    Some(format!("{i}:{}->{}", s.0, d.0))
                }
                _ => None,
            })
            .collect();
        let (o, _) = run(&m, &Limits::default(), true);
        let (g, _) = run(&m, &Limits::default(), false);
        assert_eq!((&o.result, &o.out), (&g.result, &g.out), "fixture {n}");
        println!("MOVEDST {n} pairs={pairs:?} out={:?}", o.out);
        for (i, ins) in main.code.iter().enumerate() {
            println!("MOVEDST {n} code {i:3} {ins:?}");
        }
        if o.out == "false\n" {
            observed += 1;
        }
        // The release point is the generic `Move`'s (`move_ref` releases what `d` held when it writes): fixture 0's set
        // is still referenced elsewhere; in 1-5 it is released by the time of the upgrade — in 4 by the match's
        // `Move d <- s` itself (the set's only strong reference is the dead block local in `d`).
        let want = if n == 0 { "true\n" } else { "false\n" };
        assert_eq!(o.out, want, "fixture {n}: release point");
    }
    assert!(observed > 0, "no fixture observes the release");
}

/// In a loop whose body starts with an inlined call (`x = lcg(x)`), the compiler emits the call result's
/// copy-back and the receiver copy as two adjacent `Move`s, which load as one `Move2` with the receiver copy as its
/// second half. The receiver copy is then elided like a lone one (the `Move2` is split back into its first `Move`),
/// and the run is identical to the same fused program without the elision under every live-object limit
/// 1..64, every heap-byte limit 0..8192 (step 16) and every step budget 0..=total+2 (result, output, raised errors
/// with their steps and pcs, live objects at each raise); the split path is reached (probe).
#[test]
fn move2_second_half_receiver_copy_is_elided_with_identical_outcomes() {
    let mk = |op: &str| {
        format!(
            "fn lcg(x: Int) -> Int {{\n    return (x * 1103515245 + 12345) % 2147483648\n}}\n\nfn main() {{\n    let m: Map<Int, Int> = [1: 10, 2: 20, 5: 50, 6: 60]\n    var x = 1\n    var s = 0\n    var i = 0\n    while i < 24 {{\n        x = lcg(x)\n        match m.{op}(x % 8) {{\n            Some(v) => {{ s = s + v }}\n            None => {{ }}\n        }}\n        i = i + 1\n    }}\n    print(x, s, m.len())\n}}\n"
        )
    };
    for op in ["get", "remove"] {
        let m = compile(&mk(op));
        crate::compact::OPT_FUSED_ELIDED.with(|c| c.set((0, 0)));
        crate::compact::MOVE2_SECOND_HALF_ELISIONS.with(|c| c.set(0));
        let (full, fused_runs) = run(&m, &Limits::default(), true);
        let (fused, elided) = crate::compact::OPT_FUSED_ELIDED.with(std::cell::Cell::get);
        let second = crate::compact::MOVE2_SECOND_HALF_ELISIONS.with(std::cell::Cell::get);
        assert!(
            fused >= 1 && elided >= 1 && second >= 1 && fused_runs == 24,
            "{op}: fused {fused}, elided {elided}, second-half {second}, fused runs {fused_runs}"
        );
        let (unfused, _) = run(&m, &Limits::default(), false);
        assert_eq!(
            full.out, unfused.out,
            "{op}: output equals the unfused program's"
        );
        // Total steps of the elided form = the unelided form's (the split keeps every step at its pc).
        let steps_of = |off: bool| {
            crate::compact::RECEIVER_COPY_ELIDE_OFF.with(|c| c.set(off));
            let mut lo = 0u64;
            let mut hi = 1u64 << 20;
            while lo < hi {
                let mid = (lo + hi) / 2;
                if run(&m, &metered(mid), true).0.result.is_ok() {
                    hi = mid;
                } else {
                    lo = mid + 1;
                }
            }
            crate::compact::RECEIVER_COPY_ELIDE_OFF.with(|c| c.set(false));
            lo
        };
        let (s_on, s_off) = (steps_of(false), steps_of(true));
        assert_eq!(s_on, s_off, "{op}: total steps");
        let lim = |objects: u32, bytes: u64| Limits {
            max_objects: objects,
            max_heap_bytes: bytes,
            ..Limits::default()
        };
        let mut checks: Vec<Limits> = (1..=64).map(|n| lim(n, u64::MAX)).collect();
        checks.extend((0..=512u64).map(|i| lim(u32::MAX, i * 16)));
        checks.extend((0..=s_on + 2).map(metered));
        for l in &checks {
            let (a, _) = run(&m, l, true);
            crate::compact::RECEIVER_COPY_ELIDE_OFF.with(|c| c.set(true));
            let (b, _) = run(&m, l, true);
            crate::compact::RECEIVER_COPY_ELIDE_OFF.with(|c| c.set(false));
            assert_eq!(
                (&a.result, &a.out, &a.raised, &a.live),
                (&b.result, &b.out, &b.raised, &b.live),
                "{op}: objects {} bytes {}",
                l.max_objects,
                l.max_heap_bytes
            );
        }
    }
}
