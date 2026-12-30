//! Call-path changes of the simple loop: the code cache (`CodeCache`) and the load-time evidence mark of indirect
//! calls (`CInstr::CallIndirect::proven`). Each test proves the new path ran (test-only counters) and compares every
//! observable with the reference behavior: result, output, the exact step counter, and the outcome at budgets below the
//! minimal one (in both execution modes).

use pura_bytecode::{verify, BytecodeModule, FuncIdx};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::exec::{CODE_CACHE, INDIRECT_SITES, NO_CODE_CACHE, NO_SHADOW};
use crate::{Limits, NativeHost, StepBudget, StepPolicy};

fn compile(src: &str) -> BytecodeModule {
    let (_, parsed) = parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
    let a = analyze(&parsed.program);
    assert!(!a.diagnostics.has_errors(), "analysis: {src}");
    let model = a.model.expect("valid model");
    let consts = evaluate_consts(&parsed.program, &model);
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    assert!(!r.diagnostics.has_errors(), "lower: {src}");
    r.module
}

#[derive(Debug, PartialEq, Eq)]
struct Obs {
    result: String,
    output: String,
    steps: u64,
    live: u32,
}

#[derive(Clone, Copy)]
struct Seams {
    no_cache: bool,
    no_shadow: bool,
}

fn run(m: &BytecodeModule, limits: &Limits, s: Seams) -> (Obs, (u64, u64), (u64, u64, u64)) {
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(m, &reg).expect("verifies");
    let main = m
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main") as u32;
    let mut out: Vec<u8> = Vec::new();
    NO_CODE_CACHE.with(|c| c.set(s.no_cache));
    NO_SHADOW.with(|c| c.set(s.no_shadow));
    CODE_CACHE.with(|c| c.set((0, 0)));
    INDIRECT_SITES.with(|c| c.set((0, 0, 0)));
    let res = crate::exec::execute(&v, &host, FuncIdx(main), &[], &mut out, limits);
    NO_CODE_CACHE.with(|c| c.set(false));
    NO_SHADOW.with(|c| c.set(false));
    (
        Obs {
            result: format!("{res:?}"),
            output: String::from_utf8(out).expect("utf-8"),
            steps: crate::exec::test_hooks::last_steps(),
            live: crate::exec::test_hooks::last_live(),
        },
        CODE_CACHE.with(std::cell::Cell::get),
        INDIRECT_SITES.with(std::cell::Cell::get),
    )
}

fn finite(n: u64) -> Limits {
    Limits {
        steps: StepPolicy::Finite(StepBudget::new(n).expect("supported budget")),
        ..Limits::default()
    }
}

/// The cache on and off give identical observables in both modes, at the minimal budget and at every budget in the
/// last 300 below it and the first 64. Returns (lookups served by the cache, start-table reads) of the ordinary run.
fn cache_is_invisible(src: &str, no_shadow: bool) -> (u64, u64) {
    let m = compile(src);
    let on = Seams {
        no_cache: false,
        no_shadow,
    };
    let off = Seams {
        no_cache: true,
        no_shadow,
    };
    let (a, counts, _) = run(&m, &Limits::default(), on);
    let (r, ref_counts, _) = run(&m, &Limits::default(), off);
    assert_eq!(a, r, "ordinary run");
    assert_eq!(a.live, 0);
    assert_eq!(
        ref_counts.0, 0,
        "the reference reads the start table every time"
    );
    assert_eq!(
        counts.0 + counts.1,
        ref_counts.1,
        "the same lookups, served differently"
    );
    let mut n = 1u64;
    while run(&m, &finite(n), off).0.result != r.result {
        n *= 2;
    }
    let (mut lo, mut hi) = (n / 2, n);
    while lo + 1 < hi {
        let mid = (lo + hi) / 2;
        if run(&m, &finite(mid), off).0.result == r.result {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    for b in (0..=hi).rev().take(300).chain(0..hi.min(64)) {
        assert_eq!(
            run(&m, &finite(b), on).0,
            run(&m, &finite(b), off).0,
            "budget {b} of {hi}"
        );
    }
    assert_eq!(run(&m, &finite(hi), on).0.steps, hi, "minimal budget");
    counts
}

/// The derived self-call commits of `fib(n)` under the switch window.
///
/// The switch window runs a self call in its loop only when the callee's window already fits the register
/// storage (`HotSwitch::call_eligible`: the window's end is at most the storage length; storage only grows, to the
/// largest window end so far, and is not trimmed by fast returns while it stays below its floor). Every other self call
/// is committed by `self_call_entry`, after the window left at it and the driver re-entered the window (one code-cache
/// lookup). The first self call of the recursion always takes that path (it is met by the ordinary window). Returns to
/// a frame of the same function always switch in the loop (scalar results, no cleanup), and `fib(12)`'s depth (13
/// records with `main`) stays below the record capacity its own descent reserved. So the number of commits by the
/// extension entry is 1 + the number of later self calls whose window end exceeds every end reached before, which this
/// function counts by walking the call tree in evaluation order with the module's own register layout.
fn fib_self_call_entries(m: &BytecodeModule, n: i64) -> u64 {
    let fi = m
        .functions
        .iter()
        .position(|f| f.name == "fib")
        .expect("fib") as u32;
    let mi = m
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main");
    let calls = |code: &[pura_bytecode::Instr]| -> Vec<usize> {
        code.iter()
            .filter_map(|i| match i {
                pura_bytecode::Instr::Call { func, base, .. } if func.0 == fi => {
                    Some(base.0 as usize)
                }
                _ => None,
            })
            .collect()
    };
    let f = &m.functions[fi as usize];
    let size = f.num_registers as usize;
    let sites = calls(&f.code);
    assert_eq!(
        sites.len(),
        2,
        "fib's two self-call sites, left operand first"
    );
    let main_sites = calls(&m.functions[mi].code);
    assert_eq!(main_sites.len(), 1, "main calls fib once");
    let root = main_sites[0];
    let mut hw = (m.functions[mi].num_registers as usize).max(root + size);
    let (mut first, mut entries) = (true, 0u64);
    // Depth-first in evaluation order (the left operand's call first); a call's window end is compared with the storage
    // the calls before it left.
    fn walk(
        k: i64,
        base: usize,
        size: usize,
        sites: &[usize],
        hw: &mut usize,
        first: &mut bool,
        entries: &mut u64,
    ) {
        if k < 2 {
            return;
        }
        for (arg, site) in [(k - 1, sites[0]), (k - 2, sites[1])] {
            let end = base + site + size;
            if *first || end > *hw {
                *entries += 1;
                *first = false;
            }
            *hw = (*hw).max(end);
            walk(arg, base + site, size, sites, hw, first, entries);
        }
    }
    walk(n, root, size, &sites, &mut hw, &mut first, &mut entries);
    entries
}

#[test]
fn the_code_cache_serves_recursion_and_caller_callee_alternation() {
    // The subject is the call protocol of a small leaf callee: lower without the inlining pass (thread-local switch),
    // which would otherwise replace the alternation's calls by the callee's body.
    pura_compile::set_inlining_for_tests(false);
    // fib under the switch window (exact counts, derived before running). Each re-entry of the simple loop's
    // window looks the top frame's code up once. `main`: one entry at the start, one after `fib(12)` returns to it (the
    // return to another function leaves the switch window, the driver re-enters on `fib` (one lookup) and its arm
    // returns), one after `print` (a general-dispatch instruction); its final `Return` (the entry frame) leaves to the
    // general dispatch. `fib`: one entry after `main`'s call, then one re-entry per extension-entry commit after the
    // first (`fib_self_call_entries`). Lookups = E + 4 with E commits; the two misses are the first lookups of `main`
    // and `fib` (two cache entries, no third function), every other lookup is served.
    let fib = "fn fib(n: Int) -> Int { if n < 2 { return n } return fib(n - 1) + fib(n - 2) }\n\
               fn main() { print(fib(12)) }\n";
    let e = fib_self_call_entries(&compile(fib), 12);
    // The derivation on this lowering: the left descent fib(11)..fib(1) (11 commits, each a new storage end) plus the
    // windows the call tree's right operands reach beyond it (465 calls measured, 452 in the loop: 12).
    assert_eq!(e, 12, "derived extension-entry commits of fib(12)");
    let (hit, miss) = cache_is_invisible(fib, true);
    assert_eq!((hit, miss), (e + 2, 2), "fib: {hit} served, {miss} read");
    // The same counts in shadow mode (it switches in the loop too, and re-checks there): the same lookups.
    assert_eq!(
        cache_is_invisible(fib, false),
        (e + 2, 2),
        "fib, shadow mode"
    );
    // The extension-entry commits are the mechanism's own count of the same events.
    crate::exec::SELF_CALL_ENTRIES.with(|c| c.set(0));
    let _ = run(
        &compile(fib),
        &Limits::default(),
        Seams {
            no_cache: false,
            no_shadow: true,
        },
    );
    assert_eq!(
        crate::exec::SELF_CALL_ENTRIES.with(std::cell::Cell::get),
        e,
        "self-call commits by the extension entry"
    );
    // main <-> callee alternation (two functions, the two entries).
    let alt = "fn f(a: Int, b: Int) -> Int { return a * 3 + b }\n\
               fn main() {\n    var i = 0\n    var s = 0\n    while i < 50 { s = s + f(i, 2); i = i + 1 }\n    print(s)\n}\n";
    let (hit, miss) = cache_is_invisible(alt, true);
    assert!(
        hit >= 99 && miss <= 2,
        "alternation: {hit} served, {miss} read"
    );
    pura_compile::set_inlining_for_tests(true);
}

/// Mutual recursion `a -> b -> a` is not a self call, so every call and return re-enters the window and looks the
/// code up: the cache must serve them. Derived before running, for `a(n)`: frames `a(n), b(n - 1), ..., x(0)` (n + 1 of
/// them); one lookup per frame entry (after each call) and one per return (the caller's), plus `main`'s first entry and
/// its entry after `print` (a general-dispatch instruction): 2n + 4 lookups. Misses: `main`, `a`, `b` the first time
/// (three functions, two entries: `b` evicts `main`), and `main` again after `a(n)` returns: 4. Served: 2n.
#[test]
fn the_code_cache_serves_mutual_recursion() {
    pura_compile::set_inlining_for_tests(false);
    let src = "fn a(n: Int) -> Int { if n == 0 { return 0 } return b(n - 1) + 1 }\n\
               fn b(n: Int) -> Int { if n == 0 { return 0 } return a(n - 1) + 2 }\n\
               fn main() { print(a(40)) }\n";
    let n = 40u64;
    for no_shadow in [true, false] {
        let (hit, miss) = cache_is_invisible(src, no_shadow);
        assert_eq!(
            (hit, miss),
            (2 * n, 4),
            "mutual recursion (shadow off: {no_shadow}): {hit} served, {miss} read"
        );
    }
    let out = run(
        &compile(src),
        &Limits::default(),
        Seams {
            no_cache: false,
            no_shadow: true,
        },
    )
    .0
    .output;
    assert_eq!(out.trim(), "60", "a(40): 20 increments of 1 and 20 of 2");
    pura_compile::set_inlining_for_tests(true);
}

#[test]
fn three_functions_in_rotation_take_the_miss_path_with_identical_results() {
    // a -> b -> c -> a ...: three functions in a cycle exceed the two entries, so lookups read the start table.
    let src = "fn a(n: Int) -> Int { if n == 0 { return 0 } return b(n - 1) + 1 }\n\
               fn b(n: Int) -> Int { if n == 0 { return 0 } return c(n - 1) + 2 }\n\
               fn c(n: Int) -> Int { if n == 0 { return 0 } return a(n - 1) + 3 }\n\
               fn main() { print(a(90)) }\n";
    let (hit, miss) = cache_is_invisible(src, true);
    assert!(miss > 90, "rotation: {hit} served, {miss} read");
    assert_eq!(
        run(
            &compile(src),
            &Limits::default(),
            Seams {
                no_cache: false,
                no_shadow: true
            }
        )
        .0
        .output
        .trim(),
        "180"
    );
}

#[test]
fn indirect_call_sites_carry_the_verifier_evidence_mark() {
    // A closure called through a local: its site is proven by verification; the load-time mark must agree with the
    // evidence at every executed site, and the lean borrowed entry must run (shadow mode off).
    let src = "fn main() {\n    var total = 0\n    let bump = fn(x: Int) -> Int { return x + total }\n    var i = 0\n    var s = 0\n    \
               while i < 40 { total = total + 1; s = s + bump(i); i = i + 1 }\n    print(s)\n}\n";
    // The subject is the runtime indirect call path; rule K (which would inline this site) is off.
    pura_compile::set_closure_inlining_for_tests(false);
    let m = compile(src);
    pura_compile::set_closure_inlining_for_tests(true);
    let (lean, _, lean_sites) = run(
        &m,
        &Limits::default(),
        Seams {
            no_cache: false,
            no_shadow: true,
        },
    );
    assert_eq!(
        lean_sites.1, 0,
        "marks that disagree with the evidence: {lean_sites:?}"
    );
    assert!(
        lean_sites.0 >= 40 && lean_sites.2 >= 40,
        "proven sites and lean entries: {lean_sites:?}"
    );
    // Shadow mode re-runs every comparison the evidence omits: the same observables.
    let (full, _, sites) = run(
        &m,
        &Limits::default(),
        Seams {
            no_cache: false,
            no_shadow: false,
        },
    );
    assert_eq!(lean, full);
    // Every executed site is still a proven site, and none disagrees with the evidence, in every build.
    assert_eq!(
        (sites.0, sites.1),
        (lean_sites.0, 0),
        "proven sites with shadow mode requested: {sites:?}"
    );
    if cfg!(any(debug_assertions, feature = "shadow-evidence")) {
        // Shadow mode exists in this build: it takes the fully checked path, never the lean entry.
        assert_eq!(
            sites.2, 0,
            "shadow mode takes the fully checked path: {sites:?}"
        );
    } else {
        // Shadow mode does not exist in this build: requesting it changes nothing, so the lean entries run exactly as
        // in the run with shadow mode off.
        assert_eq!(
            sites, lean_sites,
            "without shadow mode the request is inert: {sites:?}"
        );
    }
    assert_eq!(lean.output.trim(), "1600");
}
