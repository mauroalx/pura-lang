//! The preparation-work budget (`Limits::max_prepare_work`): what is charged, in which order, before which work; the
//! exact boundaries; its independence from the step budget; and that a run builds exactly one type resolver.

use pura_bytecode::{verify, BytecodeModule, FuncIdx};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::exec::test_hooks::take_prepare;
use crate::exec::{PrepareMeter, PreparePhase};
use crate::{Limits, NativeHost, StepBudget, StepPolicy, Value, VmError};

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

/// A program with `sites` member call sites and `types` distinct closed collection types.
fn program(sites: usize, types: usize) -> String {
    let mut s = String::new();
    for k in 0..types {
        s.push_str(&format!("record R{k} {{ a: Int }}\n"));
    }
    s.push_str("fn main() {\n    let xs: List<Int> = []\n    var c = 0\n");
    for k in 0..types {
        s.push_str(&format!(
            "    let l{k}: List<R{k}> = []\n    c = c + l{k}.len()\n"
        ));
    }
    for _ in 0..sites {
        s.push_str("    if xs.is_empty() { c = c + 1 }\n");
    }
    s.push_str("    print(c)\n}\n");
    s
}

struct Run {
    result: Result<Value, VmError>,
    output: String,
    charges: Vec<(PreparePhase, u64, bool)>,
    live: Option<u32>,
}

fn run(m: &BytecodeModule, limits: &Limits) -> Run {
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(m, &reg).expect("verifies");
    let main = m
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main") as u32;
    let mut out: Vec<u8> = Vec::new();
    crate::exec::test_hooks::LAST_LIVE.with(|l| l.set(None));
    let _ = take_prepare();
    let result = crate::exec::execute_value(&v, &host, FuncIdx(main), &[], &mut out, limits);
    Run {
        result,
        output: String::from_utf8(out).expect("utf-8"),
        charges: take_prepare(),
        live: crate::exec::test_hooks::LAST_LIVE.with(std::cell::Cell::get),
    }
}

/// The sizes the charges are defined by, taken from the module, its verification witness and the host — not from the
/// meter.
fn expected(m: &BytecodeModule) -> [(PreparePhase, u64); 6] {
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(m, &reg).expect("verifies");
    let instructions: u64 = m.functions.iter().map(|f| f.code.len() as u64).sum();
    [
        (PreparePhase::Sizing, m.functions.len() as u64),
        (PreparePhase::Resolver, v.frozen_instances().len() as u64),
        (PreparePhase::Catalog, host.len() as u64),
        (PreparePhase::RefSets, instructions),
        (PreparePhase::Lowering, instructions),
        (PreparePhase::Constants, m.consts.entries().len() as u64),
    ]
}

fn with_prepare(max: u64) -> Limits {
    Limits {
        max_prepare_work: max,
        ..Limits::default()
    }
}

/// Every phase is charged once, in order, with exactly its defined size; the total is the sum of five independent
/// sizes (instructions counted twice), for several shapes of program.
#[test]
fn preparation_charges_each_phase_once_with_its_defined_size() {
    for (sites, types) in [(0, 0), (1, 0), (0, 1), (7, 3), (40, 0), (0, 40), (40, 40)] {
        let m = compile(&program(sites, types));
        let want: Vec<(PreparePhase, u64, bool)> =
            expected(&m).iter().map(|(p, n)| (*p, *n, true)).collect();
        let r = run(&m, &Limits::default());
        assert_eq!(r.result, Ok(Value::Unit), "sites {sites} types {types}");
        assert_eq!(r.output, format!("{sites}\n"));
        assert_eq!(r.charges, want, "sites {sites} types {types}");
    }
}

/// The work is linear in each dimension and has no cross term: adding sites changes only the instruction-driven
/// charges, adding types changes the resolver charge (and the instructions and constants of the added declarations),
/// and the total for (sites, types) is the sum of the two separate increments over the base.
#[test]
fn preparation_work_has_no_product_of_sites_and_types() {
    let total = |sites, types| -> u64 {
        expected(&compile(&program(sites, types)))
            .iter()
            .map(|(_, n)| *n)
            .sum()
    };
    let base = total(0, 0);
    for (s, t) in [(10, 10), (50, 20), (200, 100)] {
        assert_eq!(
            total(s, t) - base,
            (total(s, 0) - base) + (total(0, t) - base),
            "sites {s} types {t}"
        );
    }
    // Each dimension grows by a constant amount per equal step (the first site or type may add a one-time constant,
    // such as a constant-pool entry, so equal steps are compared away from zero).
    assert_eq!(total(300, 0) - total(200, 0), total(200, 0) - total(100, 0));
    assert_eq!(total(0, 300) - total(0, 200), total(0, 200) - total(0, 100));
}

/// The exact boundary of the whole budget and of every phase: with the cumulative need of the first `k` phases minus
/// one, phase `k` is refused before it works (it is the last charge recorded, not admitted), nothing executes, and
/// nothing stays allocated; with exactly the total the program runs.
#[test]
fn preparation_is_refused_at_the_exact_boundary_of_every_phase() {
    let m = compile(&program(7, 3));
    let want = expected(&m);
    assert!(
        want.iter().all(|(_, n)| *n > 0),
        "every phase has work: {want:?}"
    );
    let total: u64 = want.iter().map(|(_, n)| *n).sum();
    let ok = run(&m, &with_prepare(total));
    assert_eq!(ok.result, Ok(Value::Unit));
    assert_eq!(ok.output, "7\n");
    assert_eq!(ok.live, Some(0));
    let mut cumulative = 0u64;
    for (k, (phase, units)) in want.iter().enumerate() {
        cumulative += units;
        let max = cumulative - 1;
        let r = run(&m, &with_prepare(max));
        assert_eq!(
            r.result,
            Err(VmError::PrepareWorkExceeded { max }),
            "{phase:?}"
        );
        assert_eq!(r.output, "", "{phase:?}: nothing executed");
        assert_eq!(r.charges.len(), k + 1, "{phase:?}: stopped at this phase");
        assert_eq!(r.charges[k], (*phase, *units, false), "{phase:?}");
        assert!(
            r.charges[..k].iter().all(|c| c.2),
            "{phase:?}: earlier phases admitted"
        );
        // A run refused after its entry frame was admitted is torn down like any other: no live object remains.
        if r.live.is_some() {
            assert_eq!(r.live, Some(0), "{phase:?}");
        }
        // The same budget plus one admits this phase (the next one decides).
        let next = run(&m, &with_prepare(max + 1));
        assert!(next.charges[k].2, "{phase:?}: admitted with one more unit");
    }
    assert_eq!(
        run(&m, &with_prepare(0)).result,
        Err(VmError::PrepareWorkExceeded { max: 0 })
    );
    assert_eq!(
        run(&m, &with_prepare(total - 1)).result,
        Err(VmError::PrepareWorkExceeded { max: total - 1 })
    );
}

/// Preparation and execution are separate budgets: preparation work is not charged as steps (the step boundary of a
/// program is the same whatever the preparation limit), and a preparation refusal precedes any step refusal.
#[test]
fn the_preparation_budget_is_independent_of_the_step_budget() {
    let m = compile(&program(7, 3));
    let total: u64 = expected(&m).iter().map(|(_, n)| *n).sum();
    let steps = |n: u64, prepare: u64| Limits {
        steps: StepPolicy::Finite(StepBudget::new(n).expect("supported budget")),
        max_prepare_work: prepare,
        ..Limits::default()
    };
    let boundary = |prepare: u64| {
        (0..4096u64)
            .find(|n| run(&m, &steps(*n, prepare)).result.is_ok())
            .expect("completes within 4096 steps")
    };
    let b = boundary(u64::MAX);
    assert_eq!(
        boundary(total),
        b,
        "the exact preparation budget changes no step"
    );
    assert_eq!(
        run(&m, &steps(b - 1, total)).result,
        Err(VmError::StepBudgetExceeded { max: b - 1 })
    );
    // Zero steps but enough preparation: the step budget refuses, after the whole preparation was charged.
    let r = run(&m, &steps(0, total));
    assert_eq!(r.result, Err(VmError::StepBudgetExceeded { max: 0 }));
    assert_eq!(r.charges.len(), 6);
    // Both insufficient: preparation is refused first, whatever the step budget.
    for n in [0, b - 1, b] {
        assert_eq!(
            run(&m, &steps(n, total - 1)).result,
            Err(VmError::PrepareWorkExceeded { max: total - 1 }),
            "steps {n}"
        );
    }
}

/// The meter's arithmetic: a charge that reaches the limit exactly is admitted, one more unit is refused and leaves
/// the use unchanged, and a charge that would overflow is refused, never wrapped.
#[test]
fn the_preparation_meter_never_wraps_and_never_records_a_refused_charge() {
    let mut m = PrepareMeter::new(&with_prepare(10));
    assert_eq!(m.charge(PreparePhase::Sizing, 0), Ok(()));
    assert_eq!(m.charge(PreparePhase::Sizing, 10), Ok(()));
    assert_eq!(m.used(), 10);
    assert_eq!(
        m.charge(PreparePhase::Resolver, 1),
        Err(VmError::PrepareWorkExceeded { max: 10 })
    );
    assert_eq!(m.used(), 10, "a refused charge is not recorded");
    let mut m = PrepareMeter::new(&with_prepare(u64::MAX));
    assert_eq!(m.charge(PreparePhase::Sizing, u64::MAX - 1), Ok(()));
    assert_eq!(
        m.charge(PreparePhase::Resolver, 2),
        Err(VmError::PrepareWorkExceeded { max: u64::MAX })
    );
    assert_eq!(m.used(), u64::MAX - 1);
    assert_eq!(m.charge(PreparePhase::Resolver, 1), Ok(()));
    assert_eq!(m.used(), u64::MAX);
    let _ = take_prepare();
}

/// A run builds its type resolver in one place only. Building one costs a pass over the whole verified type universe,
/// so a construction inside a per-instruction or per-site path multiplies two independent sizes. No source file of
/// this crate other than the run's entry builds one, and the entry builds it twice at most (the run's resolver, and
/// the one of the entry-signature error path).
#[test]
fn only_the_run_entry_builds_a_type_resolver() {
    fn visit(dir: &std::path::Path, found: &mut Vec<(String, usize)>) {
        for e in std::fs::read_dir(dir).expect("readable source directory") {
            let p = e.expect("entry").path();
            if p.is_dir() {
                visit(&p, found);
            } else if p.extension().is_some_and(|x| x == "rs") {
                let text = std::fs::read_to_string(&p).expect("readable source file");
                // Assembled so that this test's own text is not a match.
                // Both constructors count: the infallible `type_resolver()` and the fallible `try_type_resolver()`.
                let needle = [".type_", "resolver()"].concat();
                let fallible = [".try_type_", "resolver()"].concat();
                let n = text.matches(&needle).count() + text.matches(&fallible).count();
                if n > 0 {
                    found.push((p.file_name().unwrap().to_string_lossy().into_owned(), n));
                }
            }
        }
    }
    let mut found = Vec::new();
    visit(
        &std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src"),
        &mut found,
    );
    found.sort();
    let production: Vec<_> = found
        .iter()
        .filter(|(f, _)| !f.ends_with("tests.rs"))
        .collect();
    assert_eq!(production, [&("exec.rs".to_string(), 2)], "all: {found:?}");
}
