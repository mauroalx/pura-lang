//! Ownership and destruction on the run paths not covered by the preparation tests: a failure inside a loop whose body
//! continues collection operations in the extension stretch, a native's error propagated out of a loop, and a step
//! budget exhausted inside a stretch. Each program runs in five configurations — extension tier with every operation
//! continued in the stretch, extension tier with every operation alone, general tier; ordinary and metered modes — and
//! every configuration must give the same result and output, release every object (live == 0 after teardown) and
//! destroy the heap objects in the SAME ORDER (the cascade log of rheap).

use pura_bytecode::{verify, BytecodeModule, FuncIdx};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::compact::Marking;
use crate::{Limits, NativeHost, StepBudget, StepPolicy};

fn compile(src: &str) -> BytecodeModule {
    let (_, parsed) = parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse");
    let a = analyze(&parsed.program);
    assert!(
        !a.diagnostics.has_errors(),
        "{:?}",
        a.diagnostics.semantic_ids()
    );
    let model = a.model.expect("model");
    let consts = evaluate_consts(&parsed.program, &model);
    lower_module(&parsed.program, &model, &consts, "t.pr").module
}

#[derive(Debug, PartialEq)]
struct Obs {
    result: String,
    output: String,
    live: Option<u32>,
    destroyed: Vec<u32>,
}

fn run(m: &BytecodeModule, general: bool, marking: Marking, metered: Option<u64>) -> Obs {
    struct Restore;
    impl Drop for Restore {
        fn drop(&mut self) {
            crate::ext::GENERAL_ONLY.with(|g| g.set(false));
            crate::compact::MARKING.with(|c| c.set(Marking::Loops));
        }
    }
    let _r = Restore;
    crate::ext::GENERAL_ONLY.with(|g| g.set(general));
    crate::compact::MARKING.with(|c| c.set(marking));
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(m, &reg).expect("verifies");
    let main = m
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main") as u32;
    let limits = match metered {
        Some(n) => Limits {
            steps: StepPolicy::Finite(StepBudget::new(n).expect("budget")),
            ..Limits::default()
        },
        None => Limits::default(),
    };
    let mut out = Vec::new();
    crate::exec::test_hooks::LAST_LIVE.with(|l| l.set(None));
    crate::rheap::DESTROYED.with(|d| d.borrow_mut().clear());
    let r = crate::exec::execute_value(&v, &host, FuncIdx(main), &[], &mut out, &limits);
    Obs {
        result: match r {
            Ok(_) => "ok".into(),
            Err(e) => format!("{e:?}"),
        },
        output: String::from_utf8(out).expect("utf-8"),
        live: crate::exec::test_hooks::LAST_LIVE.with(std::cell::Cell::get),
        destroyed: crate::rheap::DESTROYED.with(|d| d.borrow().clone()),
    }
}

/// All five configurations equal; every object released; returns the common observation.
fn all_equal(src: &str, metered_budget: u64) -> Obs {
    let m = compile(src);
    let cfgs = [
        (false, Marking::Always, None),
        (false, Marking::Never, None),
        (true, Marking::Loops, None),
        (false, Marking::Always, Some(metered_budget)),
        (true, Marking::Loops, Some(metered_budget)),
    ];
    let first = run(&m, cfgs[0].0, cfgs[0].1, cfgs[0].2);
    assert_eq!(
        first.live,
        Some(0),
        "objects left after teardown: {first:?}"
    );
    assert!(
        !first.destroyed.is_empty(),
        "the program allocates heap objects (the order check is not vacuous)"
    );
    for (g, mk, me) in &cfgs[1..] {
        let o = run(&m, *g, *mk, *me);
        assert_eq!(
            o, first,
            "configuration general={g} marking={mk:?} metered={me:?} differs"
        );
    }
    first
}

#[test]
fn a_failure_inside_a_stretch_releases_everything_in_the_same_order_in_every_tier_and_mode() {
    let src = "fn main() {\n    let rows: List<List<Int>> = [[1, 2], [3, 4], [5]]\n    var xs: List<Int> = [1, 2, 3]\n    var s = 0\n    var j = 0\n    while j < 10 {\n        xs[j % 3] = j\n        s = s + xs[1] + rows[j % 3][1]\n        j = j + 1\n    }\n    print(s)\n}\n";
    let o = all_equal(src, 1_000_000);
    assert!(
        o.result.contains("IndexOutOfBounds"),
        "fails at rows[2][1]: {}",
        o.result
    );
}

#[test]
fn a_native_error_propagated_out_of_a_loop_releases_everything_in_the_same_order() {
    let src = "fn main() {\n    var xs: List<Int> = [1, 2, 3, 4]\n    let keep: Map<Int, List<Int>> = [1: [9, 9]]\n    var s = 0\n    var j = 0\n    while j < 10 {\n        s = s + xs.remove(0) + keep.len()\n        j = j + 1\n    }\n    print(s)\n}\n";
    let o = all_equal(src, 1_000_000);
    assert!(
        o.result.contains("IndexOutOfBounds") || o.result.contains("Native"),
        "the fifth remove fails: {}",
        o.result
    );
}

/// Metered only (the budget is the failure): the step budget runs out inside the stretch with live nested collections.
#[test]
fn a_step_budget_exhausted_inside_a_stretch_releases_everything_in_the_same_order() {
    let src = "fn main() {\n    let rows: List<List<Int>> = [[1, 2], [3, 4]]\n    var xs: List<Int> = [1, 2, 3]\n    var s = 0\n    var j = 0\n    while j < 100000 {\n        xs[j % 3] = j\n        s = (s + xs[2] + rows[j % 2][0]) % 1000003\n        j = j + 1\n    }\n    print(s)\n}\n";
    let m = compile(src);
    let a = run(&m, false, Marking::Always, Some(500));
    let b = run(&m, false, Marking::Never, Some(500));
    let c = run(&m, true, Marking::Loops, Some(500));
    assert!(a.result.contains("StepBudget"), "{}", a.result);
    assert_eq!(a.live, Some(0));
    assert!(!a.destroyed.is_empty());
    assert_eq!(a, b, "stretch vs alone");
    assert_eq!(a, c, "extension vs general");
}
