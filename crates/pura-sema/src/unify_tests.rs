//! Local structural inference: the walk itself (step accounting against its allowance, pre-order binding, conflicts)
//! and the aggregate inference budget charged before it, at the exact boundaries.

use pura_span::Span;

use crate::generics::GenericsLimits;
use crate::unify::InferRoot;
use crate::{analyze_for_test, codes, Analyzer, CollKind, FieldTy, GenericBase, Ty};

fn analyzer() -> Analyzer {
    Analyzer::new(crate::DEFAULT_DIAGNOSTIC_BUDGET, GenericsLimits::DEFAULT)
}

/// `fn(T0, T1) -> T2`: four nodes.
fn open_fn3() -> FieldTy {
    FieldTy::Func(
        vec![FieldTy::Param(0), FieldTy::Param(1)],
        Box::new(FieldTy::Param(2)),
    )
}

#[test]
fn a_walk_within_its_allowance_binds_every_parameter_in_pre_order() {
    let mut a = analyzer();
    let actual = a.intern_func_type(vec![Ty::Int, Ty::Bool], Ty::Str, Span::point(0));
    let declared = open_fn3();
    let roots = [InferRoot {
        declared: &declared,
        actual,
        span: Span::point(0),
    }];
    let mut inferred = vec![None; 3];
    // Exactly the four nodes of the declared type.
    assert!(a.unify_structural(&roots, 0, &mut inferred, "f", 4));
    assert_eq!(inferred, vec![Some(Ty::Int), Some(Ty::Bool), Some(Ty::Str)]);
    assert!(a.diags.items().is_empty(), "{:?}", a.diags.items());
}

#[test]
fn a_walk_that_would_exceed_its_allowance_fails_closed() {
    for allowance in [0, 1, 3] {
        let mut a = analyzer();
        let actual = a.intern_func_type(vec![Ty::Int, Ty::Bool], Ty::Str, Span::point(0));
        let declared = open_fn3();
        let roots = [InferRoot {
            declared: &declared,
            actual,
            span: Span::point(0),
        }];
        let mut inferred = vec![None; 3];
        assert!(
            !a.unify_structural(&roots, 0, &mut inferred, "f", allowance),
            "allowance {allowance} must not be enough for four nodes"
        );
        let items = a.diags.items();
        assert_eq!(items.len(), 1, "{items:?}");
        assert_eq!(items[0].code, codes::GENERICS_SEMA_PENDING);
        assert!(
            items[0].message.contains("exceeded its charged budget"),
            "{items:?}"
        );
        // Exhausted analysis is never a result: the remaining parameter stays unbound.
        assert_eq!(inferred[2], None, "allowance {allowance}");
    }
}

#[test]
fn an_empty_walk_needs_no_allowance() {
    let mut a = analyzer();
    let mut inferred: Vec<Option<Ty>> = Vec::new();
    assert!(a.unify_structural(&[], 0, &mut inferred, "f", 0));
    assert!(a.diags.items().is_empty());
}

#[test]
fn a_single_parameter_position_takes_one_step() {
    let mut a = analyzer();
    let declared = FieldTy::Param(0);
    let roots = [InferRoot {
        declared: &declared,
        actual: Ty::Int,
        span: Span::point(0),
    }];
    let mut inferred = vec![None];
    assert!(!a.unify_structural(&roots, 0, &mut inferred, "f", 0));
    let mut a = analyzer();
    let mut inferred = vec![None];
    assert!(a.unify_structural(&roots, 0, &mut inferred, "f", 1));
    assert_eq!(inferred, vec![Some(Ty::Int)]);
}

#[test]
fn fixed_parameters_are_never_bound_and_shape_mismatches_bind_nothing() {
    let mut a = analyzer();
    let list_int = a.intern_instance(
        GenericBase::Coll(CollKind::List),
        vec![Ty::Int],
        Span::point(0),
    );
    // `List<T0>` against `Int` (constructor mismatch), `T1` fixed, `List<T2>` against `List<Int>`.
    let d0 = FieldTy::App(GenericBase::Coll(CollKind::List), vec![FieldTy::Param(0)]);
    let d1 = FieldTy::Param(1);
    let d2 = FieldTy::App(GenericBase::Coll(CollKind::List), vec![FieldTy::Param(2)]);
    let roots = [
        InferRoot {
            declared: &d0,
            actual: Ty::Int,
            span: Span::point(0),
        },
        InferRoot {
            declared: &d1,
            actual: Ty::Bool,
            span: Span::point(0),
        },
        InferRoot {
            declared: &d2,
            actual: list_int,
            span: Span::point(0),
        },
    ];
    let mut inferred = vec![None, Some(Ty::Str), None];
    assert!(a.unify_structural(&roots, 2, &mut inferred, "f", 16));
    assert_eq!(inferred, vec![None, Some(Ty::Str), Some(Ty::Int)]);
    assert!(a.diags.items().is_empty(), "{:?}", a.diags.items());
}

#[test]
fn the_first_binding_wins_and_a_different_later_one_is_a_conflict() {
    let mut a = analyzer();
    let list_int = a.intern_instance(
        GenericBase::Coll(CollKind::List),
        vec![Ty::Int],
        Span::point(0),
    );
    let list_str = a.intern_instance(
        GenericBase::Coll(CollKind::List),
        vec![Ty::Str],
        Span::point(0),
    );
    let d = FieldTy::App(GenericBase::Coll(CollKind::List), vec![FieldTy::Param(0)]);
    let roots = [
        InferRoot {
            declared: &d,
            actual: list_int,
            span: Span::point(0),
        },
        InferRoot {
            declared: &d,
            actual: list_str,
            span: Span::point(0),
        },
    ];
    let mut inferred = vec![None];
    assert!(a.unify_structural(&roots, 0, &mut inferred, "both", 4));
    assert_eq!(inferred, vec![Some(Ty::Error)]);
    let items = a.diags.items();
    assert_eq!(items.len(), 1, "{items:?}");
    assert!(items[0]
        .message
        .contains("conflicting types for type parameter #1 of `both`"));
}

/// The analysis of `src`, which must parse.
fn run(src: &str, limits: GenericsLimits) -> crate::TestRun {
    let (_, p) = pura_parser::parse_source("t.pr", src);
    assert!(!p.diagnostics.has_errors(), "{:?}", p.diagnostics.items());
    analyze_for_test(&p.program, limits)
}

const LIMIT_MESSAGE: &str = "generic inference work limit exceeded";

#[test]
fn structural_inference_is_charged_before_it_runs_at_the_exact_budget() {
    // One generic call, whose only type parameter appears nested (`List<T>`): it is inferred by the structural walk
    // and by nothing else, and no other inference (generic literal, constructor or call) takes place.
    let src = "fn keep<T>(xs: List<T>) -> List<T> {\n    return xs\n}\n\nfn main() {\n    let xs: List<Int> = [1, 2]\n    let ys = keep(xs)\n    print(ys)\n}\n";
    let ok = run(src, GenericsLimits::DEFAULT);
    assert!(
        ok.diagnostics.items().is_empty(),
        "{:?}",
        ok.diagnostics.items()
    );
    // The whole charge is the call's: the signature cost plus its one argument.
    let cost = ok.generic_func_costs[0] + 1;
    assert!(cost > 1, "{cost}");
    assert_eq!(ok.infer_work, cost);
    // Limit and limit + 1: accepted.
    for limit in [cost, cost + 1] {
        let mut l = GenericsLimits::DEFAULT;
        l.max_inference_work = limit;
        let r = run(src, l);
        assert!(
            r.diagnostics.items().is_empty(),
            "limit {limit}: {:?}",
            r.diagnostics.items()
        );
    }
    // Limit - 1, one and zero: the controlled diagnostic exactly once, before any inference ran (no "cannot infer"
    // and no conflict is reported: the walk never started).
    for limit in [cost - 1, 1, 0] {
        let mut l = GenericsLimits::DEFAULT;
        l.max_inference_work = limit;
        let r = run(src, l);
        let items = r.diagnostics.items();
        let hits = items
            .iter()
            .filter(|d| d.message.contains(LIMIT_MESSAGE))
            .count();
        assert_eq!(hits, 1, "limit {limit}: {items:?}");
        assert!(
            !items
                .iter()
                .any(|d| d.message.contains("cannot infer") || d.message.contains("conflicting")),
            "limit {limit}: {items:?}"
        );
        assert!(
            items.iter().all(|d| d.code == codes::GENERICS_SEMA_PENDING),
            "limit {limit}: {items:?}"
        );
    }
}

#[test]
fn structural_inference_of_literals_and_constructors_is_charged_before_it_runs() {
    // A generic record literal and a generic enum constructor whose parameters appear only nested.
    for (src, what) in [
        (
            "record Bag<T> {\n    items: List<T>,\n}\n\nfn main() {\n    let xs: List<Int> = [1]\n    let b = Bag { items: xs }\n    print(b.items)\n}\n",
            "record literal",
        ),
        (
            "enum Tree<T> {\n    Leaf(T),\n    Many(List<T>),\n}\n\nfn main() {\n    let xs: List<Int> = [1]\n    let t = Tree::Many(xs)\n    print(t)\n}\n",
            "enum constructor",
        ),
    ] {
        let ok = run(src, GenericsLimits::DEFAULT);
        assert!(ok.diagnostics.items().is_empty(), "{what}: {:?}", ok.diagnostics.items());
        let w = ok.infer_work;
        assert!(w > 0, "{what}");
        let mut l = GenericsLimits::DEFAULT;
        l.max_inference_work = w;
        assert!(run(src, l).diagnostics.items().is_empty(), "{what} at its exact budget");
        l.max_inference_work = w - 1;
        let r = run(src, l);
        let items = r.diagnostics.items();
        assert_eq!(
            items.iter().filter(|d| d.message.contains(LIMIT_MESSAGE)).count(),
            1,
            "{what}: {items:?}"
        );
        assert!(!items.iter().any(|d| d.message.contains("cannot infer")), "{what}: {items:?}");
    }
}
