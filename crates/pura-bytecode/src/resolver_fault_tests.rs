//! Deterministic fault injection into the fallible type-resolver construction: every reservation point fails in turn.
use crate::verify::resolver_fault::{fail_at, points};
use crate::verify::{ResolverBuildError, TypeResolver};
use crate::{ClosedArg, ClosedEntry, CollCtor, CollEntry, FuncTypeEntry, InstanceEntry, PrimTy};

fn table() -> Vec<ClosedEntry> {
    vec![
        ClosedEntry::Instance(InstanceEntry {
            base: 0,
            args: vec![ClosedArg::Prim(PrimTy::Int)],
        }),
        ClosedEntry::Coll(CollEntry {
            ctor: CollCtor::List,
            args: vec![ClosedArg::Ref(0)],
        }),
        ClosedEntry::Func(FuncTypeEntry {
            params: vec![ClosedArg::Ref(1), ClosedArg::Prim(PrimTy::Bool)],
            ret: ClosedArg::Ref(0),
        }),
    ]
}

#[test]
fn the_fallible_resolver_equals_the_infallible_one() {
    let t = table();
    fail_at(None);
    let a = TypeResolver::try_from_instances(&t).expect("builds");
    let b = TypeResolver::from_instances(&t);
    for (i, e) in t.iter().enumerate() {
        assert_eq!(a.lookup(e), Some(i as u32));
        assert_eq!(a.lookup(e), b.lookup(e));
    }
    // two table reservations + one argument list per entry
    assert_eq!(
        points(),
        2 + t.len() as u32,
        "every allocation of the construction passes a reservation point"
    );
}

#[test]
fn every_reservation_failure_returns_storage_and_no_resolver() {
    let t = table();
    fail_at(None);
    let _ = TypeResolver::try_from_instances(&t).expect("builds");
    let n = points();
    for k in 1..=n {
        fail_at(Some(k));
        let r = TypeResolver::try_from_instances(&t);
        assert!(
            matches!(r, Err(ResolverBuildError::Storage)),
            "point {k}: {:?}",
            r.as_ref().err()
        );
        assert_eq!(
            points(),
            k,
            "point {k}: construction stops at the failing point"
        );
    }
    fail_at(None);
}

#[test]
fn an_empty_table_builds_with_only_the_two_table_reservations() {
    fail_at(None);
    let r = TypeResolver::try_from_instances(&[]).expect("empty table");
    assert_eq!(points(), 2);
    assert_eq!(r.lookup(&table()[0]), None);
}
