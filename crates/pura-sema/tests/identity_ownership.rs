//! A1-R05 — structural identity-ownership guarantee at the **public** boundary (runtime half).
//!
//! This is an EXTERNAL crate: it can use only `pura-sema`'s public API, which is exactly the
//! "accessible construction path". It proves at runtime that an identifier produced by a *foreign*
//! table — numerically identical to a local one — is rejected at every public constructor, and is
//! neither owned nor resolvable in the other table.
//!
//! The **compile-time** half of the guarantee (external code cannot fabricate, re-brand, or overwrite a
//! scoped identity because the fields are crate-private) is proven by the `compile_fail` doctests on
//! `ScopedNominalId` / `ScopedParamId` / `ScopedInstanceId` in the library source — real negative tests
//! run by `cargo test --doc`, not comments.

use pura_sema::identity::{CapabilitySet, IdentityTable, InternError};
use pura_sema::Ty;

#[test]
fn foreign_nominal_base_is_rejected_at_every_public_constructor() {
    let mut a = IdentityTable::new();
    let mut b = IdentityTable::new();

    let a_base = a.fresh_nominal().unwrap();
    let b_base = b.fresh_nominal().unwrap();

    // Distinct origins even though both tables mint bare id 0 (origin carried from creation).
    assert_ne!(a_base, b_base);
    assert_eq!(b_base.table(), b.id());
    assert_ne!(b_base.table(), a.id());

    assert!(
        matches!(
            a.intern_nominal(b_base),
            Err(InternError::ForeignNominal(_))
        ),
        "intern_nominal rejects a foreign base"
    );
    let a_arg = a.intern_primitive(Ty::Int).unwrap();
    assert!(
        matches!(
            a.intern_instance(b_base, &[a_arg]),
            Err(InternError::ForeignNominal(_))
        ),
        "intern_instance rejects a foreign base"
    );
    // A foreign nominal carries no capability metadata in the other table.
    assert_eq!(
        a.nominal_capabilities(b_base),
        CapabilitySet::EMPTY,
        "a foreign nominal exposes no capabilities here"
    );
}

#[test]
fn foreign_type_parameter_is_rejected() {
    let mut a = IdentityTable::new();
    let mut b = IdentityTable::new();

    let _a_param = a.fresh_type_param(CapabilitySet::EMPTY).unwrap();
    let b_param = b.fresh_type_param(CapabilitySet::EMPTY).unwrap();

    assert!(
        matches!(a.intern_param(b_param), Err(InternError::ForeignParam(_))),
        "intern_param rejects a foreign parameter"
    );
    assert!(!a.owns_param(b_param), "a foreign param is not owned");
    assert_eq!(
        a.param_bounds(b_param),
        None,
        "a foreign param exposes no bounds in the other table"
    );
}

#[test]
fn foreign_instance_argument_is_rejected() {
    let mut a = IdentityTable::new();
    let mut b = IdentityTable::new();

    let a_base = a.fresh_nominal().unwrap();
    let a_int = a.intern_primitive(Ty::Int).unwrap();
    let b_int = b.intern_primitive(Ty::Int).unwrap();

    assert_ne!(
        a_int, b_int,
        "same bare id, different origin => distinct scoped ids"
    );
    assert!(
        matches!(
            a.intern_instance(a_base, &[b_int]),
            Err(InternError::ForeignArg(_))
        ),
        "intern_instance rejects a foreign argument"
    );
    // A foreign scoped instance is neither owned nor resolvable in the other table.
    assert!(!a.owns_scoped(b_int));
    assert!(a.resolve(b_int).is_none());
}

#[test]
fn own_ids_flow_through_the_public_api_end_to_end() {
    // Positive path: ids minted here are origin-carrying and flow through every public constructor
    // without any bare-id step, and equal instantiations dedup to one identity.
    let mut t = IdentityTable::new();
    let pair = t.fresh_nominal().unwrap();
    let int = t.intern_primitive(Ty::Int).unwrap();
    let pair_int_1 = t.intern_instance(pair, &[int]).unwrap();
    let pair_int_2 = t.intern_instance(pair, &[int]).unwrap();
    assert_eq!(pair_int_1, pair_int_2);
    assert_eq!(pair_int_1.table(), t.id());
    assert!(t.owns_scoped(pair_int_1));
    assert!(t.resolve(pair_int_1).is_some());
}
