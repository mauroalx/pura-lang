//! The catalog's own contract: which natives each catalog has and at which index, how names resolve, the handle
//! types, the execution classes. The expected values are written here independently of the table.

use super::*;

/// Every catalog that can be built.
const CATALOGS: [Catalog; 8] = [
    Catalog::EMPTY,
    Catalog::PRINT,
    Catalog::STANDARD,
    Catalog::CONFORMANCE,
    Catalog::EMPTY.with_collections(),
    Catalog::PRINT.with_collections(),
    Catalog::STANDARD.with_collections(),
    Catalog::CONFORMANCE.with_collections(),
];

const LANGUAGE: [&str; 6] = [
    "print",
    "error",
    "error_message",
    "error_secondary_count",
    "error_secondary",
    "error_omitted_count",
];
const RESOURCES: [&str; 9] = [
    "test_open",
    "test_open_opt",
    "test_open_raw",
    "test_write",
    "test_close",
    "test_lock",
    "test_unlock",
    "test_lock_opt",
    "test_touch",
];
const SHAPES: [&str; 3] = ["test_split", "test_lookup", "test_half"];
const COLLECTIONS: [&str; 20] = [
    "List.push",
    "List.remove",
    "List.get",
    "List.is_empty",
    "List.clear",
    "List.clone",
    "Map.get",
    "Map.insert",
    "Map.remove",
    "Map.contains_key",
    "Map.is_empty",
    "Map.clear",
    "Map.clone",
    "Set.insert",
    "Set.remove",
    "Set.contains",
    "Set.from",
    "Set.is_empty",
    "Set.clear",
    "Set.clone",
];

fn names(c: Catalog) -> Vec<&'static str> {
    c.natives().map(Native::name).collect()
}

fn concat(parts: &[&[&'static str]]) -> Vec<&'static str> {
    parts.iter().flat_map(|p| p.iter().copied()).collect()
}

#[test]
fn each_catalog_has_exactly_its_natives_in_index_order() {
    assert_eq!(names(Catalog::EMPTY), Vec::<&str>::new());
    assert_eq!(names(Catalog::PRINT), vec!["print"]);
    assert_eq!(names(Catalog::STANDARD), LANGUAGE.to_vec());
    assert_eq!(
        names(Catalog::CONFORMANCE),
        concat(&[&LANGUAGE, &RESOURCES, &SHAPES])
    );
    assert_eq!(
        names(Catalog::EMPTY.with_collections()),
        COLLECTIONS.to_vec()
    );
    assert_eq!(
        names(Catalog::PRINT.with_collections()),
        concat(&[&["print"], &COLLECTIONS])
    );
    assert_eq!(
        names(Catalog::STANDARD.with_collections()),
        concat(&[&LANGUAGE, &COLLECTIONS])
    );
    assert_eq!(
        names(Catalog::CONFORMANCE.with_collections()),
        concat(&[&LANGUAGE, &RESOURCES, &SHAPES, &COLLECTIONS])
    );
    assert_eq!(Native::COUNT, 38);
    assert_eq!(
        Catalog::language(false),
        Catalog::STANDARD.with_collections()
    );
    assert_eq!(
        Catalog::language(true),
        Catalog::CONFORMANCE.with_collections()
    );
}

/// The lengths: 0, 1, 6, 15 and each plus the 20 collection natives. No two catalogs have the same length, so a
/// registry built from one catalog is never equal to the registry of another.
#[test]
fn the_catalogs_have_distinct_lengths() {
    let lens: Vec<usize> = CATALOGS.iter().map(|c| c.len()).collect();
    assert_eq!(lens, vec![0, 1, 6, 18, 20, 21, 26, 38]);
    for (i, a) in CATALOGS.iter().enumerate() {
        assert_eq!(a.is_empty(), a.natives().next().is_none());
        for b in &CATALOGS[i + 1..] {
            assert_ne!(a, b);
        }
    }
}

#[test]
fn an_index_and_its_native_determine_each_other_in_every_catalog() {
    for c in CATALOGS {
        let listed: Vec<Native> = c.natives().collect();
        assert_eq!(listed.len(), c.len());
        for (i, n) in listed.iter().enumerate() {
            let i = u32::try_from(i).unwrap();
            assert_eq!(c.native_at(i), Some(*n), "{c:?} index {i}");
            assert_eq!(c.index_of(*n), Some(i), "{c:?} {n:?}");
        }
        // The first index beyond the catalog, and the largest index, name nothing.
        let len = u32::try_from(c.len()).unwrap();
        assert_eq!(c.native_at(len), None, "{c:?}");
        assert_eq!(c.native_at(u32::MAX), None, "{c:?}");
        if len > 0 {
            assert!(c.native_at(len - 1).is_some(), "{c:?}");
        }
        // A native outside the catalog has no index in it.
        for n in Native::ALL {
            assert_eq!(c.index_of(n).is_some(), listed.contains(&n), "{c:?} {n:?}");
        }
    }
}

/// The indices call instructions carry: a collection native follows the catalog's other natives.
#[test]
fn the_indices_of_the_language_catalogs_are_the_established_ones() {
    let standard = Catalog::language(false);
    let conformance = Catalog::language(true);
    assert_eq!(standard.index_of(Native::Print), Some(0));
    assert_eq!(standard.index_of(Native::ErrorOmittedCount), Some(5));
    assert_eq!(standard.index_of(Native::TestOpen), None);
    assert_eq!(standard.index_of(Native::ListPush), Some(6));
    assert_eq!(standard.index_of(Native::SetFrom), Some(22));
    assert_eq!(standard.index_of(Native::SetClone), Some(25));
    assert_eq!(conformance.index_of(Native::TestOpen), Some(6));
    assert_eq!(conformance.index_of(Native::TestTouch), Some(14));
    assert_eq!(conformance.index_of(Native::TestSplit), Some(15));
    assert_eq!(conformance.index_of(Native::TestHalf), Some(17));
    assert_eq!(conformance.index_of(Native::ListPush), Some(18));
    assert_eq!(conformance.index_of(Native::SetFrom), Some(34));
    assert_eq!(conformance.index_of(Native::SetClone), Some(37));
    assert_eq!(standard.index_of(Native::TestSplit), None);
    assert_eq!(Catalog::STANDARD.index_of(Native::ListPush), None);
    assert_eq!(
        Catalog::PRINT.with_collections().index_of(Native::ListPush),
        Some(1)
    );
    assert_eq!(
        Catalog::EMPTY.with_collections().index_of(Native::ListPush),
        Some(0)
    );
}

#[test]
fn adding_the_collections_twice_changes_nothing_and_removing_them_restores_the_base() {
    for c in CATALOGS {
        assert_eq!(
            c.with_collections().with_collections(),
            c.with_collections()
        );
        assert!(c.with_collections().has(Group::Collections));
        assert!(!c.without_collections().has(Group::Collections));
        assert_eq!(
            c.with_collections().len(),
            c.without_collections().len() + 20
        );
    }
}

#[test]
fn free_functions_resolve_by_name_only_in_a_catalog_that_has_them() {
    assert_eq!(Catalog::STANDARD.function("print"), Some(Native::Print));
    assert_eq!(
        Catalog::STANDARD.function("error_secondary"),
        Some(Native::ErrorSecondary)
    );
    assert_eq!(Catalog::STANDARD.function("test_open"), None);
    assert_eq!(
        Catalog::CONFORMANCE.function("test_open"),
        Some(Native::TestOpen)
    );
    assert_eq!(Catalog::PRINT.function("error"), None);
    assert_eq!(Catalog::EMPTY.function("print"), None);
    // A member is not a free function, under its catalog name or its member name.
    let all = Catalog::language(true);
    assert_eq!(all.function("List.push"), None);
    assert_eq!(all.function("push"), None);
    assert_eq!(all.function(""), None);
    assert_eq!(all.function("Print"), None);
    let functions: Vec<&str> = all.functions().map(Native::name).collect();
    assert_eq!(functions, concat(&[&LANGUAGE, &RESOURCES, &SHAPES]));
}

#[test]
fn members_resolve_by_collection_and_name() {
    let c = Catalog::language(false);
    assert_eq!(c.method(Coll::List, "push"), Some((Native::ListPush, true)));
    assert_eq!(
        c.method(Coll::Map, "insert"),
        Some((Native::MapInsert, true))
    );
    assert_eq!(
        c.method(Coll::Set, "insert"),
        Some((Native::SetInsert, true))
    );
    assert_eq!(
        c.method(Coll::Set, "remove"),
        Some((Native::SetRemove, false))
    );
    assert_eq!(
        c.method(Coll::Map, "remove"),
        Some((Native::MapRemove, false))
    );
    assert_eq!(
        c.method(Coll::List, "remove"),
        Some((Native::ListRemove, false))
    );
    // The same member name on another collection is another native, or none.
    assert_eq!(c.method(Coll::List, "insert"), None);
    assert_eq!(c.method(Coll::List, "contains"), None);
    assert_eq!(c.method(Coll::Map, "contains"), None);
    assert_eq!(c.method(Coll::Set, "contains_key"), None);
    assert_eq!(c.method(Coll::List, "List.push"), None);
    assert_eq!(c.method(Coll::List, ""), None);
    // An associated function is not a method, and a method is not an associated function.
    assert_eq!(c.method(Coll::Set, "from"), None);
    assert_eq!(c.associated(Coll::Set, "from"), Some(Native::SetFrom));
    assert_eq!(c.associated(Coll::List, "from"), None);
    assert_eq!(c.associated(Coll::Set, "insert"), None);
    // Without the collection natives nothing resolves.
    assert_eq!(Catalog::STANDARD.method(Coll::List, "push"), None);
    assert_eq!(Catalog::STANDARD.associated(Coll::Set, "from"), None);
    // Exactly the three storing members keep their arguments.
    let keeping: Vec<Native> = Native::ALL
        .into_iter()
        .filter(|n| matches!(n.def().surface, Surface::Method { keeps: true, .. }))
        .collect();
    assert_eq!(
        keeping,
        vec![Native::ListPush, Native::MapInsert, Native::SetInsert]
    );
}

#[test]
fn every_member_resolves_to_itself() {
    let c = Catalog::language(true);
    for n in Native::ALL {
        match n.def().surface {
            Surface::Function => assert_eq!(c.function(n.name()), Some(n)),
            Surface::Method {
                coll,
                member,
                keeps,
            } => {
                assert_eq!(c.method(coll, member), Some((n, keeps)));
                assert_eq!(n.name(), format!("{}.{member}", coll.name()));
            }
            Surface::Associated { coll, member } => {
                assert_eq!(c.associated(coll, member), Some(n));
                assert_eq!(n.name(), format!("{}.{member}", coll.name()));
            }
        }
    }
}

#[test]
fn the_handle_types_belong_to_the_conformance_catalogs_only() {
    for c in CATALOGS {
        let expected: Vec<HandleType> = if c.has(Group::TestResources) {
            vec![HandleType::TestFile, HandleType::TestLock]
        } else {
            vec![]
        };
        assert_eq!(c.handle_types().collect::<Vec<_>>(), expected, "{c:?}");
        assert_eq!(c.handle_type_count(), expected.len());
        for (id, h) in expected.iter().enumerate() {
            let id = u16::try_from(id).unwrap();
            assert_eq!(c.handle_id(*h), Some(id));
            assert_eq!(c.handle_type_at(id), Some(*h));
        }
        assert_eq!(
            c.handle_type_at(u16::try_from(expected.len()).unwrap()),
            None
        );
        assert_eq!(c.handle_type_at(u16::MAX), None);
        if expected.is_empty() {
            assert_eq!(c.handle_id(HandleType::TestFile), None);
            assert_eq!(c.handle_type_named("TestFile"), None);
        }
    }
    let c = Catalog::CONFORMANCE;
    assert_eq!(c.handle_type_named("TestFile"), Some(HandleType::TestFile));
    assert_eq!(c.handle_type_named("TestLock"), Some(HandleType::TestLock));
    assert_eq!(c.handle_type_named("testfile"), None);
    let file = HandleType::TestFile.def();
    assert_eq!(
        (file.name, file.disposer, file.fallible),
        ("TestFile", Native::TestClose, true)
    );
    let lock = HandleType::TestLock.def();
    assert_eq!(
        (lock.name, lock.disposer, lock.fallible),
        ("TestLock", Native::TestUnlock, false)
    );
}

/// The leaf class is claimed for exactly the `Error` natives, the collection natives and the test shape natives; `print` and the resource
/// natives call out to the embedder's output sink or to the resource table.
#[test]
fn the_leaf_class_is_claimed_for_exactly_the_error_and_collection_natives() {
    for n in Native::ALL {
        let expected = match n.def().group {
            Group::Errors | Group::Collections | Group::TestShapes => Class::Leaf,
            Group::Output | Group::TestResources => Class::Unclassified,
        };
        assert_eq!(n.class(), expected, "{n:?}");
    }
    assert_eq!(Native::Print.class(), Class::Unclassified);
    assert_eq!(Native::TestClose.class(), Class::Unclassified);
    assert_eq!(Native::ListPush.class(), Class::Leaf);
    assert_eq!(Native::ErrorSecondary.class(), Class::Leaf);
}

#[test]
fn the_arity_follows_from_the_signature() {
    assert_eq!(Native::Print.signature().arity(), Some(Arity::AtLeast(0)));
    assert_eq!(Native::Error.signature().arity(), Some(Arity::Exactly(1)));
    assert_eq!(
        Native::ErrorSecondary.signature().arity(),
        Some(Arity::Exactly(2))
    );
    assert_eq!(
        Native::MapInsert.signature().arity(),
        Some(Arity::Exactly(3))
    );
    assert_eq!(
        Native::ListIsEmpty.signature().arity(),
        Some(Arity::Exactly(1))
    );
    // Only `print` is variadic.
    for n in Native::ALL {
        let variadic = matches!(n.signature().arity(), Some(Arity::AtLeast(_)));
        assert_eq!(variadic, n == Native::Print, "{n:?}");
    }
}

/// The signatures that share one shape are distinct natives with distinct keys and names: nothing but the key tells
/// them apart, which is why every layer selects by key.
#[test]
fn natives_of_one_shape_are_told_apart_by_key_only() {
    let same = |a: Native, b: Native| {
        assert_eq!(a.signature(), b.signature());
        assert_eq!(a.class(), b.class());
        assert_ne!(a, b);
        assert_ne!(a.name(), b.name());
    };
    same(Native::MapGet, Native::MapRemove);
    same(Native::SetInsert, Native::SetRemove);
    same(Native::SetRemove, Native::SetContains);
    same(Native::ErrorSecondaryCount, Native::ErrorOmittedCount);
}

/// The call form follows from the signature alone: plain for leaf parameters and a leaf, `Option<leaf>` or
/// `Result<leaf, Error>` result without type parameters; typed for any composite or generic signature.
#[test]
fn the_call_form_follows_from_the_signature() {
    for n in [
        Native::Print,
        Native::Error,
        Native::ErrorSecondary,
        Native::TestOpen,
        Native::TestOpenOpt,
        Native::TestClose,
        Native::TestHalf,
    ] {
        assert_eq!(n.signature().call_form(), CallForm::Plain, "{n:?}");
    }
    for n in [
        Native::TestSplit,
        Native::TestLookup,
        Native::ListPush,
        Native::MapGet,
        Native::SetFrom,
    ] {
        assert_eq!(n.signature().call_form(), CallForm::Typed, "{n:?}");
    }
    // The composite signatures, spelled out independently of the table.
    const STR: Shape = Shape::Leaf(Leaf::Str);
    const ERROR: Shape = Shape::Leaf(Leaf::Error);
    const OPT: Shape = Shape::Option(&STR);
    assert_eq!(
        *Native::TestSplit.signature(),
        Signature {
            tparams: &[],
            params: &[STR],
            rest: None,
            ret: Shape::Coll(Coll::List, &[STR]),
        }
    );
    assert_eq!(
        *Native::TestLookup.signature(),
        Signature {
            tparams: &[],
            params: &[STR, STR],
            rest: None,
            ret: Shape::Result(&OPT, &ERROR),
        }
    );
    assert_eq!(
        Native::TestHalf.signature().params,
        &[Shape::Leaf(Leaf::Float)]
    );
    // Plain results: a leaf, `Option<leaf>`, `Result<leaf, leaf>`; nothing nested.
    assert!(STR.is_plain_result());
    assert!(OPT.is_plain_result());
    assert!(!Shape::Result(&OPT, &ERROR).is_plain_result());
    assert!(!Shape::Coll(Coll::List, &[STR]).is_plain_result());
    assert!(!Shape::Param(0).is_plain_result());
}

/// The shape rules the build-time assertions apply, on shapes that are not in the table.
#[test]
fn malformed_shapes_are_refused_by_the_table_rules() {
    const STR: Shape = Shape::Leaf(Leaf::Str);
    const INT: Shape = Shape::Leaf(Leaf::Int);
    const ERROR: Shape = Shape::Leaf(Leaf::Error);
    const FILE: Shape = Shape::Leaf(Leaf::Handle(HandleType::TestFile));
    let ok = |s: &Shape, tparams: usize, ret: bool, plain: bool, g: Group| {
        shape_ok(s, tparams, ret, plain, g, 0)
    };
    // `Result` whose error is not the prelude `Error`.
    assert!(!ok(
        &Shape::Result(&STR, &INT),
        0,
        true,
        false,
        Group::TestShapes
    ));
    assert!(ok(
        &Shape::Result(&STR, &ERROR),
        0,
        true,
        false,
        Group::TestShapes
    ));
    // `Option`/`Result` in a parameter.
    assert!(!ok(
        &Shape::Option(&STR),
        0,
        false,
        false,
        Group::TestShapes
    ));
    assert!(!ok(
        &Shape::Result(&STR, &ERROR),
        0,
        false,
        false,
        Group::TestShapes
    ));
    // A type parameter out of range, and in range.
    assert!(!ok(&Shape::Param(1), 1, false, false, Group::Collections));
    assert!(ok(&Shape::Param(0), 1, false, false, Group::Collections));
    // A collection with the wrong number of arguments.
    assert!(!ok(
        &Shape::Coll(Coll::Map, &[STR]),
        0,
        true,
        false,
        Group::TestShapes
    ));
    // A handle in a typed signature, or of another group.
    assert!(!ok(
        &Shape::Coll(Coll::List, &[FILE]),
        0,
        true,
        false,
        Group::TestResources
    ));
    assert!(ok(&FILE, 0, true, true, Group::TestResources));
    assert!(!ok(&FILE, 0, true, true, Group::TestShapes));
    // Nesting: depth 4 accepted, depth 5 refused.
    const L1: Shape = Shape::Coll(Coll::List, &[STR]);
    const L2: Shape = Shape::Coll(Coll::List, &[L1]);
    const L3: Shape = Shape::Coll(Coll::List, &[L2]);
    const L4: Shape = Shape::Coll(Coll::List, &[L3]);
    const L5: Shape = Shape::Coll(Coll::List, &[L4]);
    assert!(ok(&L3, 0, true, false, Group::TestShapes));
    assert!(ok(&Shape::Option(&L3), 0, true, false, Group::TestShapes));
    assert!(!ok(&L5, 0, true, false, Group::TestShapes));
    assert!(!ok(&Shape::Option(&L4), 0, true, false, Group::TestShapes));
}
