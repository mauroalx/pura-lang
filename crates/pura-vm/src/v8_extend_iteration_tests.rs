//! `CollExtend` during an iteration when no entry adds a key or element: a repeated map key replaces the value in
//! place and a repeated set element changes nothing. Neither advances the structural generation, so the iteration
//! continues (an entry with a new key or element is a structural change:
//! `an_extension_during_an_iteration_is_a_modification`).

use pura_bytecode::{CodeOffset, Const, Instr, IterMode};

use super::{extend, load, main_fn, module, new, print, r, ret, run_both, MAP_INT_STR, SET_INT};

/// A map holding `7: "a"` and `8: "b"` is iterated by entries; after the first entry (`7 a`) one extension with two
/// repeated keys replaces both values (`8: "c"`, `7: "d"`). The next step yields the replaced value of the key not yet
/// visited (`8 c`), the step after it ends the iteration, and the map keeps its two keys in their first positions.
#[test]
fn an_extension_that_only_replaces_map_values_is_not_a_modification() {
    // Constants: 0 Int 7, 1 Int 8, 2 "a", 3 "b", 4 "c", 5 "d".
    let next = |exit: u32| Instr::IterNext {
        state: r(5),
        dst: r(8),
        dst2: Some(r(9)),
        exit: CodeOffset(exit),
    };
    let code = vec![
        new(0, MAP_INT_STR, 2),
        load(1, 0),
        load(2, 2),
        load(3, 1),
        load(4, 3),
        extend(0, 1, 2),
        Instr::IterInit {
            state: r(5),
            coll: r(0),
            mode: IterMode::Entries,
        },
        next(18), // pc 7
        print(8, 2, 12),
        load(1, 1),
        load(2, 4),
        load(3, 0),
        load(4, 5),
        extend(0, 1, 2), // pc 13: both keys present
        next(18),        // pc 14
        print(8, 2, 12),
        next(18),        // pc 16: exhausted
        print(8, 2, 12), // not reached
        print(0, 1, 12), // pc 18
        ret(),
    ];
    let consts = vec![
        Const::Int(7),
        Const::Int(8),
        Const::Str("a".into()),
        Const::Str("b".into()),
        Const::Str("c".into()),
        Const::Str("d".into()),
    ];
    let m = module(vec![main_fn(14, code)], consts);
    let (res, out) = run_both(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "7 a\n8 c\n[7: \"d\", 8: \"c\"]\n");
}

/// A set holding 7 and 8 is iterated; after the first element one extension with both elements again changes nothing.
/// The iteration continues with 8 and then ends; the set is unchanged.
#[test]
fn an_extension_with_only_repeated_set_elements_is_not_a_modification() {
    // Constants: 0 Int 7, 1 Int 8.
    let next = |exit: u32| Instr::IterNext {
        state: r(5),
        dst: r(8),
        dst2: None,
        exit: CodeOffset(exit),
    };
    let code = vec![
        new(0, SET_INT, 2),
        load(1, 0),
        load(2, 1),
        extend(0, 1, 2),
        Instr::IterInit {
            state: r(5),
            coll: r(0),
            mode: IterMode::Elements,
        },
        next(12), // pc 5
        print(8, 1, 12),
        extend(0, 1, 2), // pc 7: both elements present
        next(12),        // pc 8
        print(8, 1, 12),
        next(12),        // pc 10: exhausted
        print(8, 1, 12), // not reached
        print(0, 1, 12), // pc 12
        ret(),
    ];
    let m = module(vec![main_fn(14, code)], vec![Const::Int(7), Const::Int(8)]);
    let (res, out) = run_both(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "7\n8\nSet::of(7, 8)\n");
}
