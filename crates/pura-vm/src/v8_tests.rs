//! Bytecode v8 (collections and weak references) end to end: decode/encode, verification (positive and negative,
//! each negative failing for its own reason), execution through the general dispatch, controlled runtime errors and
//! exact ownership (no object alive after the run's teardown, on success and on every failure).

use std::io::Write;

use pura_bytecode::{
    verify, BytecodeModule, CapabilityBits, ClosedArg, ClosedEntry, CodeOffset, CollCtor,
    CollEntry, Const, ConstIdx, EnumVariant, FuncIdx, FunctionChunk, InstanceEntry, Instr,
    Intrinsic, IterMode, NativeIdx, PrimTy, Reg, TypeDef, TypeExpr, TypeRef, VerifyError,
};

use crate::error::VmError;
use crate::limits::Limits;
use crate::native::NativeHost;
use crate::value::Value;

const PRINT: u32 = 0;

fn r(i: u32) -> Reg {
    Reg(i)
}

/// Closed table: 0 `Option<Int>`; 1 `List<Int>`; 2 `Map<Int, Str>`; 3 `Set<Int>`; 4 `Weak<List<Int>>`;
/// 5 `Option<List<Int>>`; 6 `List<List<Int>>`; 7 `Map<Str, Int>`; 8 `List<Str>`.
const OPT_INT: u32 = 0;
const LIST_INT: u32 = 1;
const MAP_INT_STR: u32 = 2;
const SET_INT: u32 = 3;
const WEAK_LIST: u32 = 4;
const OPT_LIST: u32 = 5;
const LIST_LIST: u32 = 6;
#[allow(dead_code)]
const MAP_STR_INT: u32 = 7;
#[allow(dead_code)]
const LIST_STR: u32 = 8;
const OPT_STR: u32 = 9;

fn coll(ctor: CollCtor, args: Vec<ClosedArg>) -> ClosedEntry {
    ClosedEntry::Coll(CollEntry { ctor, args })
}

fn module(funcs: Vec<FunctionChunk>, consts: Vec<Const>) -> BytecodeModule {
    let variant = |name: &str, payloads: Vec<TypeExpr>| EnumVariant {
        name: name.into(),
        payloads,
    };
    let mut m = BytecodeModule::new();
    m.type_defs = vec![TypeDef::Enum {
        name: "Option".into(),
        params: vec![CapabilityBits::empty()],
        variants: vec![
            variant("None", vec![]),
            variant("Some", vec![TypeExpr::Param(0)]),
        ],
        intrinsic: Some(Intrinsic::Option),
    }];
    let p = ClosedArg::Prim;
    m.closed = vec![
        ClosedEntry::Instance(InstanceEntry {
            base: 0,
            args: vec![p(PrimTy::Int)],
        }),
        coll(CollCtor::List, vec![p(PrimTy::Int)]),
        coll(CollCtor::Map, vec![p(PrimTy::Int), p(PrimTy::Str)]),
        coll(CollCtor::Set, vec![p(PrimTy::Int)]),
        coll(CollCtor::Weak, vec![ClosedArg::Ref(LIST_INT)]),
        ClosedEntry::Instance(InstanceEntry {
            base: 0,
            args: vec![ClosedArg::Ref(LIST_INT)],
        }),
        coll(CollCtor::List, vec![ClosedArg::Ref(LIST_INT)]),
        coll(CollCtor::Map, vec![p(PrimTy::Str), p(PrimTy::Int)]),
        coll(CollCtor::List, vec![p(PrimTy::Str)]),
        ClosedEntry::Instance(InstanceEntry {
            base: 0,
            args: vec![p(PrimTy::Str)],
        }),
    ];
    m.functions = funcs;
    for c in consts {
        m.consts.intern(c);
    }
    m
}

fn main_fn(regs: u32, code: Vec<Instr>) -> FunctionChunk {
    let mut f = FunctionChunk::new("main", 0);
    f.ret_ty = TypeExpr::Prim(PrimTy::Unit);
    f.num_registers = regs;
    f.code = code;
    // Open-table entries naming the leaf returns of typed native calls: 0 Bool, 1 Unit, 2 Int.
    f.type_exprs = vec![
        TypeExpr::Prim(PrimTy::Bool),
        TypeExpr::Prim(PrimTy::Unit),
        TypeExpr::Prim(PrimTy::Int),
    ];
    f
}

fn load(dst: u32, k: u32) -> Instr {
    Instr::LoadConst {
        dst: r(dst),
        k: ConstIdx(k),
    }
}
fn new(dst: u32, ty: u32, reserve: u32) -> Instr {
    Instr::CollNew {
        dst: r(dst),
        ty: TypeRef::Instance(ty),
        reserve,
    }
}
fn extend(c: u32, base: u32, count: u16) -> Instr {
    Instr::CollExtend {
        coll: r(c),
        base: r(base),
        count,
    }
}
fn print(base: u32, argc: u16, dst: u32) -> Instr {
    Instr::CallNative {
        native: NativeIdx(PRINT),
        base: r(base),
        argc,
        dst: r(dst),
    }
}
fn ret() -> Instr {
    Instr::Return { src: None }
}

/// Verifies, round-trips through the encoding, runs, and checks that no heap object is alive after teardown.
fn run_with(m: &BytecodeModule, limits: &Limits) -> (Result<Value, VmError>, String) {
    let bytes = pura_bytecode::encode(m).expect("encodes");
    let back = pura_bytecode::decode(&bytes).expect("decodes");
    assert_eq!(
        pura_bytecode::encode(&back).expect("re-encodes"),
        bytes,
        "encode(decode(encode(m))) == encode(m)"
    );
    let host = NativeHost::with_print().with_collections();
    let reg = host.registry();
    let v = verify(m, &reg).unwrap_or_else(|e| panic!("the module verifies: {e:?}"));
    let mut out: Vec<u8> = Vec::new();
    crate::exec::test_hooks::LAST_LIVE.with(|l| l.set(None));
    let res = crate::exec::execute_value(&v, &host, FuncIdx(0), &[], &mut out, limits);
    out.flush().ok();
    let live = crate::exec::test_hooks::LAST_LIVE.with(std::cell::Cell::get);
    assert_eq!(live, Some(0), "every object released at teardown ({res:?})");
    (res, String::from_utf8(out).expect("utf-8"))
}

fn run(m: &BytecodeModule) -> (Result<Value, VmError>, String) {
    run_with(m, &Limits::default())
}

fn verify_err(m: &BytecodeModule) -> VerifyError {
    let host = NativeHost::with_print().with_collections();
    verify(m, &host.registry()).expect_err("the module is rejected")
}

/// Prints the elements of a `List<Int>` in register `c` one per line (index reads; uses registers 20..23).
fn print_list(c: u32, n: i64, k_ints: u32) -> Vec<Instr> {
    let _ = k_ints;
    (0..n)
        .flat_map(|i| {
            [
                load(20, i as u32),
                Instr::IndexGet {
                    dst: r(21),
                    coll: r(c),
                    key: r(20),
                },
                print(21, 1, 23),
            ]
        })
        .collect()
}

/// `[1, 2, 3]` built by the construction protocol, indexed, written, measured.
#[test]
fn a_list_literal_is_built_read_written_and_measured() {
    // Constants: Int 0, 1, 2, 3 at indices 0..=3.
    let mut code = vec![
        new(0, LIST_INT, 3),
        load(1, 1),
        load(2, 2),
        load(3, 3),
        extend(0, 1, 3),
    ];
    code.extend(print_list(0, 3, 0));
    code.extend([
        Instr::IndexSet {
            coll: r(0),
            key: r(1), // xs[1] = 3
            src: r(3),
        },
        Instr::Len {
            dst: r(5),
            coll: r(0),
        },
    ]);
    code.extend(print_list(0, 3, 0));
    code.extend([print(5, 1, 23), ret()]);
    let m = module(
        vec![main_fn(24, code)],
        vec![Const::Int(0), Const::Int(1), Const::Int(2), Const::Int(3)],
    );
    let (res, out) = run(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "1\n2\n3\n1\n3\n3\n3\n");
}

/// A map literal with a repeated key keeps the first position and takes the later value; entries iterate in insertion
/// order; index reads find present keys.
#[test]
fn a_map_literal_keeps_first_position_and_later_value_and_iterates_in_order() {
    // Constants: 0 Int 2, 1 Int 1, 2 "b", 3 "a", 4 "c".
    let code = vec![
        new(0, MAP_INT_STR, 3),
        load(1, 0), // 2: "b"
        load(2, 2),
        load(3, 1), // 1: "a"
        load(4, 3),
        load(5, 0), // 2: "c" (repeated key)
        load(6, 4),
        extend(0, 1, 3),
        Instr::Len {
            dst: r(10),
            coll: r(0),
        },
        print(10, 1, 11), // pc 9
        Instr::IterInit {
            state: r(7),
            coll: r(0),
            mode: IterMode::Entries,
        }, // pc 10
        Instr::IterNext {
            state: r(7),
            dst: r(1),
            dst2: Some(r(2)),
            exit: CodeOffset(14),
        }, // pc 11
        print(1, 2, 11),  // pc 12
        Instr::Jump {
            target: CodeOffset(11),
        }, // pc 13
        ret(),            // pc 14: exit
    ];
    let m = module(
        vec![main_fn(12, code)],
        vec![
            Const::Int(2),
            Const::Int(1),
            Const::Str("b".into()),
            Const::Str("a".into()),
            Const::Str("c".into()),
        ],
    );
    let (res, out) = run(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "2\n2 c\n1 a\n");
}

/// A set literal ignores a later duplicate; iteration yields insertion order; `Len` counts distinct elements.
#[test]
fn a_set_literal_deduplicates_and_iterates_in_insertion_order() {
    // Constants: Int 3, 1, 3, 2.
    let code = vec![
        new(0, SET_INT, 4),
        load(1, 0),
        load(2, 1),
        load(3, 0),
        load(4, 2),
        extend(0, 1, 4),
        Instr::Len {
            dst: r(5),
            coll: r(0),
        },
        print(5, 1, 9), // pc 7
        Instr::IterInit {
            state: r(6),
            coll: r(0),
            mode: IterMode::Elements,
        }, // pc 8
        Instr::IterNext {
            state: r(6),
            dst: r(1),
            dst2: None,
            exit: CodeOffset(12),
        }, // pc 9
        print(1, 1, 9), // pc 10
        Instr::Jump {
            target: CodeOffset(9),
        }, // pc 11
        ret(),          // pc 12
    ];
    let m = module(
        vec![main_fn(10, code)],
        vec![Const::Int(3), Const::Int(1), Const::Int(2)],
    );
    let (res, out) = run(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "3\n3\n1\n2\n");
}

/// Nested lists: the inner list is shared by reference; enumerate yields `(index, element)`.
#[test]
fn nested_lists_share_elements_and_enumerate_yields_pairs() {
    // Constants: 0 Int 7, 1 Int 0.
    let code = vec![
        new(0, LIST_INT, 1),
        load(1, 0),
        extend(0, 1, 1),
        new(2, LIST_LIST, 2),
        Instr::Move {
            dst: r(3),
            src: r(0),
        },
        Instr::Move {
            dst: r(4),
            src: r(0),
        },
        extend(2, 3, 2),
        // outer[1][0] = 0 through the shared inner list.
        load(5, 1),
        Instr::IndexGet {
            dst: r(6),
            coll: r(2),
            key: r(5),
        },
        Instr::IndexSet {
            coll: r(6),
            key: r(5),
            src: r(5),
        },
        Instr::IterInit {
            state: r(7),
            coll: r(0),
            mode: IterMode::Enumerate,
        }, // pc 10
        Instr::IterNext {
            state: r(7),
            dst: r(10),
            dst2: Some(r(11)),
            exit: CodeOffset(14),
        }, // pc 11
        print(10, 2, 12), // pc 12
        Instr::Jump {
            target: CodeOffset(11),
        }, // pc 13
        ret(),            // pc 14
    ];
    let m = module(vec![main_fn(13, code)], vec![Const::Int(7), Const::Int(0)]);
    let (res, out) = run(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(
        out, "0 0\n",
        "the write through the outer list reached the shared inner list"
    );
}

/// `MakeWeak` + `Upgrade`: `Some` while a strong reference lives, `None` after the last one is released.
#[test]
fn a_weak_reference_upgrades_while_alive_and_not_after_the_last_release() {
    // Constants: 0 Int 5, 1 Int 0.
    let code = vec![
        new(0, LIST_INT, 1),
        load(1, 0),
        extend(0, 1, 1),
        Instr::MakeWeak {
            dst: r(2),
            src: r(0),
        },
        Instr::Upgrade {
            dst: r(3),
            src: r(2),
            ty: TypeRef::Instance(OPT_LIST),
        },
        Instr::GetTag {
            dst: r(4),
            src: r(3),
        },
        print(4, 1, 9), // 1 = Some
        // Drop both strong references: the list register and the Some value.
        load(0, 1),
        load(3, 1),
        Instr::Upgrade {
            dst: r(5),
            src: r(2),
            ty: TypeRef::Instance(OPT_LIST),
        },
        Instr::GetTag {
            dst: r(4),
            src: r(5),
        },
        print(4, 1, 9), // 0 = None
        ret(),
    ];
    let mut m = module(vec![main_fn(10, code)], vec![Const::Int(5), Const::Int(0)]);
    // Registers 0 and 3 are overwritten with an Int: allowed (an ordinary write ends their old type).
    m.functions[0].num_registers = 10;
    let (res, out) = run(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "1\n0\n");
}

/// A structural change during an iteration is the controlled `CollectionModifiedDuringIteration` at the next step;
/// the run releases everything (the iteration state included).
#[test]
fn a_structural_change_during_iteration_is_controlled_at_the_next_step() {
    // Constants: 0 Int 1, 1 Int 2.
    let code = vec![
        new(0, SET_INT, 2),
        load(1, 0),
        extend(0, 1, 1),
        Instr::IterInit {
            state: r(2),
            coll: r(0),
            mode: IterMode::Elements,
        }, // pc 3
        Instr::IterNext {
            state: r(2),
            dst: r(5),
            dst2: None,
            exit: CodeOffset(7),
        }, // pc 4
        load(6, 1),
        extend(0, 6, 1), // pc 6: adds a new element
        Instr::Jump {
            target: CodeOffset(4),
        }, // pc 7 is the exit
    ];
    let mut code = code;
    // pc 7 must be the exit `ret`: replace the trailing jump's position.
    code.truncate(7);
    code.push(Instr::Jump {
        target: CodeOffset(4),
    }); // pc 7
    code.push(ret()); // pc 8
    if let Instr::IterNext { exit, .. } = &mut code[4] {
        *exit = CodeOffset(8);
    }
    let m = module(vec![main_fn(8, code)], vec![Const::Int(1), Const::Int(2)]);
    let (res, _) = run(&m);
    assert_eq!(
        res.unwrap_err(),
        VmError::CollectionModifiedDuringIteration { func: 0, pc: 4 }
    );
}

/// Runtime refusals are controlled errors with no partial effect, and the run releases everything.
#[test]
fn index_and_key_refusals_are_controlled() {
    // Out of range (and negative) list index; absent map key.
    for (k, want) in [
        (
            Const::Int(1),
            VmError::IndexOutOfBounds {
                func: 0,
                pc: 4,
                index: 1,
                len: 1,
            },
        ),
        (
            Const::Int(-1),
            VmError::IndexOutOfBounds {
                func: 0,
                pc: 4,
                index: -1,
                len: 1,
            },
        ),
    ] {
        let m = module(
            vec![main_fn(
                6,
                vec![
                    new(0, LIST_INT, 1),
                    load(1, 0),
                    extend(0, 1, 1),
                    load(2, 1),
                    Instr::IndexGet {
                        dst: r(3),
                        coll: r(0),
                        key: r(2),
                    },
                    ret(),
                ],
            )],
            vec![Const::Int(7), k],
        );
        assert_eq!(run(&m).0.unwrap_err(), want);
    }
    let m = module(
        vec![main_fn(
            6,
            vec![
                new(0, MAP_INT_STR, 0),
                load(1, 0),
                Instr::IndexGet {
                    dst: r(3),
                    coll: r(0),
                    key: r(1),
                },
                ret(),
            ],
        )],
        vec![Const::Int(3)],
    );
    assert_eq!(
        run(&m).0.unwrap_err(),
        VmError::KeyNotFound { func: 0, pc: 2 }
    );
}

/// Key work is bounded in ordinary execution too: a zero ceiling refuses every keyed operation.
#[test]
fn key_work_is_bounded_in_ordinary_execution() {
    let m = module(
        vec![main_fn(
            6,
            vec![new(0, SET_INT, 1), load(1, 0), extend(0, 1, 1), ret()],
        )],
        vec![Const::Int(3)],
    );
    let limits = Limits {
        max_key_work: 0,
        ..Limits::default()
    };
    assert_eq!(
        run_with(&m, &limits).0.unwrap_err(),
        VmError::KeyWorkLimitExceeded {
            func: 0,
            pc: 2,
            max: 0
        }
    );
}

// ---- verifier negatives: each fails for its own reason ------------------------------------------------------------

fn base_list() -> Vec<Instr> {
    vec![new(0, LIST_INT, 1), load(1, 0)]
}

#[test]
fn the_verifier_rejects_each_collection_misuse_for_its_reason() {
    let consts = || vec![Const::Int(1), Const::Str("s".into())];
    type Case = (&'static str, Vec<Instr>, fn(&VerifyError) -> bool);
    let cases: Vec<Case> = vec![
        (
            "element of the wrong type",
            vec![new(0, LIST_INT, 1), load(1, 1), extend(0, 1, 1), ret()],
            |e| matches!(e, VerifyError::CollectionContract { what, .. } if what.contains("element type")),
        ),
        (
            "construction of a weak type",
            vec![new(0, WEAK_LIST, 0), ret()],
            |e| matches!(e, VerifyError::CompositeContract { what, .. } if what.contains("wrong kind")),
        ),
        (
            "construction naming an instance",
            vec![new(0, OPT_INT, 0), ret()],
            |e| matches!(e, VerifyError::CompositeContract { what, .. } if what.contains("wrong kind")),
        ),
        (
            "index read of a set",
            vec![
                new(0, SET_INT, 0),
                load(1, 0),
                Instr::IndexGet {
                    dst: r(2),
                    coll: r(0),
                    key: r(1),
                },
                ret(),
            ],
            |e| matches!(e, VerifyError::CollectionContract { what, .. } if what.contains("set")),
        ),
        (
            "list index that is not an Int",
            {
                let mut c = base_list();
                c.extend([
                    load(2, 1),
                    Instr::IndexGet {
                        dst: r(3),
                        coll: r(0),
                        key: r(2),
                    },
                    ret(),
                ]);
                c
            },
            |e| matches!(e, VerifyError::CollectionContract { what, .. } if what.contains("Int")),
        ),
        (
            "iteration mode that does not apply",
            {
                let mut c = base_list();
                c.extend([
                    Instr::IterInit {
                        state: r(2),
                        coll: r(0),
                        mode: IterMode::Keys,
                    },
                    ret(),
                ]);
                c
            },
            |e| matches!(e, VerifyError::CollectionContract { what, .. } if what.contains("mode")),
        ),
        (
            "hidden iteration state read by a move",
            {
                let mut c = base_list();
                c.extend([
                    Instr::IterInit {
                        state: r(2),
                        coll: r(0),
                        mode: IterMode::Elements,
                    },
                    Instr::Move {
                        dst: r(6),
                        src: r(2),
                    },
                    ret(),
                ]);
                c
            },
            |e| matches!(e, VerifyError::IterStateMisuse { .. }),
        ),
        (
            "iteration step without a state",
            vec![
                new(0, LIST_INT, 0),
                Instr::IterNext {
                    state: r(2),
                    dst: r(6),
                    dst2: None,
                    exit: CodeOffset(2),
                },
                ret(),
            ],
            |e| {
                matches!(
                    e,
                    VerifyError::IterStateMisuse { .. }
                        | VerifyError::UseOfUninitializedRegister { .. }
                )
            },
        ),
        (
            "destination inside the state window",
            {
                let mut c = base_list();
                c.extend([
                    Instr::IterInit {
                        state: r(2),
                        coll: r(0),
                        mode: IterMode::Elements,
                    },
                    Instr::IterNext {
                        state: r(2),
                        dst: r(3),
                        dst2: None,
                        exit: CodeOffset(4),
                    },
                    ret(),
                ]);
                c
            },
            |e| matches!(e, VerifyError::CollectionContract { what, .. } if what.contains("overlap")),
        ),
        (
            "second destination for a single-value mode",
            {
                let mut c = base_list();
                c.extend([
                    Instr::IterInit {
                        state: r(2),
                        coll: r(0),
                        mode: IterMode::Elements,
                    },
                    Instr::IterNext {
                        state: r(2),
                        dst: r(6),
                        dst2: Some(r(7)),
                        exit: CodeOffset(4),
                    },
                    ret(),
                ]);
                c
            },
            |e| matches!(e, VerifyError::CollectionContract { what, .. } if what.contains("second destination")),
        ),
        (
            "weak reference of a non-collection",
            vec![
                load(1, 0),
                Instr::MakeWeak {
                    dst: r(2),
                    src: r(1),
                },
                ret(),
            ],
            |e| matches!(e, VerifyError::CollectionContract { what, .. } if what.contains("not a collection")),
        ),
        (
            "upgrade declared with the wrong Option",
            {
                let mut c = base_list();
                c.extend([
                    Instr::MakeWeak {
                        dst: r(2),
                        src: r(0),
                    },
                    Instr::Upgrade {
                        dst: r(3),
                        src: r(2),
                        ty: TypeRef::Instance(OPT_INT),
                    },
                    ret(),
                ]);
                c
            },
            |e| matches!(e, VerifyError::CollectionContract { what, .. } if what.contains("Option")),
        ),
        (
            "typed native call (no parametric signature registered)",
            vec![
                load(1, 0),
                Instr::CallNativeT {
                    native: NativeIdx(PRINT),
                    base: r(1),
                    argc: 1,
                    dst: r(2),
                    ret: TypeRef::Instance(OPT_INT),
                },
                ret(),
            ],
            |e| matches!(e, VerifyError::CollectionContract { what, .. } if what.contains("parametric")),
        ),
        (
            "empty extension",
            vec![new(0, LIST_INT, 0), extend(0, 1, 0), ret()],
            |e| matches!(e, VerifyError::CollectionContract { what, .. } if what.contains("at least one")),
        ),
    ];
    for (name, code, ok) in cases {
        let m = module(vec![main_fn(8, code)], consts());
        let e = verify_err(&m);
        assert!(ok(&e), "{name}: rejected for another reason: {e:?}");
    }
}

/// A map key type that is not Hashable is rejected at the closed table, and a weak type naming a
/// non-collection likewise.
#[test]
fn closed_collection_types_check_admissibility() {
    let mut m = module(vec![main_fn(1, vec![ret()])], vec![]);
    m.closed.push(coll(
        CollCtor::Map,
        vec![ClosedArg::Ref(LIST_INT), ClosedArg::Prim(PrimTy::Int)],
    ));
    assert!(
        matches!(verify_err(&m), VerifyError::BoundNotSatisfied { what } if what.contains("Hashable")),
        "List keys are not Hashable"
    );
    let mut m = module(vec![main_fn(1, vec![ret()])], vec![]);
    m.closed
        .push(coll(CollCtor::Weak, vec![ClosedArg::Prim(PrimTy::Int)]));
    assert!(
        matches!(verify_err(&m), VerifyError::BoundNotSatisfied { what } if what.contains("weak"))
    );
}

// ---- printing and equality ------------------------------------------------------------------------------------------

/// Prints `[3, 1]`, `[:]`, `[2: "b", 1: "a"]`, `Set::of(3, 1)`, `Set::of()`, `<weak>` (insertion order).
#[test]
fn collections_print_in_their_formats() {
    // Constants: 0 Int 3, 1 Int 1, 2 Int 2, 3 "b", 4 "a".
    let code = vec![
        new(0, LIST_INT, 2),
        load(1, 0),
        load(2, 1),
        extend(0, 1, 2),
        print(0, 1, 15),
        new(3, MAP_INT_STR, 0),
        print(3, 1, 15),
        new(4, MAP_INT_STR, 2),
        load(5, 2),
        load(6, 3),
        load(7, 1),
        load(8, 4),
        extend(4, 5, 2),
        print(4, 1, 15),
        new(9, SET_INT, 2),
        extend(9, 1, 2),
        print(9, 1, 15),
        new(10, SET_INT, 0),
        print(10, 1, 15),
        Instr::MakeWeak {
            dst: r(11),
            src: r(0),
        },
        print(11, 1, 15),
        ret(),
    ];
    let m = module(
        vec![main_fn(16, code)],
        vec![
            Const::Int(3),
            Const::Int(1),
            Const::Int(2),
            Const::Str("b".into()),
            Const::Str("a".into()),
        ],
    );
    let (res, out) = run(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(
        out,
        "[3, 1]\n[:]\n[2: \"b\", 1: \"a\"]\nSet::of(3, 1)\nSet::of()\n<weak>\n"
    );
}

/// Lists compare element-wise; maps and sets order-independently; distinct objects with equal contents are equal;
/// different contents are not.
#[test]
fn collection_equality_is_structural_and_order_independent_for_maps_and_sets() {
    // Constants: 0 Int 1, 1 Int 2, 2 "x", 3 "y".
    let eq = |dst: u32, a: u32, b: u32| Instr::ValueEq {
        ne: false,
        dst: r(dst),
        a: r(a),
        b: r(b),
    };
    let code = vec![
        // Sets {1, 2} and {2, 1}.
        load(1, 0),
        load(2, 1),
        load(3, 1),
        load(4, 0),
        new(10, SET_INT, 2),
        extend(10, 1, 2),
        new(11, SET_INT, 2),
        extend(11, 3, 2),
        eq(20, 10, 11),
        print(20, 1, 30), // true
        // Lists [1, 2] and [2, 1].
        new(12, LIST_INT, 2),
        extend(12, 1, 2),
        new(13, LIST_INT, 2),
        extend(13, 3, 2),
        eq(20, 12, 13),
        print(20, 1, 30), // false
        // Maps [1: "x", 2: "y"] and [2: "y", 1: "x"], then [1: "y", 2: "x"].
        load(5, 0),
        load(6, 2),
        load(7, 1),
        load(8, 3),
        new(14, MAP_INT_STR, 2),
        extend(14, 5, 2),
        load(5, 1),
        load(6, 3),
        load(7, 0),
        load(8, 2),
        new(15, MAP_INT_STR, 2),
        extend(15, 5, 2),
        eq(20, 14, 15),
        print(20, 1, 30), // true
        load(5, 0),
        load(6, 3),
        load(7, 1),
        load(8, 2),
        new(16, MAP_INT_STR, 2),
        extend(16, 5, 2),
        eq(20, 14, 16),
        print(20, 1, 30), // false
        ret(),
    ];
    let m = module(
        vec![main_fn(31, code)],
        vec![
            Const::Int(1),
            Const::Int(2),
            Const::Str("x".into()),
            Const::Str("y".into()),
        ],
    );
    let (res, out) = run(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "true\nfalse\ntrue\nfalse\n");
}

/// Weak references compare by target identity, also after the target's death.
#[test]
fn weak_equality_is_target_identity_stable_after_death() {
    // Constants: 0 Int 0.
    let code = vec![
        new(0, LIST_INT, 0),
        new(1, LIST_INT, 0),
        Instr::MakeWeak {
            dst: r(2),
            src: r(0),
        },
        Instr::MakeWeak {
            dst: r(3),
            src: r(0),
        },
        Instr::MakeWeak {
            dst: r(4),
            src: r(1),
        },
        load(0, 0), // the first list dies
        Instr::ValueEq {
            ne: false,
            dst: r(5),
            a: r(2),
            b: r(3),
        },
        Instr::ValueEq {
            ne: false,
            dst: r(6),
            a: r(2),
            b: r(4),
        },
        print(5, 2, 7),
        ret(),
    ];
    let m = module(vec![main_fn(8, code)], vec![Const::Int(0)]);
    let (res, out) = run(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "true false\n");
}

// ---- generic collection natives (typed native calls) ---------------------------------------------------------------

/// Native indices of `NativeHost::with_print().with_collections()`.
mod nat {
    pub(super) const LIST_PUSH: u32 = 1;
    pub(super) const LIST_REMOVE: u32 = 2;
    pub(super) const LIST_GET: u32 = 3;
    pub(super) const LIST_IS_EMPTY: u32 = 4;
    pub(super) const LIST_CLEAR: u32 = 5;
    pub(super) const LIST_CLONE: u32 = 6;
    pub(super) const MAP_GET: u32 = 7;
    pub(super) const MAP_INSERT: u32 = 8;
    pub(super) const MAP_REMOVE: u32 = 9;
    pub(super) const MAP_CONTAINS_KEY: u32 = 10;
    pub(super) const SET_INSERT: u32 = 14;
    pub(super) const SET_REMOVE: u32 = 15;
    pub(super) const SET_CONTAINS: u32 = 16;
    pub(super) const SET_FROM: u32 = 17;
}

/// Open-table returns of `main_fn`.
const BOOL_RET: TypeRef = TypeRef::Open(0);
const UNIT_RET: TypeRef = TypeRef::Open(1);
const INT_RET: TypeRef = TypeRef::Open(2);

fn callt(native: u32, base: u32, argc: u16, dst: u32, ret: TypeRef) -> Instr {
    Instr::CallNativeT {
        native: NativeIdx(native),
        base: r(base),
        argc,
        dst: r(dst),
        ret,
    }
}

/// The generic natives of each kind, through typed native calls, against their contract.
#[test]
fn generic_list_natives_follow_their_contract() {
    // Constants: 0 Int 10, 1 Int 20, 2 Int 0, 3 Int 5.
    let code = vec![
        new(0, LIST_INT, 0),
        Instr::Move {
            dst: r(1),
            src: r(0),
        },
        load(2, 0),
        callt(nat::LIST_PUSH, 1, 2, 9, UNIT_RET), // push 10 (grows from capacity 0)
        Instr::Move {
            dst: r(1),
            src: r(0),
        },
        load(2, 1),
        callt(nat::LIST_PUSH, 1, 2, 9, UNIT_RET), // push 20
        Instr::Move {
            dst: r(1),
            src: r(0),
        },
        load(2, 3),
        callt(nat::LIST_GET, 1, 2, 3, TypeRef::Instance(OPT_INT)), // get(5) → None
        Instr::GetTag {
            dst: r(4),
            src: r(3),
        },
        print(4, 1, 9),
        Instr::Move {
            dst: r(1),
            src: r(0),
        },
        load(2, 2),
        callt(nat::LIST_REMOVE, 1, 2, 5, INT_RET), // remove(0) → 10
        print(5, 1, 9),
        Instr::Move {
            dst: r(1),
            src: r(0),
        },
        callt(nat::LIST_CLONE, 1, 1, 6, TypeRef::Instance(LIST_INT)),
        Instr::Move {
            dst: r(1),
            src: r(0),
        },
        callt(nat::LIST_CLEAR, 1, 1, 9, UNIT_RET),
        Instr::Move {
            dst: r(1),
            src: r(0),
        },
        callt(nat::LIST_IS_EMPTY, 1, 1, 7, BOOL_RET),
        Instr::Move {
            dst: r(1),
            src: r(6),
        },
        callt(nat::LIST_IS_EMPTY, 1, 1, 8, BOOL_RET),
        print(7, 2, 9), // the original is empty, its clone is not
        ret(),
    ];
    let m = module(
        vec![main_fn(10, code)],
        vec![Const::Int(10), Const::Int(20), Const::Int(0), Const::Int(5)],
    );
    let (res, out) = run(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "0\n10\ntrue false\n");
}

#[test]
fn generic_map_and_set_natives_follow_their_contract() {
    // Constants: 0 Int 1, 1 "a", 2 "b", 3 Int 2.
    let code = vec![
        new(0, MAP_INT_STR, 0),
        Instr::Move {
            dst: r(1),
            src: r(0),
        },
        load(2, 0),
        load(3, 1),
        callt(nat::MAP_INSERT, 1, 3, 4, TypeRef::Instance(OPT_STR)), // insert(1, "a") → None
        Instr::GetTag {
            dst: r(5),
            src: r(4),
        },
        Instr::Move {
            dst: r(1),
            src: r(0),
        },
        load(3, 2),
        callt(nat::MAP_INSERT, 1, 3, 4, TypeRef::Instance(OPT_STR)), // insert(1, "b") → Some("a")
        Instr::GetTag {
            dst: r(6),
            src: r(4),
        },
        print(5, 2, 15),
        Instr::Move {
            dst: r(1),
            src: r(0),
        },
        callt(nat::MAP_CONTAINS_KEY, 1, 2, 7, BOOL_RET),
        Instr::Move {
            dst: r(1),
            src: r(0),
        },
        callt(nat::MAP_REMOVE, 1, 2, 4, TypeRef::Instance(OPT_STR)), // remove(1) → Some("b")
        Instr::GetTag {
            dst: r(5),
            src: r(4),
        },
        Instr::Move {
            dst: r(1),
            src: r(0),
        },
        callt(nat::MAP_GET, 1, 2, 4, TypeRef::Instance(OPT_STR)), // get(1) → None
        Instr::GetTag {
            dst: r(6),
            src: r(4),
        },
        print(7, 1, 15),
        print(5, 2, 15),
        // Set: from [1, 2, 1] → {1, 2}; insert 2 → false; remove 1 → true; contains 1 → false.
        new(8, LIST_INT, 3),
        load(9, 0),
        load(10, 3),
        load(11, 0),
        extend(8, 9, 3),
        Instr::Move {
            dst: r(1),
            src: r(8),
        },
        callt(nat::SET_FROM, 1, 1, 12, TypeRef::Instance(SET_INT)),
        Instr::Move {
            dst: r(1),
            src: r(12),
        },
        load(2, 3),
        callt(nat::SET_INSERT, 1, 2, 13, BOOL_RET),
        Instr::Move {
            dst: r(1),
            src: r(12),
        },
        load(2, 0),
        callt(nat::SET_REMOVE, 1, 2, 14, BOOL_RET),
        Instr::Move {
            dst: r(1),
            src: r(12),
        },
        callt(nat::SET_CONTAINS, 1, 2, 7, BOOL_RET),
        print(13, 2, 15),
        print(7, 1, 15),
        print(12, 1, 15),
        ret(),
    ];
    let m = module(
        vec![main_fn(16, code)],
        vec![
            Const::Int(1),
            Const::Str("a".into()),
            Const::Str("b".into()),
            Const::Int(2),
        ],
    );
    let (res, out) = run(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "0 1\ntrue\n1 0\nfalse true\nfalse\nSet::of(2)\n");
}

/// `List.remove` out of range is the controlled `IndexOutOfBounds`, with nothing changed and nothing leaked.
#[test]
fn list_remove_out_of_range_is_controlled() {
    let code = vec![
        new(0, LIST_INT, 0),
        Instr::Move {
            dst: r(1),
            src: r(0),
        },
        load(2, 0),
        callt(nat::LIST_REMOVE, 1, 2, 3, INT_RET),
        ret(),
    ];
    let m = module(vec![main_fn(4, code)], vec![Const::Int(0)]);
    assert_eq!(
        run(&m).0.unwrap_err(),
        VmError::IndexOutOfBounds {
            func: 0,
            pc: 3,
            index: 0,
            len: 0
        }
    );
}

/// The `Option` result of `Map.insert` is admitted before the map changes: at a heap limit that leaves room for the
/// new entry but not for the result object, the insertion is refused and the map is unchanged.
#[test]
fn a_map_insertion_is_refused_before_any_change_when_its_result_cannot_be_admitted() {
    let code = |objects| {
        let _ = objects;
        vec![
            new(0, MAP_INT_STR, 1),
            Instr::Move {
                dst: r(1),
                src: r(0),
            },
            load(2, 0),
            load(3, 1),
            callt(nat::MAP_INSERT, 1, 3, 4, TypeRef::Instance(OPT_STR)),
            Instr::Len {
                dst: r(5),
                coll: r(0),
            },
            print(5, 1, 7),
            ret(),
        ]
    };
    let consts = || vec![Const::Int(1), Const::Str("a".into())];
    // Find the object limit at which the run succeeds; one less must refuse at the native call, with the map empty.
    let mut ok_at = None;
    for objects in 1..16u32 {
        let limits = Limits {
            max_objects: objects,
            ..Limits::default()
        };
        let m = module(vec![main_fn(8, code(objects))], consts());
        if run_with(&m, &limits).0.is_ok() {
            ok_at = Some(objects);
            break;
        }
    }
    let ok_at = ok_at.expect("succeeds within 16 objects");
    let limits = Limits {
        max_objects: ok_at - 1,
        ..Limits::default()
    };
    let m = module(vec![main_fn(8, code(ok_at - 1))], consts());
    let (res, out) = run_with(&m, &limits);
    assert!(
        matches!(res, Err(VmError::ObjectLimitExceeded { .. })),
        "{res:?}"
    );
    assert_eq!(
        out, "",
        "refused at the insertion, before the length is printed"
    );
}

#[test]
fn typed_native_calls_are_verified_against_the_parametric_signature() {
    let consts = || vec![Const::Int(1), Const::Str("s".into())];
    type Case = (&'static str, Vec<Instr>, fn(&VerifyError) -> bool);
    let cases: Vec<Case> = vec![
        (
            "declared return differs",
            vec![
                new(0, LIST_INT, 0),
                load(1, 0),
                callt(nat::LIST_GET, 0, 2, 3, TypeRef::Instance(OPT_STR)),
                ret(),
            ],
            |e| matches!(e, VerifyError::NativeSignatureMismatch { what, .. } if what.contains("declared return")),
        ),
        (
            "argument does not match the pattern",
            vec![
                new(0, LIST_INT, 0),
                load(1, 1),
                callt(nat::LIST_PUSH, 0, 2, 3, UNIT_RET),
                ret(),
            ],
            |e| matches!(e, VerifyError::NativeSignatureMismatch { what, .. } if what.contains("pattern")),
        ),
        (
            "collection of another kind",
            vec![
                new(0, SET_INT, 0),
                load(1, 0),
                callt(nat::LIST_PUSH, 0, 2, 3, UNIT_RET),
                ret(),
            ],
            |e| matches!(e, VerifyError::NativeSignatureMismatch { .. }),
        ),
        (
            "ordinary call of a parametric native",
            vec![
                new(0, LIST_INT, 0),
                load(1, 0),
                Instr::CallNative {
                    native: NativeIdx(nat::LIST_PUSH),
                    base: r(0),
                    argc: 2,
                    dst: r(3),
                },
                ret(),
            ],
            |e| matches!(e, VerifyError::CollectionContract { what, .. } if what.contains("typed native call")),
        ),
        (
            "typed call of an ordinary native",
            vec![load(1, 0), callt(PRINT, 1, 1, 3, UNIT_RET), ret()],
            |e| matches!(e, VerifyError::CollectionContract { what, .. } if what.contains("without a parametric")),
        ),
        (
            "argument count",
            vec![
                new(0, LIST_INT, 0),
                callt(nat::LIST_PUSH, 0, 1, 3, UNIT_RET),
                ret(),
            ],
            |e| {
                matches!(
                    e,
                    VerifyError::ArityMismatch { .. } | VerifyError::CollectionContract { .. }
                )
            },
        ),
    ];
    for (name, code, ok) in cases {
        let m = module(vec![main_fn(8, code)], consts());
        let e = verify_err(&m);
        assert!(ok(&e), "{name}: rejected for another reason: {e:?}");
    }
}

/// A collection type nests one level, like an application: exactly at the decoder's depth limit it decodes; one level
/// deeper is rejected before descending (no recursion beyond the limit).
#[test]
fn collection_type_depth_is_checked_at_the_limit_and_one_over() {
    let limits = pura_bytecode::DecodeLimits::default();
    let d = limits.max_instantiation_depth;
    let nested = |levels: u32| {
        let mut t = TypeExpr::Prim(PrimTy::Int);
        for _ in 0..levels {
            t = TypeExpr::Coll {
                ctor: CollCtor::List,
                args: vec![t],
            };
        }
        t
    };
    for (levels, ok) in [(d, true), (d + 1, false)] {
        let mut f = main_fn(1, vec![ret()]);
        f.type_exprs = vec![nested(levels)];
        let m = module(vec![f], vec![]);
        let bytes = pura_bytecode::encode(&m).expect("encodes");
        let r = pura_bytecode::decode_with_limits(&bytes, &limits);
        if ok {
            assert!(r.is_ok(), "{levels} levels: {r:?}");
        } else {
            assert_eq!(
                r.unwrap_err(),
                pura_bytecode::DecodeError::InstantiationTooDeep
            );
        }
    }
}

/// A map index write that replaces a heap value releases the replaced value (no object survives the run), and the
/// map then holds the new value.
#[test]
fn a_map_index_write_releases_the_replaced_heap_value() {
    // Constants: 0 Int 1, 1 "old", 2 "new". The strings are built fresh (`StrConcat`-free: constants are heap strings
    // owned by the constant table; the map holds its own references).
    let code = vec![
        new(0, MAP_INT_STR, 1),
        load(1, 0),
        load(2, 1),
        extend(0, 1, 1),
        load(3, 2),
        Instr::IndexSet {
            coll: r(0),
            key: r(1),
            src: r(3),
        },
        Instr::IndexGet {
            dst: r(4),
            coll: r(0),
            key: r(1),
        },
        print(4, 1, 7),
        ret(),
    ];
    let m = module(
        vec![main_fn(8, code)],
        vec![
            Const::Int(1),
            Const::Str("old".into()),
            Const::Str("new".into()),
        ],
    );
    let (res, out) = run(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "new\n");
}

/// A list changed structurally during an iteration over it (a push through an alias) is the controlled
/// `CollectionModifiedDuringIteration` at the next step; a value replacement is not structural and the iteration
/// continues.
#[test]
fn a_list_changed_during_iteration_is_controlled_but_a_replacement_is_not() {
    // Constants: 0 Int 1, 1 Int 2, 2 Int 0.
    let iterate = |structural: bool| {
        let change = if structural {
            vec![
                Instr::Move {
                    dst: r(8),
                    src: r(0),
                },
                load(9, 1),
                callt(nat::LIST_PUSH, 8, 2, 10, UNIT_RET),
            ]
        } else {
            vec![
                load(9, 2),
                Instr::IndexSet {
                    coll: r(0),
                    key: r(9),
                    src: r(9),
                },
                load(10, 2),
            ]
        };
        let mut code = vec![
            new(0, LIST_INT, 2),
            load(1, 0),
            load(2, 1),
            extend(0, 1, 2),
            Instr::IterInit {
                state: r(3),
                coll: r(0),
                mode: IterMode::Elements,
            }, // pc 4
            Instr::IterNext {
                state: r(3),
                dst: r(6),
                dst2: None,
                exit: CodeOffset(0), // patched below
            }, // pc 5
        ];
        code.extend(change); // pc 6..=8
        code.push(Instr::Jump {
            target: CodeOffset(5),
        }); // pc 9
        code.push(ret()); // pc 10
        if let Instr::IterNext { exit, .. } = &mut code[5] {
            *exit = CodeOffset(10);
        }
        module(
            vec![main_fn(11, code)],
            vec![Const::Int(1), Const::Int(2), Const::Int(0)],
        )
    };
    // A finite step budget bounds the run if the invalidation were missing (no unbounded growth).
    let bounded = Limits {
        steps: crate::limits::StepPolicy::finite(10_000).unwrap(),
        ..Limits::default()
    };
    assert_eq!(
        run_with(&iterate(true), &bounded).0.unwrap_err(),
        VmError::CollectionModifiedDuringIteration { func: 0, pc: 5 }
    );
    assert!(
        run(&iterate(false)).0.is_ok(),
        "a replacement does not invalidate"
    );
}

/// The iteration state's reference is released when the iteration ends (at exhaustion): once the last other
/// reference is dropped, the collection is destroyed and a weak reference to it no longer upgrades.
#[test]
fn an_exhausted_iteration_releases_its_collection_reference() {
    // Constants: 0 Int 1, 1 Int 0.
    let code = vec![
        new(0, LIST_INT, 1),
        load(1, 0),
        extend(0, 1, 1),
        Instr::MakeWeak {
            dst: r(2),
            src: r(0),
        },
        Instr::IterInit {
            state: r(3),
            coll: r(0),
            mode: IterMode::Elements,
        }, // pc 4
        Instr::IterNext {
            state: r(3),
            dst: r(6),
            dst2: None,
            exit: CodeOffset(7),
        }, // pc 5
        Instr::Jump {
            target: CodeOffset(5),
        }, // pc 6
        load(0, 1), // pc 7: the last other reference dropped
        Instr::Upgrade {
            dst: r(7),
            src: r(2),
            ty: TypeRef::Instance(OPT_LIST),
        },
        Instr::GetTag {
            dst: r(8),
            src: r(7),
        },
        print(8, 1, 9), // 0 = None: nothing else held it
        ret(),
    ];
    let m = module(vec![main_fn(10, code)], vec![Const::Int(1), Const::Int(0)]);
    let (res, out) = run(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "0\n");
}

/// The `Some(previous)` result of `Map.insert` on a present key is admitted (its bytes too) before the value is
/// replaced: one byte below the limit that succeeds, the insertion is refused with nothing printed (no value replaced,
/// nothing leaked).
#[test]
fn a_map_insertion_is_refused_before_any_change_when_its_result_bytes_cannot_be_admitted() {
    let code = vec![
        new(0, MAP_INT_STR, 1),
        load(2, 0),
        load(3, 1),
        extend(0, 2, 1), // [1: "a"]
        Instr::Move {
            dst: r(1),
            src: r(0),
        },
        callt(nat::MAP_INSERT, 1, 3, 4, TypeRef::Instance(OPT_STR)), // insert(1, "a") → Some("a")
        Instr::Len {
            dst: r(5),
            coll: r(0),
        },
        print(5, 1, 7),
        ret(),
    ];
    let m = module(
        vec![main_fn(8, code)],
        vec![Const::Int(1), Const::Str("a".into())],
    );
    let at = |bytes| Limits {
        max_heap_bytes: bytes,
        ..Limits::default()
    };
    let ok_at = (1..4096u64)
        .find(|&b| run_with(&m, &at(b)).0.is_ok())
        .expect("succeeds within 4 KiB");
    let (res, out) = run_with(&m, &at(ok_at - 1));
    assert!(
        matches!(res, Err(VmError::HeapBytesExceeded { .. })),
        "{res:?}"
    );
    assert_eq!(
        out, "",
        "refused at the insertion, before the length is printed"
    );
}

/// The result of `Map.insert` on a new key is `None` and is admitted exactly (an object, no bytes): the byte limit at
/// which inserting a new key through the native succeeds equals the one of the same insertion by an index write,
/// which has no result.
#[test]
fn a_new_key_insertion_admits_exactly_its_none_result() {
    let program = |native: bool| {
        let insert = if native {
            callt(nat::MAP_INSERT, 1, 3, 4, TypeRef::Instance(OPT_STR))
        } else {
            Instr::IndexSet {
                coll: r(1),
                key: r(2),
                src: r(3),
            }
        };
        module(
            vec![main_fn(
                8,
                vec![
                    new(0, MAP_INT_STR, 0),
                    Instr::Move {
                        dst: r(1),
                        src: r(0),
                    },
                    load(2, 0),
                    load(3, 1),
                    insert,
                    ret(),
                ],
            )],
            vec![Const::Int(1), Const::Str("a".into())],
        )
    };
    let threshold = |m: &BytecodeModule| {
        (1..4096u64)
            .find(|&b| {
                let l = Limits {
                    max_heap_bytes: b,
                    ..Limits::default()
                };
                run_with(m, &l).0.is_ok()
            })
            .expect("succeeds within 4 KiB")
    };
    assert_eq!(threshold(&program(true)), threshold(&program(false)));
}

// ---- CollExtend read set and IterNext edge writes (exact windows; confinement preserved) --------------------------

fn verifies(m: &BytecodeModule) -> Result<(), VerifyError> {
    let host = NativeHost::with_print().with_collections();
    verify(m, &host.registry()).map(|_| ())
}

fn callee_unit() -> FunctionChunk {
    let mut f = FunctionChunk::new("g", 0);
    f.ret_ty = TypeExpr::Prim(PrimTy::Unit);
    f.num_registers = 1;
    f.code = vec![ret()];
    f
}

fn call_at(base: u32, dst: u32) -> Instr {
    Instr::Call {
        func: FuncIdx(1),
        base: r(base),
        argc: 0,
        dst: r(dst),
        targs: vec![],
    }
}

/// A list or set extension reads exactly `count` registers: valid next to a live iteration state, next to a cell,
/// after a call window that invalidated the register above it, and at the very top of the frame.
#[test]
fn a_list_or_set_extension_reads_exactly_its_entries() {
    let cases: Vec<(&str, Vec<Instr>, u32, bool)> = vec![
        (
            "iteration state above the window",
            vec![
                new(0, LIST_INT, 1),
                new(5, LIST_INT, 0),
                Instr::IterInit {
                    state: r(2),
                    coll: r(5),
                    mode: IterMode::Elements,
                },
                load(1, 0),
                extend(0, 1, 1),
                ret(),
            ],
            6,
            false,
        ),
        (
            "cell above the window",
            vec![
                new(0, LIST_INT, 1),
                load(1, 0),
                Instr::CellNew {
                    dst: r(2),
                    src: r(1),
                    ty: TypeRef::Open(2),
                },
                extend(0, 1, 1),
                ret(),
            ],
            3,
            false,
        ),
        (
            "register above the window invalidated by a call",
            vec![
                new(0, LIST_INT, 1),
                load(1, 0),
                call_at(2, 5),
                extend(0, 1, 1),
                ret(),
            ],
            6,
            true,
        ),
        (
            "window ending at the frame top",
            vec![new(0, SET_INT, 1), load(1, 0), extend(0, 1, 1), ret()],
            2,
            false,
        ),
    ];
    for (name, code, regs, with_callee) in cases {
        let mut funcs = vec![main_fn(regs, code)];
        if with_callee {
            funcs.push(callee_unit());
        }
        let m = module(funcs, vec![Const::Int(1)]);
        assert_eq!(verifies(&m), Ok(()), "{name}");
    }
}

/// The same in a generic body (`List<T>` window next to a live iteration state).
#[test]
fn a_generic_list_extension_reads_exactly_its_entries() {
    let lt = TypeExpr::Coll {
        ctor: CollCtor::List,
        args: vec![TypeExpr::Param(0)],
    };
    let mut g = FunctionChunk::new("g", 3);
    g.generic_params = vec![CapabilityBits::empty()];
    g.params_ty = vec![lt.clone(), lt.clone(), TypeExpr::Param(0)];
    g.ret_ty = TypeExpr::Prim(PrimTy::Unit);
    g.num_registers = 6;
    g.type_exprs = vec![lt];
    g.code = vec![
        Instr::IterInit {
            state: r(3),
            coll: r(1),
            mode: IterMode::Elements,
        },
        extend(0, 2, 1),
        ret(),
    ];
    let m = module(vec![main_fn(1, vec![ret()]), g], vec![]);
    assert_eq!(verifies(&m), Ok(()));
}

/// Confinement is unchanged where the window really reads: a map's second half (its values), a list window that
/// covers hidden state or a cell, register-count boundaries.
#[test]
fn extension_windows_still_enforce_confinement_and_bounds() {
    type Case = (
        &'static str,
        Vec<Instr>,
        u32,
        bool,
        fn(&VerifyError) -> bool,
    );
    let cases: Vec<Case> = vec![
        (
            "map value (second half) is a cell",
            vec![
                new(0, MAP_INT_STR, 1),
                load(1, 0),
                load(3, 0), // an Int: the cell's declared type (`Open(2)` is `Int`)
                Instr::CellNew {
                    dst: r(2),
                    src: r(3),
                    ty: TypeRef::Open(2),
                },
                extend(0, 1, 1),
                ret(),
            ],
            4,
            false,
            |e| matches!(e, VerifyError::CellMisuse { .. }),
        ),
        (
            "map value (second half) invalidated by a call",
            vec![
                new(0, MAP_INT_STR, 1),
                load(1, 0),
                load(2, 1),
                call_at(2, 5),
                extend(0, 1, 1),
                ret(),
            ],
            6,
            true,
            |e| matches!(e, VerifyError::ReadAfterCallWindow { reg: 2, .. }),
        ),
        (
            "list window covering hidden iteration state",
            vec![
                new(0, LIST_INT, 2),
                new(5, LIST_INT, 0),
                load(1, 0),
                Instr::IterInit {
                    state: r(2),
                    coll: r(5),
                    mode: IterMode::Elements,
                },
                extend(0, 1, 2),
                ret(),
            ],
            6,
            false,
            |e| matches!(e, VerifyError::IterStateMisuse { .. }),
        ),
        (
            "list window one past the frame",
            vec![new(0, LIST_INT, 1), load(1, 0), extend(0, 1, 2), ret()],
            2,
            false,
            |e| matches!(e, VerifyError::ArgRangeOutOfFrame { .. }),
        ),
        (
            "map window (2 per entry) one past the frame",
            vec![new(0, MAP_INT_STR, 1), load(1, 0), extend(0, 1, 1), ret()],
            2,
            false,
            |e| matches!(e, VerifyError::ArgRangeOutOfFrame { .. }),
        ),
    ];
    for (name, code, regs, with_callee, ok) in cases {
        let mut funcs = vec![main_fn(regs, code)];
        if with_callee {
            funcs.push(callee_unit());
        }
        let m = module(funcs, vec![Const::Int(1), Const::Str("v".into())]);
        let e = verifies(&m).expect_err(name);
        assert!(ok(&e), "{name}: rejected for another reason: {e:?}");
    }
}

/// An iteration step defines its destinations on its fall-through edge only and its state on its exit edge only,
/// also after a call window: a destination read on the loop body after the step is valid; the same register read on
/// the exit path, or after both edges join (coinciding successors), is rejected.
#[test]
fn iteration_step_writes_are_edge_sensitive_for_call_windows() {
    let prelude = || {
        vec![
            new(0, LIST_INT, 1),
            load(1, 0),
            extend(0, 1, 1),
            load(7, 0),    // r7 initialized (an Int) before the call…
            call_at(6, 5), // …and invalidated by it (base 6)
            Instr::IterInit {
                state: r(2),
                coll: r(0),
                mode: IterMode::Elements,
            }, // pc 5
        ]
    };
    // Body read: valid.
    let mut ok = prelude();
    ok.extend([
        Instr::IterNext {
            state: r(2),
            dst: r(7),
            dst2: None,
            exit: CodeOffset(9),
        }, // pc 6
        print(7, 1, 1),
        Instr::Jump {
            target: CodeOffset(6),
        },
        ret(), // pc 9
    ]);
    let m = module(vec![main_fn(8, ok), callee_unit()], vec![Const::Int(1)]);
    assert_eq!(
        verifies(&m),
        Ok(()),
        "destination read on the fall-through edge"
    );
    // Exit read: rejected.
    let mut exit = prelude();
    exit.extend([
        Instr::IterNext {
            state: r(2),
            dst: r(7),
            dst2: None,
            exit: CodeOffset(9),
        }, // pc 6
        Instr::Jump {
            target: CodeOffset(6),
        },
        ret(),
        print(7, 1, 1), // pc 9: the exit path never wrote r7 after the call
        ret(),
    ]);
    let m = module(vec![main_fn(8, exit), callee_unit()], vec![Const::Int(1)]);
    assert!(
        matches!(
            verifies(&m),
            Err(VerifyError::ReadAfterCallWindow { reg: 7, pc: 9, .. })
        ),
        "{:?}",
        verifies(&m)
    );
    // Coinciding successors (exit = the next instruction): the join defines r7 on one edge only — rejected.
    let mut both = prelude();
    both.extend([
        Instr::IterNext {
            state: r(2),
            dst: r(7),
            dst2: None,
            exit: CodeOffset(7),
        }, // pc 6
        print(7, 1, 1), // pc 7
        ret(),
    ]);
    let m = module(vec![main_fn(8, both), callee_unit()], vec![Const::Int(1)]);
    assert!(
        matches!(
            verifies(&m),
            Err(VerifyError::ReadAfterCallWindow { reg: 7, pc: 7, .. })
        ),
        "{:?}",
        verifies(&m)
    );
}

/// The smallest verifier work budget that accepts `m` (the budget is charged before the work, so acceptance is
/// monotone in it).
fn min_work(m: &BytecodeModule) -> u64 {
    let host = NativeHost::with_print().with_collections();
    let reg = host.registry();
    let ok = |w: u64| {
        let limits = pura_bytecode::VerifyLimits {
            max_fixpoint_work: w,
            ..pura_bytecode::VerifyLimits::default()
        };
        pura_bytecode::verify_with_limits(m, &reg, &limits).is_ok()
    };
    assert!(
        ok(pura_bytecode::VerifyLimits::default().max_fixpoint_work),
        "the module verifies"
    );
    let (mut lo, mut hi) = (
        0u64,
        pura_bytecode::VerifyLimits::default().max_fixpoint_work,
    );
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

/// A collection extension's window is verifier work charged before it is done: the read pass, which scans the window
/// first, refuses an extension whose window exceeds the remaining budget — it does not do the work and leave the charge
/// to a later pass.
#[test]
fn a_collection_extension_window_is_charged_before_the_read_pass_scans_it() {
    const K: u16 = 4000;
    let build = |with_extension: bool| {
        let mut code = vec![new(0, LIST_INT, u32::from(K))];
        for i in 0..u32::from(K) {
            code.push(load(1 + i, 0));
        }
        if with_extension {
            code.push(extend(0, 1, K));
        }
        code.push(ret());
        module(vec![main_fn(1 + u32::from(K), code)], vec![Const::Int(1)])
    };
    let host = NativeHost::with_print().with_collections();
    let reg = host.registry();
    // Enough for everything but the window (the module without the extension, plus one unit per window register):
    // the read pass's charge for the window crosses it, so the refusal is the read pass's own.
    let budget = min_work(&build(false)) + u64::from(K);
    let limits = pura_bytecode::VerifyLimits {
        max_fixpoint_work: budget,
        ..pura_bytecode::VerifyLimits::default()
    };
    match pura_bytecode::verify_with_limits(&build(true), &reg, &limits) {
        Err(VerifyError::ResourceLimitExceeded { what }) => {
            assert_eq!(
                what, "read/type analysis work",
                "refused by the read pass, before a later pass"
            )
        }
        other => panic!("expected a resource refusal, got {other:?}"),
    }
}

/// The smallest verifier work budget whose refusal is no longer reported by the pass labelled `label` (that pass, and
/// every pass before it, completes within it).
fn past_pass(m: &BytecodeModule, label: &str) -> u64 {
    let host = NativeHost::with_print().with_collections();
    let reg = host.registry();
    let past = |w: u64| {
        let limits = pura_bytecode::VerifyLimits {
            max_fixpoint_work: w,
            ..pura_bytecode::VerifyLimits::default()
        };
        !matches!(
            pura_bytecode::verify_with_limits(m, &reg, &limits),
            Err(VerifyError::ResourceLimitExceeded { what }) if what == label
        )
    };
    let (mut lo, mut hi) = (
        0u64,
        pura_bytecode::VerifyLimits::default().max_fixpoint_work,
    );
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if past(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

/// A typed native call's argument window is charged by the read pass like every other call (`2·argc`, before the window
/// is scanned). The read pass's span (the budget between completing the fixpoint and completing the read pass) grows by
/// an exact, documented amount per `Move` + load + typed-call step; without the window charge (the earlier defect) the
/// step would cost 4 less.
#[test]
fn a_typed_native_call_window_is_charged_by_the_read_pass() {
    let build = |calls: u32| {
        let mut code = vec![new(0, LIST_INT, 0)];
        for _ in 0..calls {
            code.push(Instr::Move {
                dst: r(1),
                src: r(0),
            });
            code.push(load(2, 0));
            code.push(callt(nat::LIST_PUSH, 1, 2, 1, UNIT_RET));
        }
        code.push(ret());
        module(vec![main_fn(3, code)], vec![Const::Int(1)])
    };
    let span = |n: u32| {
        let m = build(n);
        past_pass(&m, "read/type analysis work") - past_pass(&m, "fixpoint work")
    };
    // The function's fixed read-pass charges cancel in the difference; each call step adds exactly its charge.
    let (one, many) = (span(1), span(101));
    // Per step, each of the three instructions costs its read-pass unit, the rebuild of the in-block state (the
    // previous instruction's transfer, 1) and the insertion of its written register (1); the typed call adds its
    // window, 2 × argc = 4. Without the window charge a step costs 9.
    assert_eq!(
        many - one,
        100 * (3 * (1 + 1 + 1) + 2 * 2),
        "read-pass charge of 100 more typed-call steps"
    );
}
