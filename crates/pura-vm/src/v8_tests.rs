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
    let __imp1 = crate::test_imported(m, &reg);
    let v = verify(&__imp1, &reg).unwrap_or_else(|e| panic!("the module verifies: {e:?}"));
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
    verify(&crate::test_imported(m, &host.registry()), &host.registry())
        .expect_err("the module is rejected")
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
    verify(&crate::test_imported(m, &host.registry()), &host.registry()).map(|_| ())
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
        pura_bytecode::verify_with_limits(&crate::test_imported(m, &reg), &reg, &limits).is_ok()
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
    match pura_bytecode::verify_with_limits(
        &crate::test_imported(&build(true), &reg),
        &reg,
        &limits,
    ) {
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
            pura_bytecode::verify_with_limits(&crate::test_imported(m, &reg), &reg, &limits),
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

// ---------------------------------------------------------------------------------------------------------------
// Lending a typed native's argument window (no duplication): arity 0..=4 lent, wider windows
// duplicated; destination overlap; reference arguments; a stale argument refused before anything is lent.

use crate::native::NativeFailure;
use pura_bytecode::{NTy, ParamSig, ValTy};

/// A host with the print native, the collection natives and the test natives: `sum{k}` (k `Int`s → their sum, k =
/// 0..=5) and `lists{k}` (k `List<Int>`s → how many are non-empty, k = 1..=5). Returns (host, sum indices, lists indices).
fn lending_host() -> (NativeHost, Vec<u32>, Vec<u32>) {
    let mut host = NativeHost::with_print().with_collections();
    let int = || NTy::Leaf(ValTy::Int);
    let list = || NTy::Coll(CollCtor::List, vec![NTy::Leaf(ValTy::Int)]);
    let names_s = ["t.sum0", "t.sum1", "t.sum2", "t.sum3", "t.sum4", "t.sum5"];
    let names_l = [
        "t.lists0", "t.lists1", "t.lists2", "t.lists3", "t.lists4", "t.lists5",
    ];
    let mut sums = Vec::new();
    let mut lists = Vec::new();
    for k in 0..=5usize {
        let i = host.push_param(
            names_s[k],
            ParamSig {
                tparams: vec![],
                params: vec![int(); k],
                ret: int(),
            },
            |a, _c| {
                let mut s = 0i64;
                for v in a {
                    let Value::Int(x) = v else {
                        return Err(NativeFailure::HeapIntegrity);
                    };
                    s += x;
                }
                Ok(Value::Int(s))
            },
        );
        host.declare_leaf_for_test(i);
        sums.push(i as u32);
        let i = host.push_param(
            names_l[k],
            ParamSig {
                tparams: vec![],
                params: vec![list(); k],
                ret: int(),
            },
            |a, c| {
                let mut n = 0i64;
                for v in a {
                    if c.coll_is_empty(v, crate::native::CollKindForTest::List)?
                        == Value::Bool(false)
                    {
                        n += 1;
                    }
                }
                Ok(Value::Int(n))
            },
        );
        host.declare_leaf_for_test(i);
        lists.push(i as u32);
    }
    (host, sums, lists)
}

fn run_host(m: &BytecodeModule, host: &NativeHost) -> (Result<Value, VmError>, String) {
    let reg = host.registry();
    let __imp2 = crate::test_imported(m, &reg);
    let v = verify(&__imp2, &reg).unwrap_or_else(|e| panic!("the module verifies: {e:?}"));
    let mut out: Vec<u8> = Vec::new();
    crate::exec::test_hooks::LAST_LIVE.with(|l| l.set(None));
    let res = crate::exec::execute_value(&v, host, FuncIdx(0), &[], &mut out, &Limits::default());
    (res, String::from_utf8(out).expect("utf-8"))
}

fn lent_calls() -> u64 {
    crate::exec::test_hooks::LENT_CALLS.with(std::cell::Cell::get)
}

fn tcall(native: u32, base: u32, argc: u16, dst: u32) -> Instr {
    Instr::CallNativeT {
        native: NativeIdx(native),
        base: r(base),
        argc,
        dst: r(dst),
        ret: TypeRef::Open(2),
    }
}

#[test]
fn a_typed_native_window_of_0_to_4_is_lent_and_a_wider_one_duplicated_with_the_same_result() {
    let (host, sums, _) = lending_host();
    for k in 0..=5u32 {
        for overlap in [false, true] {
            if overlap && k == 0 {
                continue;
            }
            // r1..=rk = 10, 20, ...; the result goes to r(k+1) (separate) or r1 (overlapping the window).
            let mut code: Vec<Instr> = (0..k).map(|i| load(1 + i, i)).collect();
            let dst = if overlap { 1 } else { k + 1 };
            code.push(tcall(sums[k as usize], 1, k as u16, dst));
            let shown = if overlap { k } else { k + 1 };
            code.push(print(1, shown as u16, 9));
            code.push(ret());
            let consts = (0..5).map(|i| Const::Int(10 * (i + 1))).collect();
            let m = module(vec![main_fn(10, code)], consts);
            let before = lent_calls();
            let (res, out) = run_host(&m, &host);
            assert!(res.is_ok(), "k={k} overlap={overlap}: {res:?}");
            let sum: i64 = (1..=i64::from(k)).map(|i| 10 * i).sum();
            let mut want: Vec<String> = (1..=k).map(|i| (10 * i).to_string()).collect();
            if overlap {
                want[0] = sum.to_string();
            } else {
                want.push(sum.to_string());
            }
            assert_eq!(
                out,
                want.join(" ") + "\n",
                "k={k} overlap={overlap}: arguments intact, result written"
            );
            assert_eq!(
                lent_calls() - before,
                u64::from(k <= 4),
                "k={k}: lent iff k <= 4"
            );
            assert_eq!(
                crate::exec::test_hooks::last_live(),
                0,
                "k={k}: every object released"
            );
        }
    }
}

/// Lists as arguments (reference values), the same list in several positions (aliases), the result written over the
/// receiver: every argument survives the call with its count unchanged and the run ends with nothing alive.
#[test]
fn lent_reference_arguments_and_aliases_keep_their_counts() {
    let (host, _, lists) = lending_host();
    for k in 1..=5u32 {
        // r1 = [7]; r2..=rk alias r1 or are fresh empty lists (alternating).
        let mut code = vec![new(1, LIST_INT, 1), load(8, 0), extend(1, 8, 1)];
        for i in 1..k {
            if i % 2 == 1 {
                code.push(Instr::Move {
                    dst: r(1 + i),
                    src: r(1),
                });
            } else {
                code.push(new(1 + i, LIST_INT, 0));
            }
        }
        code.push(tcall(lists[k as usize], 1, k as u16, 7));
        code.push(print(7, 1, 9));
        code.push(print(1, 1, 9));
        code.push(tcall(lists[k as usize], 1, k as u16, 1)); // destination = the receiver register
        code.push(print(1, 1, 9));
        code.push(ret());
        let m = module(vec![main_fn(10, code)], vec![Const::Int(7)]);
        let (res, out) = run_host(&m, &host);
        assert!(res.is_ok(), "k={k}: {res:?}");
        let n = 1 + (1..k).filter(|i| i % 2 == 1).count();
        assert_eq!(out, format!("{n}\n[7]\n{n}\n"), "k={k}");
        assert_eq!(
            crate::exec::test_hooks::last_live(),
            0,
            "k={k}: every object released"
        );
    }
}

/// A stale reference in any position of the window is refused with `HeapIntegrity` before anything is lent (the same
/// refusal duplication makes), for lent and duplicated widths alike.
#[test]
fn a_stale_argument_is_refused_before_the_window_is_lent() {
    let (host, _, lists) = lending_host();
    for k in 1..=5u32 {
        for j in 0..k {
            let mut code = Vec::new();
            for i in 0..k {
                code.push(new(1 + i, LIST_INT, 0));
            }
            code.push(tcall(lists[k as usize], 1, k as u16, 7));
            code.push(ret());
            let m = module(vec![main_fn(10, code)], vec![]);
            crate::exec::test_hooks::stale_arg_at_next_native(j);
            let before = lent_calls();
            let (res, _) = run_host(&m, &host);
            assert!(
                matches!(res, Err(VmError::HeapIntegrity)),
                "k={k} j={j}: {res:?}"
            );
            assert_eq!(lent_calls(), before, "k={k} j={j}: nothing lent");
        }
    }
}

// ---- the extension tier against the general dispatch, at bytecode level ---------------------------------------------

/// One run of `m` with collection members either lowered (extension tier) or not (general dispatch): the result, the
/// output, and the extension tier's (entered, completed) counts of the member family.
fn run_tier(
    m: &BytecodeModule,
    general: bool,
    limits: &Limits,
    before: impl FnOnce(),
) -> (String, String, [u64; 2], [u64; 2]) {
    struct Restore;
    impl Drop for Restore {
        fn drop(&mut self) {
            crate::ext::GENERAL_ONLY.with(|g| g.set(false));
        }
    }
    let _restore = Restore;
    crate::ext::GENERAL_ONLY.with(|g| g.set(general));
    let host = NativeHost::with_print().with_collections();
    let reg = host.registry();
    let __imp3 = crate::test_imported(m, &reg);
    let v = verify(&__imp3, &reg).unwrap_or_else(|e| panic!("the module verifies: {e:?}"));
    let mut out: Vec<u8> = Vec::new();
    crate::ext::EXECUTED.with(|c| c.set([0; crate::ext::FAMILIES]));
    crate::ext::COMPLETED.with(|c| c.set([0; crate::ext::FAMILIES]));
    before();
    let res = crate::exec::execute_value(&v, &host, FuncIdx(0), &[], &mut out, limits);
    let e = crate::ext::EXECUTED.with(std::cell::Cell::get);
    let c = crate::ext::COMPLETED.with(std::cell::Cell::get);
    let (co, me) = (
        usize::from(crate::ext::FAM_COLL),
        usize::from(crate::ext::FAM_MEMBER),
    );
    (
        format!("{res:?}"),
        String::from_utf8(out).expect("utf-8"),
        [e[co], c[co]],
        [e[me], c[me]],
    )
}

fn steps(n: u64) -> Limits {
    Limits {
        steps: crate::StepPolicy::Finite(crate::StepBudget::new(n).expect("supported budget")),
        ..Limits::default()
    }
}

/// A stale reference in the receiver or in the argument of a collection member is refused with `HeapIntegrity`
/// **before the member's own step**, by the same window check, in both tiers: at every step budget the two tiers give
/// the same result, and with the budget that reaches the call exactly, the fault (not the budget) is reported. The
/// window registers hold the only reference here, so the injected decrement makes the reference stale at the call.
#[test]
fn a_stale_member_argument_is_refused_before_the_members_step_in_both_tiers() {
    let code = vec![
        new(1, LIST_LIST, 0),
        new(2, LIST_INT, 0),
        callt(nat::LIST_PUSH, 1, 2, 3, UNIT_RET),
        ret(),
    ];
    let m = module(vec![main_fn(6, code)], vec![]);
    // Without injection: the member runs in the tier asked for, and completes.
    let (r, _, _, member) = run_tier(&m, false, &Limits::default(), || ());
    assert!(r.starts_with("Ok"), "{r}");
    assert_eq!(member, [1, 1], "lowered: entered and completed");
    let (r, _, _, member) = run_tier(&m, true, &Limits::default(), || ());
    assert!(r.starts_with("Ok"), "{r}");
    assert_eq!(member, [0, 0], "general: the extension tier is not entered");
    let fault = format!("{:?}", Err::<Value, _>(VmError::HeapIntegrity));
    for j in 0..2u32 {
        let inject = || crate::exec::test_hooks::stale_arg_at_next_native(j);
        let (r, _, _, member) = run_tier(&m, false, &Limits::default(), inject);
        assert_eq!(r, fault, "j={j}: extension tier");
        assert_eq!(member, [1, 0], "j={j}: entered, refused before completing");
        let (r, _, _, _) = run_tier(&m, true, &Limits::default(), inject);
        assert_eq!(r, fault, "j={j}: general dispatch");
        let mut fault_seen_at = None;
        for budget in 0..=12u64 {
            let (re, oe, _, _) = run_tier(&m, false, &steps(budget), inject);
            // a run refused before the call leaves the injection armed: disarm it before the next run
            let _ = crate::exec::test_hooks::take_stale_arg_for_test();
            let (rg, og, _, _) = run_tier(&m, true, &steps(budget), inject);
            let _ = crate::exec::test_hooks::take_stale_arg_for_test();
            assert_eq!((&re, &oe), (&rg, &og), "j={j} budget={budget}");
            if re == fault && fault_seen_at.is_none() {
                fault_seen_at = Some(budget);
            }
        }
        // The fault is reported from the first budget that reaches the call's window check; one step fewer is a
        // budget refusal. The member's own step is never needed to see the fault.
        let at = fault_seen_at.expect("the fault is reported under some budget");
        let (below, _, _, _) = run_tier(&m, false, &steps(at - 1), inject);
        let _ = crate::exec::test_hooks::take_stale_arg_for_test();
        assert!(below.contains("StepBudgetExceeded"), "j={j}: {below}");
        let (clean_ok, _, _, _) = run_tier(&m, false, &steps(at), || ());
        assert!(
            clean_ok.contains("StepBudgetExceeded"),
            "j={j}: without the fault, budget {at} does not cover the member's own step ({clean_ok})"
        );
    }
}

/// The extension tier advances the pc by exactly one. Straight-line code (no back edge, so the test terminates whatever
/// the pc does): a constant is reloaded after each lowered instruction, and the last one loaded is printed. Skipping an
/// instruction prints an earlier constant and changes the exact step count.
#[test]
fn an_extension_instruction_advances_the_pc_by_exactly_one() {
    // Constants: 0 Int 10, 1 Int 20, 2 Int 30.
    let code = vec![
        new(0, LIST_INT, 0),
        load(1, 0),
        Instr::Len {
            dst: r(2),
            coll: r(0),
        },
        load(1, 1),
        Instr::Move {
            dst: r(3),
            src: r(0),
        },
        callt(nat::LIST_IS_EMPTY, 3, 1, 4, BOOL_RET),
        load(1, 2),
        print(1, 1, 5),
        ret(),
    ];
    let m = module(
        vec![main_fn(8, code)],
        vec![Const::Int(10), Const::Int(20), Const::Int(30)],
    );
    for general in [false, true] {
        let (r, out, coll, member) = run_tier(&m, general, &Limits::default(), || ());
        assert!(r.starts_with("Ok"), "general={general}: {r}");
        assert_eq!(
            out, "30\n",
            "general={general}: every instruction ran, in order"
        );
        let want = if general { [0, 0] } else { [1, 1] };
        assert_eq!((coll, member), (want, want), "general={general}: tier used");
    }
    // The exact step boundary is the same in both tiers, and one step fewer is refused.
    let boundary = |general: bool| {
        (0..64u64)
            .find(|n| run_tier(&m, general, &steps(*n), || ()).0.starts_with("Ok"))
            .expect("completes within 64 steps")
    };
    let b = boundary(false);
    assert_eq!(b, boundary(true), "the same step boundary in both tiers");
    for general in [false, true] {
        let (r, _, _, _) = run_tier(&m, general, &steps(b - 1), || ());
        assert!(r.contains("StepBudgetExceeded"), "general={general}: {r}");
    }
}

/// The extension tier checks a member's result against its declared type and reports a violation as the general call
/// does (`NativeReturnContract` with the expected and the found type), before anything is written.
#[test]
fn a_member_result_of_another_type_is_a_return_contract_violation_in_the_extension_tier() {
    let code = vec![
        new(1, LIST_INT, 0),
        callt(nat::LIST_IS_EMPTY, 1, 1, 4, BOOL_RET),
        ret(),
    ];
    let m = module(vec![main_fn(6, code)], vec![]);
    let (ok, _, _, member) = run_tier(&m, false, &Limits::default(), || ());
    assert!(ok.starts_with("Ok"), "{ok}");
    assert_eq!(member, [1, 1]);
    let (r, _, _, member) = run_tier(&m, false, &Limits::default(), || {
        crate::exec::test_hooks::forge_next_member_result();
    });
    let want = format!(
        "{:?}",
        Err::<Value, _>(VmError::NativeReturnContract {
            func: 0,
            pc: 1,
            expected: ValTy::Bool,
            found: ValTy::Int,
        })
    );
    assert_eq!(r, want);
    assert_eq!(
        member,
        [1, 0],
        "entered, refused before the result was written"
    );
}

/// [`run_tier`], also returning the errors as the interpreter raised them (before unwinding or teardown could replace
/// them): error, step counter, function, pc and live objects at the instant each was raised.
fn run_tier_raised(
    m: &BytecodeModule,
    general: bool,
    limits: &Limits,
    before: impl FnOnce(),
) -> (String, Vec<crate::exec::test_hooks::Raised>) {
    let _ = crate::exec::test_hooks::take_raised();
    let (r, _, _, _) = run_tier(m, general, limits, before);
    (r, crate::exec::test_hooks::take_raised())
}

/// A stale collection-member argument at the exact step boundaries, stated outcome by outcome.
///
/// The run's result is `HeapIntegrity` whenever the call is reached, whichever check found the fault first: a fault
/// latched at any point, teardown included, ends the run as an integrity error. So the final result cannot tell the
/// tiers apart. What can is the error the instruction itself raised: the general call refuses a stale argument when
/// it checks the window, before the member's own step; the extension tier must raise the same error at the same step
/// count, not a budget refusal from the member's step.
///
/// With `B` = the steps charged before the member's own step (here 6: two constructions, the call, two arguments, one
/// resolution):
/// - budget `B - 1`, any stale position: the call's own charges are refused; nothing is injected; `StepBudgetExceeded`
///   is raised and is the result, in both tiers;
/// - budget `B` (the member's own step is NOT affordable), stale receiver or stale argument: `HeapIntegrity` is raised,
///   at step count `B`, at the call's pc, in both tiers;
/// - budget `B + 1` and unlimited: the same.
#[test]
fn a_stale_member_argument_raises_the_same_error_at_the_same_step_in_both_tiers() {
    let code = vec![
        new(1, LIST_LIST, 0),
        new(2, LIST_INT, 0),
        callt(nat::LIST_PUSH, 1, 2, 3, UNIT_RET),
        ret(),
    ];
    let m = module(vec![main_fn(6, code)], vec![]);
    const B: u64 = 6;
    let integrity = format!("{:?}", VmError::HeapIntegrity);
    let integrity_result = format!("{:?}", Err::<Value, _>(VmError::HeapIntegrity));
    for j in 0..2u32 {
        let inject = || crate::exec::test_hooks::stale_arg_at_next_native(j);
        for general in [false, true] {
            let tier = if general { "general" } else { "extension" };
            // B - 1: refused before the member is reached.
            let (r, raised) = run_tier_raised(&m, general, &steps(B - 1), inject);
            assert_eq!(
                crate::exec::test_hooks::take_stale_arg_for_test(),
                Some(j),
                "j={j} {tier}: the injection point was not reached under B - 1"
            );
            let budget = format!("{:?}", VmError::StepBudgetExceeded { max: B - 1 });
            assert_eq!(r, format!("Err({budget})"), "j={j} {tier} at B - 1");
            assert_eq!(raised.len(), 1, "j={j} {tier} at B - 1: {raised:?}");
            assert_eq!(raised[0].error, budget, "j={j} {tier} at B - 1");
            // B, B + 1 and unlimited: the fault is what the instruction raises, at step count B, at the call.
            for limits in [steps(B), steps(B + 1), Limits::default()] {
                let finite = matches!(limits.steps, crate::StepPolicy::Finite(_));
                let (r, raised) = run_tier_raised(&m, general, &limits, inject);
                assert_eq!(r, integrity_result, "j={j} {tier}");
                assert!(!raised.is_empty(), "j={j} {tier}: an error was raised");
                assert_eq!(raised[0].error, integrity, "j={j} {tier}: first raised");
                assert_eq!(
                    (raised[0].func, raised[0].pc),
                    (0, 2),
                    "j={j} {tier}: at the call"
                );
                if finite {
                    assert_eq!(
                        raised[0].steps, B,
                        "j={j} {tier}: before the member's own step"
                    );
                }
            }
        }
    }
}

/// Argument windows are lent only to natives that are leaves by contract. A native without that class receives
/// duplicated arguments whatever the window's width (the registers keep their values during the call), with the same
/// result and the same step boundary as when it is declared a leaf.
#[test]
fn an_unclassified_native_is_never_lent_its_argument_window() {
    let build = |leaf: bool| {
        let mut host = NativeHost::with_print().with_collections();
        let i = host.push_param(
            "t.count",
            ParamSig {
                tparams: vec![],
                params: vec![
                    NTy::Coll(CollCtor::List, vec![NTy::Leaf(ValTy::Int)]),
                    NTy::Leaf(ValTy::Int),
                ],
                ret: NTy::Leaf(ValTy::Int),
            },
            |a, c| {
                let empty = c.coll_is_empty(&a[0], crate::native::CollKindForTest::List)?;
                let Value::Int(x) = a[1] else {
                    return Err(NativeFailure::HeapIntegrity);
                };
                Ok(Value::Int(if empty == Value::Bool(true) { x } else { -x }))
            },
        );
        if leaf {
            host.declare_leaf_for_test(i);
        }
        (host, i as u32)
    };
    let mut outcomes = Vec::new();
    for leaf in [true, false] {
        let (host, native) = build(leaf);
        let code = vec![
            new(1, LIST_INT, 0),
            load(2, 0),
            tcall(native, 1, 2, 3),
            print(3, 1, 4),
            ret(),
        ];
        let m = module(vec![main_fn(6, code)], vec![Const::Int(41)]);
        let before = lent_calls();
        let (r, out) = run_host(&m, &host);
        let lent = lent_calls() - before;
        assert!(r.is_ok(), "leaf={leaf}: {r:?}");
        assert_eq!(out, "41\n", "leaf={leaf}");
        assert_eq!(lent, u64::from(leaf), "leaf={leaf}: windows lent");
        // The exact step boundary does not depend on how the arguments are passed.
        let reg = host.registry();
        let __imp4 = crate::test_imported(&m, &reg);
        let v = verify(&__imp4, &reg).expect("verifies");
        let boundary = (0..64u64)
            .find(|n| {
                let mut o: Vec<u8> = Vec::new();
                crate::exec::execute_value(&v, &host, FuncIdx(0), &[], &mut o, &steps(*n)).is_ok()
            })
            .expect("completes within 64 steps");
        outcomes.push(boundary);
    }
    assert_eq!(
        outcomes[0], outcomes[1],
        "the same step boundary, lent or duplicated"
    );
}

/// Every native of the standard and conformance catalogs that receives a lent window is a leaf in the catalog, and
/// the natives that reach the embedder (output, resources) are not.
#[test]
fn the_catalog_classes_decide_which_natives_are_lent_to() {
    for host in [
        NativeHost::standard().with_collections(),
        NativeHost::conformance().with_collections(),
    ] {
        for (i, native) in host.catalog().natives().enumerate() {
            assert_eq!(
                host.is_leaf(i as u32),
                native.class() == pura_natives::Class::Leaf,
                "{}",
                native.name()
            );
        }
        let print = host
            .catalog()
            .natives()
            .position(|n| n.name() == "print")
            .expect("print is in the catalog");
        assert!(!host.is_leaf(print as u32), "print reaches the output sink");
        assert!(
            !host.is_leaf(host.len() as u32),
            "an index outside the host is not a leaf"
        );
    }
}

/// A leaf test native over two `List<Int>`: pushes `7` onto the first, then reports whether the second is empty; with
/// `fail`, it then fails with an index error (after the mutation).
fn mutating_host(fail: bool) -> (NativeHost, u32) {
    let mut host = NativeHost::with_print().with_collections();
    let list = || NTy::Coll(CollCtor::List, vec![NTy::Leaf(ValTy::Int)]);
    let i = host.push_param(
        "t.push_then_probe",
        ParamSig {
            tparams: vec![],
            params: vec![list(), list()],
            ret: NTy::Leaf(ValTy::Bool),
        },
        move |a, c| {
            c.member(crate::native::CollMember::ListPush, &a[0], &Value::Int(7))?;
            let empty = c.coll_is_empty(&a[1], crate::native::CollKindForTest::List)?;
            if fail {
                return Err(NativeFailure::IndexOutOfBounds { index: 9, len: 1 });
            }
            Ok(empty)
        },
    );
    host.declare_leaf_for_test(i);
    (host, i as u32)
}

/// A lent window whose two registers hold the SAME list, given to a native that mutates through the first and reads
/// through the second: the native sees its own mutation through the alias, both registers hold the list again after
/// the call (the mutation is visible through each), and nothing is leaked or released twice.
#[test]
fn a_mutating_leaf_native_sees_its_mutation_through_an_aliased_lent_argument() {
    let (host, native) = mutating_host(false);
    let code = vec![
        new(1, LIST_INT, 0),
        Instr::Move {
            dst: r(2),
            src: r(1),
        },
        callt(native, 1, 2, 3, BOOL_RET),
        print(3, 1, 9),
        print(1, 1, 9),
        print(2, 1, 9),
        // A distinct second list: the mutation of the first is not seen through it.
        new(2, LIST_INT, 0),
        callt(native, 1, 2, 3, BOOL_RET),
        print(3, 1, 9),
        print(1, 1, 9),
        print(2, 1, 9),
        ret(),
    ];
    let m = module(vec![main_fn(10, code)], vec![]);
    let before = lent_calls();
    let (res, out) = run_host(&m, &host);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "false\n[7]\n[7]\ntrue\n[7, 7]\n[]\n");
    assert_eq!(lent_calls() - before, 2, "both windows were lent");
    assert_eq!(crate::exec::test_hooks::last_live(), 0);
}

/// The result of a lent call written over the first, the middle or the last register of its own window: the argument
/// that was there is released exactly once, the others keep their values, and nothing stays alive.
#[test]
fn a_lent_calls_result_may_overwrite_any_register_of_its_window() {
    let (host, _, lists) = lending_host();
    for dst in 1..=3u32 {
        let mut code = vec![
            new(1, LIST_INT, 0),
            new(2, LIST_INT, 1),
            load(8, 0),
            extend(2, 8, 1),
            new(3, LIST_INT, 0),
        ];
        code.push(tcall(lists[3], 1, 3, dst));
        for reg in 1..=3u32 {
            code.push(print(reg, 1, 9));
        }
        code.push(ret());
        let m = module(vec![main_fn(10, code)], vec![Const::Int(5)]);
        let (res, out) = run_host(&m, &host);
        assert!(res.is_ok(), "dst={dst}: {res:?}");
        // `lists3` counts its non-empty arguments: one (the second list).
        let shown = |reg: u32| {
            if reg == dst {
                "1"
            } else if reg == 2 {
                "[5]"
            } else {
                "[]"
            }
        };
        assert_eq!(
            out,
            format!("{}\n{}\n{}\n", shown(1), shown(2), shown(3)),
            "dst={dst}"
        );
        assert_eq!(crate::exec::test_hooks::last_live(), 0, "dst={dst}");
    }
}

/// A leaf native that fails AFTER mutating a lent argument: the error is the native's, the lent values are back in
/// their registers (each released exactly once at teardown: nothing alive, no integrity fault), and the mutation it
/// made before failing is not undone.
#[test]
fn a_leaf_native_failing_after_a_mutation_leaves_the_lent_window_restored() {
    let (host, native) = mutating_host(true);
    let code = vec![
        new(1, LIST_INT, 0),
        new(2, LIST_INT, 0),
        callt(native, 1, 2, 3, BOOL_RET),
        ret(),
    ];
    let m = module(vec![main_fn(10, code)], vec![]);
    let _ = crate::exec::test_hooks::take_raised();
    let before = lent_calls();
    let (res, _) = run_host(&m, &host);
    assert_eq!(lent_calls() - before, 1, "the window was lent");
    let want = VmError::IndexOutOfBounds {
        func: 0,
        pc: 2,
        index: 9,
        len: 1,
    };
    assert_eq!(res, Err(want.clone()));
    let raised = crate::exec::test_hooks::take_raised();
    assert_eq!(raised.len(), 1, "{raised:?}");
    assert_eq!(raised[0].error, format!("{want:?}"));
    assert_eq!((raised[0].func, raised[0].pc), (0, 2));
    // Both lists are alive in their registers when the error is raised (the first holds the pushed element).
    assert_eq!(
        raised[0].live, 2,
        "the lent lists were put back before the error left the call"
    );
    assert_eq!(
        crate::exec::test_hooks::last_live(),
        0,
        "released exactly once at teardown"
    );
}

/// An integrity fault latched while a window is lent: the call ends as `HeapIntegrity`, and the registers were given
/// their values back first (the lists are still accounted as live objects when the fault is raised).
#[test]
fn a_fault_latched_while_a_window_is_lent_is_an_integrity_error_after_restoration() {
    let (host, _, lists) = lending_host();
    let code = vec![
        new(1, LIST_INT, 0),
        new(2, LIST_INT, 0),
        tcall(lists[2], 1, 2, 3),
        ret(),
    ];
    let m = module(vec![main_fn(10, code)], vec![]);
    let _ = crate::exec::test_hooks::take_raised();
    let before = lent_calls();
    crate::exec::test_hooks::latch_after_first_native();
    let (res, _) = run_host(&m, &host);
    assert_eq!(lent_calls() - before, 1, "the window was lent");
    assert_eq!(res, Err(VmError::HeapIntegrity));
    let raised = crate::exec::test_hooks::take_raised();
    assert!(!raised.is_empty());
    assert_eq!(raised[0].error, format!("{:?}", VmError::HeapIntegrity));
    assert_eq!(
        raised[0].live, 2,
        "both lent lists are in their registers again"
    );
}

/// Every row of the operation table that no operation owns refuses: an entry carrying any of those slots is an
/// integrity error raised by the operation step itself — entered, not completed, nothing printed — and never another
/// operation's behaviour. All 239 unowned slots are run; the owned slot of the instruction itself is the control.
#[test]
fn an_entry_with_a_slot_no_operation_owns_is_an_integrity_error() {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            crate::ext::FORGED_SLOT.with(|f| f.set(None));
        }
    }
    let _reset = Reset;
    // Constant 0: Int 7.
    let code = vec![
        new(0, LIST_INT, 0),
        Instr::Len {
            dst: r(2),
            coll: r(0),
        },
        load(1, 0),
        print(1, 1, 5),
        ret(),
    ];
    let m = module(vec![main_fn(8, code)], vec![Const::Int(7)]);
    let run = |slot: u8| {
        run_tier(&m, false, &Limits::default(), || {
            crate::ext::FORGED_SLOT.with(|f| f.set(Some(slot)))
        })
    };
    let (res, out, coll, _) = run(crate::ext::SLOT_LEN_FOR_TEST);
    assert!(res.starts_with("Ok"), "control: {res}");
    assert_eq!(
        (out.as_str(), coll),
        ("7\n", [1, 1]),
        "control: the operation ran and completed"
    );
    let mut unowned = 0;
    for slot in 0..=u8::MAX {
        if crate::ext::slot_is_assigned(slot) {
            continue;
        }
        unowned += 1;
        let (res, out, coll, member) = run(slot);
        assert_eq!(res, "Err(HeapIntegrity)", "slot {slot}");
        assert_eq!(out, "", "slot {slot}: nothing ran after the refused entry");
        assert_eq!(
            (coll, member),
            ([1, 0], [0, 0]),
            "slot {slot}: entered, not completed"
        );
    }
    assert_eq!(
        unowned, 239,
        "3 collection slots, 8 member slots, 2 collection key slots (set and other), 1 map match slot, 1 typed map \
         index write slot and 2 upvalue slots are owned (the integer bit operation's former slot is among the refused)"
    );
    assert!(
        !crate::ext::slot_is_assigned(u8::MAX - 7),
        "the integer bit operation has no slot"
    );
}

/// The set `CollKey` slot runs only a set's `insert` / `contains`. An entry on that slot with any other member
/// code (here the `Len` entry, member code 0, forged onto it) is an integrity error raised before any effect: nothing
/// printed, entered and not completed. The unforged run is the control.
#[test]
fn a_non_set_member_on_the_set_key_slot_is_an_integrity_error() {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            crate::ext::FORGED_SLOT.with(|f| f.set(None));
        }
    }
    let _reset = Reset;
    let code = vec![
        new(0, LIST_INT, 0),
        Instr::Len {
            dst: r(2),
            coll: r(0),
        },
        load(1, 0),
        print(1, 1, 5),
        ret(),
    ];
    let m = module(vec![main_fn(8, code)], vec![Const::Int(7)]);
    let (res, out, coll, _) = run_tier(&m, false, &Limits::default(), || {});
    assert!(res.starts_with("Ok"), "control: {res}");
    assert_eq!((out.as_str(), coll), ("7\n", [1, 1]), "control");
    let (res, out, coll, _) = run_tier(&m, false, &Limits::default(), || {
        crate::ext::FORGED_SLOT.with(|f| f.set(Some(crate::ext::SLOT_SET_KEY_FOR_TEST)))
    });
    assert_eq!(res, "Err(HeapIntegrity)");
    assert_eq!(out, "", "nothing ran after the refused entry");
    assert_eq!(coll, [1, 0], "entered, not completed");
}

/// The lowering lowers a member call only when the member agrees with the call site. With a native bound to a member
/// of another arity, and with one bound to a member of another result type (bindings the catalog never produces, so
/// the verified signature and the member disagree), the call is not lowered: no member operation is entered, and the
/// program ends exactly as it does with nothing lowered. The correctly bound native is the control: it is lowered.
#[test]
fn a_member_that_disagrees_with_its_call_site_is_not_lowered() {
    use crate::native::CollMember as M;
    fn run(
        m: &BytecodeModule,
        rebind: Option<(u32, M)>,
        general: bool,
    ) -> (String, String, [u64; 2]) {
        struct Restore;
        impl Drop for Restore {
            fn drop(&mut self) {
                crate::ext::GENERAL_ONLY.with(|g| g.set(false));
            }
        }
        let _restore = Restore;
        crate::ext::GENERAL_ONLY.with(|g| g.set(general));
        let mut host = NativeHost::with_print().with_collections();
        if let Some((native, member)) = rebind {
            host.rebind_member_for_test(native as usize, member);
        }
        let reg = host.registry();
        let __imp5 = crate::test_imported(m, &reg);
        let v = verify(&__imp5, &reg).unwrap_or_else(|e| panic!("the module verifies: {e:?}"));
        let mut out: Vec<u8> = Vec::new();
        crate::ext::EXECUTED.with(|c| c.set([0; crate::ext::FAMILIES]));
        crate::ext::COMPLETED.with(|c| c.set([0; crate::ext::FAMILIES]));
        let res =
            crate::exec::execute_value(&v, &host, FuncIdx(0), &[], &mut out, &Limits::default());
        let me = usize::from(crate::ext::FAM_MEMBER);
        (
            format!("{res:?}"),
            String::from_utf8(out).expect("utf-8"),
            [
                crate::ext::EXECUTED.with(std::cell::Cell::get)[me],
                crate::ext::COMPLETED.with(std::cell::Cell::get)[me],
            ],
        )
    }
    // Constant 0: Int 7.
    let consts = || vec![Const::Int(7)];
    // One argument at the call site, `List.is_empty`: a member of arity 2 bound to it disagrees on the arity.
    let arity = module(
        vec![main_fn(
            8,
            vec![
                new(0, LIST_INT, 0),
                callt(nat::LIST_IS_EMPTY, 0, 1, 4, BOOL_RET),
                ret(),
            ],
        )],
        consts(),
    );
    // Two arguments and a `Bool` result at the call site, `Set.insert`: a member of arity 2 with a `Unit` result
    // bound to it agrees on the arity and disagrees on the result.
    let result = module(
        vec![main_fn(
            8,
            vec![
                new(0, SET_INT, 0),
                load(1, 0),
                callt(nat::SET_INSERT, 0, 2, 4, BOOL_RET),
                ret(),
            ],
        )],
        consts(),
    );
    // Each rebinding disagrees with its site in exactly one respect, so each check is the only one that stops it:
    // `Set.contains` has arity 2 and a `Bool` result (the one-argument site declares `Bool`); `List.push` has arity 2
    // and a `Unit` result (the two-argument site declares `Bool`).
    for (what, m, native, other) in [
        ("arity", &arity, nat::LIST_IS_EMPTY, M::SetContains),
        ("result", &result, nat::SET_INSERT, M::ListPush),
    ] {
        let (res, _, member) = run(m, None, false);
        assert!(res.starts_with("Ok"), "{what} control: {res}");
        assert_eq!(
            member,
            [1, 1],
            "{what} control: the catalog's binding is lowered and completes"
        );
        let (res, out, member) = run(m, Some((native, other)), false);
        assert_eq!(
            member,
            [0, 0],
            "{what}: a disagreeing member is not lowered ({res})"
        );
        let (res_g, out_g, _) = run(m, Some((native, other)), true);
        assert_eq!(
            (res, out),
            (res_g, out_g),
            "{what}: the program ends as with nothing lowered"
        );
    }
}

// ---- `CollExtend` past the capacity its `CollNew` admitted (accepted by the verifier: any collection of the type) ----

/// Runs `m` plain and metered (finite budget) and requires the same outcome and output; returns them.
fn run_both(m: &BytecodeModule) -> (Result<Value, VmError>, String) {
    let plain = run(m);
    let metered = run_with(
        m,
        &Limits {
            steps: crate::limits::StepPolicy::finite(100_000).expect("supported budget"),
            ..Limits::default()
        },
    );
    assert_eq!(
        format!("{plain:?}"),
        format!("{metered:?}"),
        "plain and metered agree"
    );
    plain
}

/// The fuzz finding's core: a `List<Int>` admitted for 2 entries and extended 3 times verifies (the verifier accepts
/// an extension of any list of the type), and the third entry is appended as `push` appends it. Before the fix the
/// run ended with `HeapIntegrity` at pc 6 (the VM inserted strictly within the admitted capacity).
#[test]
fn an_extension_past_the_admitted_capacity_appends_as_a_push() {
    // Constants: Int 7, 8, 9.
    let mut code = vec![
        new(0, LIST_INT, 2),
        load(1, 0),
        extend(0, 1, 1),
        load(1, 1),
        extend(0, 1, 1),
        load(1, 2),
        extend(0, 1, 1), // pc 6: past the 2 admitted entries
        Instr::Len {
            dst: r(2),
            coll: r(0),
        },
        print(2, 1, 3),
    ];
    code.extend([print(0, 1, 3), ret()]);
    let m = module(
        vec![main_fn(24, code)],
        vec![Const::Int(7), Const::Int(8), Const::Int(9)],
    );
    let (res, out) = run_both(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "3\n[7, 8, 9]\n");
}

/// The artifact's shape: an inner list appended to an outer list, then extended past its admitted capacity and
/// appended again. The extension is visible through both references (lists are shared, not copied).
#[test]
fn a_shared_inner_list_extended_past_its_capacity_is_visible_through_the_outer_list() {
    // Constants: Int 4, 5, 6.
    let code = vec![
        new(0, LIST_LIST, 2),
        new(1, LIST_INT, 2),
        load(2, 0),
        extend(1, 2, 1),
        load(2, 1),
        extend(1, 2, 1),
        extend(0, 1, 1), // the inner list is now shared
        load(2, 2),
        extend(1, 2, 1), // pc 8: a third entry in a 2-entry construction
        extend(0, 1, 1),
        print(0, 1, 3),
        ret(),
    ];
    let m = module(
        vec![main_fn(4, code)],
        vec![Const::Int(4), Const::Int(5), Const::Int(6)],
    );
    let (res, out) = run_both(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "[[4, 5, 6], [4, 5, 6]]\n");
}

/// A set admitted for 1 entry extended with two distinct elements (the table needs maintenance: growth) and a repeated
/// one (no new entry): an ordinary insertion each, 2 elements.
#[test]
fn a_set_extended_past_its_capacity_grows_as_an_insertion() {
    // Constants: Int 1, 2.
    let code = vec![
        new(0, SET_INT, 1),
        load(1, 0),
        extend(0, 1, 1),
        load(1, 1),
        extend(0, 1, 1), // pc 4: past the admitted entry
        load(1, 0),
        extend(0, 1, 1), // a repeated element
        Instr::Len {
            dst: r(2),
            coll: r(0),
        },
        print(2, 1, 3),
        ret(),
    ];
    let m = module(vec![main_fn(4, code)], vec![Const::Int(1), Const::Int(2)]);
    let (res, out) = run_both(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "2\n");
}

// ---- `CollExtend` past the admitted capacity: residual cases, refusals and partial effects ----------------------

fn coll_ty(ctor: CollCtor, args: &[PrimTy]) -> TypeExpr {
    TypeExpr::Coll {
        ctor,
        args: args.iter().map(|&p| TypeExpr::Prim(p)).collect(),
    }
}

fn metered(budget: u64) -> Limits {
    Limits {
        steps: crate::limits::StepPolicy::finite(budget).expect("supported budget"),
        ..Limits::default()
    }
}

/// Reserve 0: `CollNew` admits no storage, so every entry of one multi-entry extension is past the admitted capacity.
/// A list appends all three; a map keeps the first position of a repeated key with the later value; a set keeps one
/// of equal elements. Plain and metered agree; nothing is alive after teardown.
#[test]
fn an_extension_of_a_collection_reserved_for_zero_entries_inserts_every_entry() {
    // Constants: 0 Int 7, 1 Int 8, 2 Int 9, 3 "a", 4 "b", 5 "c".
    let code = vec![
        new(0, LIST_INT, 0),
        load(1, 0),
        load(2, 1),
        load(3, 2),
        extend(0, 1, 3),
        print(0, 1, 9),
        new(4, MAP_INT_STR, 0),
        load(10, 0),
        load(11, 3),
        load(12, 1),
        load(13, 4),
        load(14, 0), // key 7 again
        load(15, 5),
        extend(4, 10, 3),
        print(4, 1, 9),
        new(5, SET_INT, 0),
        load(16, 0),
        load(17, 1),
        load(18, 0),
        extend(5, 16, 3),
        print(5, 1, 9),
        ret(),
    ];
    let m = module(
        vec![main_fn(24, code)],
        vec![
            Const::Int(7),
            Const::Int(8),
            Const::Int(9),
            Const::Str("a".into()),
            Const::Str("b".into()),
            Const::Str("c".into()),
        ],
    );
    let (res, out) = run_both(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "[7, 8, 9]\n[7: \"c\", 8: \"b\"]\nSet::of(7, 8)\n");
}

/// Repeated extensions in a loop: a list, a map and a set, each admitted for one entry, extended with one entry per
/// iteration for 100 iterations (repeated growths past the admitted capacity; the `Int`-keyed tables install and
/// enlarge their index as they grow). Then the lengths, the last list element and the value of the last map key.
#[test]
fn extensions_repeated_in_a_loop_grow_past_the_admitted_capacity() {
    // Constants: 0 Int 0, 1 Int 100, 2 Int 1, 3 "v", 4 Int 99.
    let code = vec![
        new(0, LIST_INT, 1),
        new(4, MAP_INT_STR, 1),
        new(5, SET_INT, 1),
        load(1, 0),  // i = 0
        load(2, 1),  // 100
        load(3, 2),  // 1
        load(11, 3), // "v"
        Instr::IntCmp {
            op: pura_bytecode::CmpOp::Lt,
            dst: r(7),
            a: r(1),
            b: r(2),
        }, // pc 7
        Instr::JumpIfFalse {
            cond: r(7),
            target: CodeOffset(16),
        },
        extend(0, 1, 1),
        Instr::Move {
            dst: r(10),
            src: r(1),
        },
        extend(4, 10, 1),
        extend(5, 1, 1),
        Instr::IntArith {
            op: pura_bytecode::NumBinOp::Add,
            dst: r(1),
            a: r(1),
            b: r(3),
        },
        Instr::Jump {
            target: CodeOffset(7),
        },
        ret(), // pc 15 (not reached)
        Instr::Len {
            dst: r(12),
            coll: r(0),
        }, // pc 16
        print(12, 1, 13),
        Instr::Len {
            dst: r(12),
            coll: r(4),
        },
        print(12, 1, 13),
        Instr::Len {
            dst: r(12),
            coll: r(5),
        },
        print(12, 1, 13),
        load(14, 4),
        Instr::IndexGet {
            dst: r(12),
            coll: r(0),
            key: r(14),
        },
        print(12, 1, 13),
        Instr::IndexGet {
            dst: r(15),
            coll: r(4),
            key: r(14),
        },
        print(15, 1, 13),
        ret(),
    ];
    let m = module(
        vec![main_fn(24, code)],
        vec![
            Const::Int(0),
            Const::Int(100),
            Const::Int(1),
            Const::Str("v".into()),
            Const::Int(99),
        ],
    );
    let (res, out) = run_both(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "100\n100\n100\n99\nv\n");
}

/// A collection received as a parameter: `main` builds a map and a list (one admitted entry each) and passes them to
/// a function that extends both past their capacity; `main` sees the entries (the callee's parameters share the
/// objects).
#[test]
fn a_collection_received_as_a_parameter_is_extended_past_its_capacity() {
    // Constants: 0 Int 1, 1 "a", 2 Int 5, 3 "e".
    let main = main_fn(
        16,
        vec![
            new(0, MAP_INT_STR, 1),
            load(2, 0),
            load(3, 1),
            extend(0, 2, 1),
            new(1, LIST_INT, 1),
            extend(1, 2, 1),
            Instr::Move {
                dst: r(10),
                src: r(0),
            },
            Instr::Move {
                dst: r(11),
                src: r(1),
            },
            Instr::Call {
                func: FuncIdx(1),
                base: r(10),
                argc: 2,
                dst: r(12),
                targs: vec![],
            },
            print(0, 1, 13),
            print(1, 1, 13),
            ret(),
        ],
    );
    let mut callee = FunctionChunk::new("extend_both", 2);
    callee.params_ty = vec![
        coll_ty(CollCtor::Map, &[PrimTy::Int, PrimTy::Str]),
        coll_ty(CollCtor::List, &[PrimTy::Int]),
    ];
    callee.ret_ty = TypeExpr::Prim(PrimTy::Unit);
    callee.num_registers = 5;
    callee.code = vec![
        load(2, 2),
        load(3, 3),
        extend(0, 2, 1), // past the map's admitted entry
        extend(1, 2, 1), // past the list's admitted entry
        ret(),
    ];
    let m = module(
        vec![main, callee],
        vec![
            Const::Int(1),
            Const::Str("a".into()),
            Const::Int(5),
            Const::Str("e".into()),
        ],
    );
    let (res, out) = run_both(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "[1: \"a\", 5: \"e\"]\n[1, 5]\n");
}

/// A map admitted for 2 entries, extended by one instruction with 5 entries (a repeated key among them): the 3rd and
/// later entries are past the admitted capacity and grow the table; the repeated key keeps its first position and
/// takes the later value; `Len` and a lookup agree.
#[test]
fn a_map_extended_past_its_capacity_grows_as_an_insertion() {
    // Constants: 0..=3 Int 1, 2, 3, 4; 4 "a", 5 "b", 6 "c", 7 "x", 8 "d".
    let mut code = vec![new(0, MAP_INT_STR, 2)];
    for (i, (k, v)) in [(0u32, 4u32), (1, 5), (2, 6), (1, 7), (3, 8)]
        .iter()
        .enumerate()
    {
        code.push(load(1 + 2 * i as u32, *k));
        code.push(load(2 + 2 * i as u32, *v));
    }
    code.extend([
        extend(0, 1, 5),
        print(0, 1, 15),
        Instr::Len {
            dst: r(11),
            coll: r(0),
        },
        print(11, 1, 15),
        load(12, 1),
        Instr::IndexGet {
            dst: r(13),
            coll: r(0),
            key: r(12),
        },
        print(13, 1, 15),
        ret(),
    ]);
    let m = module(
        vec![main_fn(16, code)],
        vec![
            Const::Int(1),
            Const::Int(2),
            Const::Int(3),
            Const::Int(4),
            Const::Str("a".into()),
            Const::Str("b".into()),
            Const::Str("c".into()),
            Const::Str("x".into()),
            Const::Str("d".into()),
        ],
    );
    let (res, out) = run_both(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "[1: \"a\", 2: \"x\", 3: \"c\", 4: \"d\"]\n4\nx\n");
}

/// The map of `n` entries `1..=n` (values `"a"`, …) admitted for exactly `n`, with the keys `removed` taken out through
/// `Map.remove` (holes), then extended past its capacity with `extra` (key, value-constant) entries in one instruction,
/// then printed. Constants: `0..=9` Int 0..=9; `10..=19` "a".."j".
fn map_with_holes(n: u32, removed: &[u32], extra: &[(u32, u32)]) -> BytecodeModule {
    let mut code = vec![new(0, MAP_INT_STR, n)];
    for i in 0..n {
        code.push(load(1 + 2 * i, 1 + i));
        code.push(load(2 + 2 * i, 10 + i));
    }
    code.push(extend(0, 1, n as u16));
    for &k in removed {
        code.extend([
            Instr::Move {
                dst: r(40),
                src: r(0),
            },
            load(41, k),
            callt(nat::MAP_REMOVE, 40, 2, 42, TypeRef::Instance(OPT_STR)),
        ]);
    }
    for (i, &(k, v)) in extra.iter().enumerate() {
        code.push(load(20 + 2 * i as u32, k));
        code.push(load(21 + 2 * i as u32, v));
    }
    code.extend([extend(0, 20, extra.len() as u16), print(0, 1, 43), ret()]);
    let mut consts: Vec<Const> = (0..10).map(Const::Int).collect();
    consts.extend(["a", "b", "c", "d", "e", "f", "g", "h", "i", "j"].map(|s| Const::Str(s.into())));
    module(vec![main_fn(44, code)], consts)
}

/// A map with holes extended past its capacity. Capacity 4 with one hole (a quarter of the capacity): the first extra
/// entry compacts the table (one compaction, counted), the second grows it; the removed key re-inserted goes to the
/// end. Capacity 8 with one hole (under a quarter): the extra entry grows the table without compacting. Insertion
/// order is the order of the live entries in both.
#[test]
fn a_map_with_holes_extended_past_its_capacity_compacts_or_grows() {
    use crate::collections::table::COMPACTIONS;
    let compactions = |m: &BytecodeModule| {
        let before = COMPACTIONS.with(std::cell::Cell::get);
        let (res, out) = run_both(m);
        assert!(res.is_ok(), "{res:?}");
        // `run_both` runs twice (plain, metered).
        ((COMPACTIONS.with(std::cell::Cell::get) - before) / 2, out)
    };
    let (c, out) = compactions(&map_with_holes(4, &[1], &[(5, 14), (1, 10)]));
    assert_eq!(out, "[2: \"b\", 3: \"c\", 4: \"d\", 5: \"e\", 1: \"a\"]\n");
    assert_eq!(c, 1, "capacity 4, one hole: the first extra entry compacts");
    let (c, out) = compactions(&map_with_holes(8, &[3], &[(9, 18)]));
    assert_eq!(
        out,
        "[1: \"a\", 2: \"b\", 4: \"d\", 5: \"e\", 6: \"f\", 7: \"g\", 8: \"h\", 9: \"i\"]\n"
    );
    assert_eq!(
        c, 0,
        "capacity 8, one hole: the extra entry grows without compacting"
    );
}

/// An extension during an iteration is a structural change: the next `IterNext` is the controlled panic
/// `CollectionModifiedDuringIteration` at that instruction, whether the entry is within the admitted capacity (a list
/// admitted for 3 holding 2) or past it (a list admitted for 2, a map admitted for 1). The element read before the
/// extension was printed; nothing is alive after teardown (the iteration's hidden reference included).
#[test]
fn an_extension_during_an_iteration_is_a_modification() {
    // Constants: 0 Int 7, 1 Int 8, 2 "a".
    let list_case = |reserve: u32| {
        vec![
            new(0, LIST_INT, reserve),
            load(1, 0),
            load(2, 1),
            extend(0, 1, 2),
            Instr::IterInit {
                state: r(3),
                coll: r(0),
                mode: IterMode::Elements,
            },
            Instr::IterNext {
                state: r(3),
                dst: r(6),
                dst2: None,
                exit: CodeOffset(9),
            }, // pc 5
            print(6, 1, 9),
            extend(0, 1, 1),
            Instr::IterNext {
                state: r(3),
                dst: r(6),
                dst2: None,
                exit: CodeOffset(9),
            }, // pc 8
            ret(), // pc 9
        ]
    };
    let map_case = vec![
        new(0, MAP_INT_STR, 1),
        load(1, 0),
        load(2, 2),
        extend(0, 1, 1),
        Instr::IterInit {
            state: r(3),
            coll: r(0),
            mode: IterMode::Entries,
        },
        Instr::IterNext {
            state: r(3),
            dst: r(6),
            dst2: Some(r(7)),
            exit: CodeOffset(10),
        }, // pc 5
        print(6, 2, 9),
        load(1, 1),
        extend(0, 1, 1), // key 8: past the admitted entry
        Instr::IterNext {
            state: r(3),
            dst: r(6),
            dst2: Some(r(7)),
            exit: CodeOffset(10),
        }, // pc 9
        ret(),           // pc 10
    ];
    let consts = || vec![Const::Int(7), Const::Int(8), Const::Str("a".into())];
    for (what, code, pc, printed) in [
        ("list, within capacity", list_case(3), 8, "7\n"),
        ("list, past capacity", list_case(2), 8, "7\n"),
        ("map, past capacity", map_case, 9, "7 a\n"),
    ] {
        let m = module(vec![main_fn(10, code)], consts());
        let (res, out) = run_both(&m);
        assert_eq!(
            res.as_ref().unwrap_err(),
            &VmError::CollectionModifiedDuringIteration { func: 0, pc },
            "{what}"
        );
        assert_eq!(out, printed, "{what}");
    }
}

/// Aliases: a map and a set, each shared by a second register (`Move` shares the object), extended past their
/// capacity through the alias; the original register sees every entry; both references are released at teardown.
#[test]
fn a_collection_extended_through_an_alias_is_extended_for_every_reference() {
    // Constants: 0 Int 1, 1 Int 2, 2 Int 3, 3 "a", 4 "b", 5 "c".
    let code = vec![
        new(0, MAP_INT_STR, 1),
        load(1, 0),
        load(2, 3),
        extend(0, 1, 1),
        Instr::Move {
            dst: r(5),
            src: r(0),
        },
        load(1, 1),
        load(2, 4),
        load(3, 2),
        load(4, 5),
        extend(5, 1, 2), // through the alias, past the admitted entry
        print(0, 1, 9),
        new(6, SET_INT, 1),
        Instr::Move {
            dst: r(7),
            src: r(6),
        },
        load(1, 0),
        extend(6, 1, 1),
        load(1, 1),
        load(2, 2),
        extend(7, 1, 2), // through the alias
        print(6, 1, 9),
        ret(),
    ];
    let m = module(
        vec![main_fn(10, code)],
        vec![
            Const::Int(1),
            Const::Int(2),
            Const::Int(3),
            Const::Str("a".into()),
            Const::Str("b".into()),
            Const::Str("c".into()),
        ],
    );
    let (res, out) = run_both(&m);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "[1: \"a\", 2: \"b\", 3: \"c\"]\nSet::of(1, 2, 3)\n");
}

/// The program of the resource-limit boundaries: a map admitted for 1 entry and six (key, value) pairs loaded, then
/// `"before"` printed, one extension with the first `count` pairs (`count` 1..=6; past the admitted capacity from the
/// second entry on: growths), and `"after"` printed. The extension is the only instruction between the two prints, and
/// everything else is the same for every `count`.
fn extend_between_prints(count: u16) -> BytecodeModule {
    // Constants: 0 "before", 1 "after", 2..=7 Int 1..=6, 8 "v".
    let mut code = vec![new(0, MAP_INT_STR, 1)];
    for i in 0..6u32 {
        code.push(load(1 + 2 * i, 2 + i));
        code.push(load(2 + 2 * i, 8));
    }
    code.extend([
        load(20, 0),
        load(22, 1),
        print(20, 1, 21),
        extend(0, 1, count),
        print(22, 1, 21),
        ret(),
    ]);
    let mut consts = vec![Const::Str("before".into()), Const::Str("after".into())];
    consts.extend((1..=6).map(Const::Int));
    consts.push(Const::Str("v".into()));
    module(vec![main_fn(24, code)], consts)
}

/// Refusal by the step budget during a multi-entry extension past capacity, at the exact limit and ±1: `T` is the
/// smallest budget at which the run succeeds; it succeeds at `T` and `T + 1` and is refused with `StepBudgetExceeded`
/// at `T − 1` (at the final return); every budget below `T` is refused (the same error), with nothing alive after
/// teardown (the committed entries are released). Each entry
/// is charged on its own: the budgets refused between the two prints (after `"before"`, without `"after"`) are at
/// least 5 more for 6 entries than for 1, so the refusal falls inside the extension, entry by entry.
#[test]
fn an_extension_refused_by_the_step_budget_at_the_exact_limit() {
    let window = |count: u16| {
        let m = extend_between_prints(count);
        let mut between = 0u64;
        let mut total = None;
        for b in 1..100_000u64 {
            let (res, out) = run_with(&m, &metered(b));
            if res.is_ok() {
                assert_eq!(out, "before\nafter\n");
                total = Some(b);
                break;
            }
            assert!(
                matches!(res, Err(VmError::StepBudgetExceeded { max }) if max == b),
                "count {count} budget {b}: {res:?}"
            );
            assert!(
                ["", "before\n", "before\nafter\n"].contains(&out.as_str()),
                "budget {b}: {out:?}"
            );
            between += u64::from(out == "before\n");
        }
        let total = total.expect("succeeds within the budgets swept");
        for (b, ok) in [(total - 1, false), (total, true), (total + 1, true)] {
            let (res, out) = run_with(&m, &metered(b));
            assert_eq!(res.is_ok(), ok, "count {count} budget {b}: {res:?}");
            if ok {
                assert_eq!(out, "before\nafter\n", "count {count} budget {b}");
            }
        }
        between
    };
    let (one, six) = (window(1), window(6));
    assert!(
        six >= one + 5,
        "refusals inside the extension: 1 entry {one}, 6 entries {six}"
    );
}

/// Refusal by the heap-byte limit during a multi-entry extension past capacity, at the exact limit and ±1: `B` is the
/// smallest limit at which the run succeeds; at `B` and `B + 1` it succeeds, at `B − 1` it is refused with
/// `HeapBytesExceeded` after `"before"` and before `"after"` (a growth of the extension is the refused admission: the
/// only allocation between the prints), with nothing alive after teardown. Every limit below `B` is a byte refusal.
#[test]
fn an_extension_refused_by_the_byte_limit_at_the_exact_limit() {
    let m = extend_between_prints(6);
    let bytes = |b: u64| {
        run_with(
            &m,
            &Limits {
                max_heap_bytes: b,
                ..Limits::default()
            },
        )
    };
    let mut ok_at = None;
    for b in 0..=65_536u64 {
        let (res, out) = bytes(b);
        if res.is_ok() {
            ok_at = Some(b);
            assert_eq!(out, "before\nafter\n");
            break;
        }
        assert!(
            matches!(res, Err(VmError::HeapBytesExceeded { max }) if max == b),
            "limit {b}: {res:?}"
        );
    }
    let b = ok_at.expect("succeeds within 64 KiB");
    let (res, out) = bytes(b - 1);
    assert!(
        matches!(res, Err(VmError::HeapBytesExceeded { .. })),
        "{res:?}"
    );
    assert_eq!(out, "before\n", "refused inside the extension");
    let (res, out) = bytes(b + 1);
    assert!(res.is_ok(), "{res:?}");
    assert_eq!(out, "before\nafter\n");
}

/// The object limit never refuses the extension itself: an insertion past capacity allocates no object. `O` is the
/// smallest object limit at which the 6-entry run succeeds; it succeeds at `O` and `O + 1`; `O` is the same as for the
/// same program extended with 1 entry (within capacity); every limit below `O` is an object refusal that does not
/// fall between the two prints.
#[test]
fn an_extension_past_capacity_never_needs_an_object() {
    let m = extend_between_prints(6);
    let objects = |n: u32| {
        run_with(
            &m,
            &Limits {
                max_objects: n,
                ..Limits::default()
            },
        )
    };
    let ok_at = (0..64u32)
        .find(|&n| objects(n).0.is_ok())
        .expect("succeeds within 64 objects");
    for n in [ok_at, ok_at + 1] {
        let (res, out) = objects(n);
        assert!(res.is_ok(), "{res:?}");
        assert_eq!(out, "before\nafter\n");
    }
    let one = extend_between_prints(1);
    let ok_one = (0..64u32)
        .find(|&n| {
            run_with(
                &one,
                &Limits {
                    max_objects: n,
                    ..Limits::default()
                },
            )
            .0
            .is_ok()
        })
        .expect("succeeds within 64 objects");
    assert_eq!(
        ok_at, ok_one,
        "the extra entries past capacity need no object"
    );
    for n in 0..ok_at {
        let (res, out) = objects(n);
        assert!(
            matches!(res, Err(VmError::ObjectLimitExceeded { max }) if max == n),
            "limit {n}: {res:?}"
        );
        assert_ne!(
            out, "before\n",
            "limit {n}: no object refusal inside the extension"
        );
    }
}

/// Partial effects of a multi-entry extension: the entries are applied in order, each one an independent insertion,
/// with no rollback. A cleanup closure registered before the extension captures the map (a shared reference) and
/// prints it; the map (`Map<Str, Int>`, admitted for 1 entry) is extended by one instruction with 3 entries whose
/// keys need increasing key work. Swept over every key-work limit up to success: the run either succeeds (the cleanup,
/// run on the normal path, prints all 3 entries) or fails at the extension with the controlled panic
/// `KeyWorkLimitExceeded`, and the cleanup — run by the unwinding — prints exactly the entries committed before the
/// refused one, a prefix of the 3 in insertion order (the refused entry changed nothing). Prefixes of 0, 1 and 2
/// entries are all observed, the prefix never shrinks as the limit grows, and plain and metered agree.
#[test]
fn a_failed_entry_leaves_the_earlier_entries_of_the_extension_committed() {
    let keys = [
        "k".repeat(8),
        format!("{}a", "k".repeat(200)),
        format!("{}b", "k".repeat(200)),
    ];
    let mut f = FunctionChunk::new("show", 0);
    f.kind = pura_bytecode::FunctionKind::ClosureBody;
    f.ret_ty = TypeExpr::Prim(PrimTy::Unit);
    f.num_registers = 2;
    f.captures = vec![pura_bytecode::CaptureSlot {
        kind: pura_bytecode::CaptureKind::Value,
        ty: coll_ty(CollCtor::Map, &[PrimTy::Str, PrimTy::Int]),
    }];
    f.code = vec![
        Instr::GetCapture { dst: r(0), idx: 0 },
        print(0, 1, 1),
        Instr::Return { src: None },
    ];
    // Constants: 0..=2 the keys, 3..=5 Int 1..=3.
    let mut code = vec![
        new(0, MAP_STR_INT, 1),
        Instr::CleanupPushClosure {
            func: FuncIdx(1),
            targs: vec![],
            caps: vec![r(0)],
        },
    ];
    for i in 0..3u32 {
        code.push(load(1 + 2 * i, i));
        code.push(load(2 + 2 * i, 3 + i));
    }
    let ext_pc = code.len() as u32;
    code.extend([
        extend(0, 1, 3),
        Instr::CleanupRun {
            dst: r(8),
            ctx: None,
        },
        ret(),
    ]);
    let mut consts: Vec<Const> = keys.iter().map(|k| Const::Str(k.clone())).collect();
    consts.extend((1..=3).map(Const::Int));
    let m = module(vec![main_fn(10, code), f], consts);
    let entries: Vec<String> = keys
        .iter()
        .zip(1..)
        .map(|(k, v)| format!("\"{k}\": {v}"))
        .collect();
    let prefix = |n: usize| format!("[{}]\n", entries[..n].join(", "));
    let empty = "[:]\n".to_string();
    let mut seen = [false; 4];
    let mut last = 0usize;
    let mut kw = 0u64;
    loop {
        let limits = |steps| Limits {
            max_key_work: kw,
            steps,
            ..Limits::default()
        };
        let (res, out) = run_with(&m, &limits(crate::limits::StepPolicy::Ordinary));
        let (res_m, out_m) = run_with(&m, &limits(metered(1 << 20).steps));
        assert_eq!(
            format!("{res:?} {out}"),
            format!("{res_m:?} {out_m}"),
            "kw {kw}"
        );
        let n = match &res {
            Ok(_) => 3,
            Err(e) => {
                assert_eq!(
                    e,
                    &VmError::KeyWorkLimitExceeded {
                        func: 0,
                        pc: ext_pc,
                        max: kw
                    },
                    "kw {kw}"
                );
                assert_eq!(e.class(), crate::error::TerminationClass::ControlledPanic);
                (0..3)
                    .find(|&n| out == if n == 0 { empty.clone() } else { prefix(n) })
                    .unwrap_or_else(|| panic!("kw {kw}: not a strict prefix: {out:?}"))
            }
        };
        if n == 3 {
            assert_eq!(out, prefix(3));
        }
        assert!(
            n >= last,
            "kw {kw}: the committed prefix shrank ({last} → {n})"
        );
        last = n;
        seen[n] = true;
        if n == 3 {
            break;
        }
        kw += 1;
        assert!(kw < 4096, "succeeds within 4096 key-work units");
    }
    assert_eq!(
        seen, [true; 4],
        "prefixes 0, 1, 2 and the full map all observed"
    );
}

#[path = "v8_extend_iteration_tests.rs"]
mod extend_iteration;
