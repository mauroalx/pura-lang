//! Discriminating negative tests for cells on the paths compiled code uses: closed-table element types (function
//! types, instances with function-containing arguments, nested function-containing composites), joins of cells of
//! different element types, cell-slot operands of another element type, and each ordinary value read of a cell. Every
//! case is checked on the directly constructed module and on the same module after an encode/decode round trip, and must
//! fail with its specific error.

use super::*;

/// The verdict of `m` and of its decoded copy, which must agree.
fn both(m: &BytecodeModule) -> Result<(), VerifyError> {
    let direct = run(m, &VerifyLimits::default()).0;
    let decoded = decode(&encode(m).expect("encodes")).expect("decodes");
    assert_eq!(
        run(&decoded, &VerifyLimits::default()).0,
        direct,
        "decoded verdict"
    );
    direct
}

fn load(dst: u32, k: u32) -> Instr {
    Instr::LoadConst {
        dst: Reg(dst),
        k: ConstIdx(k),
    }
}

/// defs: 0 = `Box<T> { v: T }`, 1 = `WithFn { f: fn() -> Int }`, 2 = `Outer { w: WithFn }`, 3 = `R { v: Int }`.
fn defs() -> Vec<TypeDef> {
    vec![
        TypeDef::Record {
            name: "Box".into(),
            params: vec![CapabilityBits::empty()],
            fields: vec![("v".into(), TypeExpr::Param(0))],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        },
        TypeDef::Record {
            name: "WithFn".into(),
            params: vec![],
            fields: vec![("f".into(), fty(vec![], int()))],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        },
        TypeDef::Record {
            name: "Outer".into(),
            params: vec![],
            fields: vec![("w".into(), app(1, vec![]))],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        },
        TypeDef::Record {
            name: "R".into(),
            params: vec![],
            fields: vec![("v".into(), int())],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        },
    ]
}

/// closed: 0 = `fn() -> Int`, 1 = `Box<fn() -> Int>`, 2 = `WithFn`, 3 = `Outer`, 4 = `Box<Int>`, 5 = `R`.
fn closed() -> Vec<ClosedEntry> {
    vec![
        ClosedEntry::Func(FuncTypeEntry {
            params: vec![],
            ret: ClosedArg::Prim(PrimTy::Int),
        }),
        ClosedEntry::Instance(InstanceEntry {
            base: 0,
            args: vec![ClosedArg::Ref(0)],
        }),
        ClosedEntry::Instance(InstanceEntry {
            base: 1,
            args: vec![],
        }),
        ClosedEntry::Instance(InstanceEntry {
            base: 2,
            args: vec![],
        }),
        ClosedEntry::Instance(InstanceEntry {
            base: 0,
            args: vec![ClosedArg::Prim(PrimTy::Int)],
        }),
        ClosedEntry::Instance(InstanceEntry {
            base: 3,
            args: vec![],
        }),
    ]
}

/// `k() -> Int { return 1 }`, function 1.
fn k_fn() -> FunctionChunk {
    plain("k", vec![], int(), 1, vec![load(0, 0), ret(0)])
}

fn cell_module(funcs: Vec<FunctionChunk>) -> BytecodeModule {
    let mut m = module(defs(), closed(), funcs);
    m.consts.intern(Const::Int(1));
    m.consts.intern(Const::Bool(true));
    m
}

fn cell_new(dst: u32, src: u32, ty: TypeRef) -> Instr {
    Instr::CellNew {
        dst: Reg(dst),
        src: Reg(src),
        ty,
    }
}

#[test]
fn a_closed_instance_with_a_function_argument_is_not_a_cell_element() {
    // r0 := k; r1 := Box<fn() -> Int> { v: r0 }; r2 := cell(r1) typed by the closed entry `Box<fn() -> Int>`.
    let main = plain(
        "main",
        vec![],
        unit(),
        4,
        vec![
            make_func(0, 1, vec![]),
            Instr::NewRecord {
                dst: Reg(1),
                ty: TypeRef::Instance(1),
                field_regs: vec![Reg(0)],
            },
            cell_new(2, 1, TypeRef::Instance(1)),
            ret_unit(),
        ],
    );
    assert_eq!(
        both(&cell_module(vec![main, k_fn()])),
        Err(VerifyError::CellNotFunctionFree { func: 0, pc: 2 })
    );
}

#[test]
fn a_closed_function_type_entry_is_not_a_cell_element() {
    let main = plain(
        "main",
        vec![],
        unit(),
        2,
        vec![
            make_func(0, 1, vec![]),
            cell_new(1, 0, TypeRef::Instance(0)),
            ret_unit(),
        ],
    );
    assert_eq!(
        both(&cell_module(vec![main, k_fn()])),
        Err(VerifyError::CellNotFunctionFree { func: 0, pc: 1 })
    );
}

#[test]
fn a_closed_nested_composite_with_a_function_is_not_a_cell_element() {
    // Outer { w: WithFn { f: k } } through the closed table; the function is reached through the base definitions.
    let main = plain(
        "main",
        vec![],
        unit(),
        4,
        vec![
            make_func(0, 1, vec![]),
            Instr::NewRecord {
                dst: Reg(1),
                ty: TypeRef::Instance(2),
                field_regs: vec![Reg(0)],
            },
            Instr::NewRecord {
                dst: Reg(2),
                ty: TypeRef::Instance(3),
                field_regs: vec![Reg(1)],
            },
            cell_new(3, 2, TypeRef::Instance(3)),
            ret_unit(),
        ],
    );
    assert_eq!(
        both(&cell_module(vec![main, k_fn()])),
        Err(VerifyError::CellNotFunctionFree { func: 0, pc: 3 })
    );
    // Control: a closed function-free instance (`Box<Int>`) is a valid cell element.
    let ok_main = plain(
        "main",
        vec![],
        unit(),
        3,
        vec![
            load(0, 0),
            Instr::NewRecord {
                dst: Reg(1),
                ty: TypeRef::Instance(4),
                field_regs: vec![Reg(0)],
            },
            cell_new(2, 1, TypeRef::Instance(4)),
            ret_unit(),
        ],
    );
    assert_eq!(both(&cell_module(vec![ok_main, k_fn()])), Ok(()));
}

/// r0 := 1; r1 := true; r2 := cell<Int>(r0); r3 := cell<Bool>(r1); r4 := r2 or r3 (a join); then `use_`.
fn two_cells_join(use_: Vec<Instr>) -> BytecodeModule {
    let mut code = vec![
        load(0, 0),
        load(1, 1),
        cell_new(2, 0, TypeRef::Open(0)),
        cell_new(3, 1, TypeRef::Open(1)),
        Instr::JumpIfFalse {
            cond: Reg(1),
            target: CodeOffset(7),
        },
        Instr::Move {
            dst: Reg(4),
            src: Reg(2),
        },
        Instr::Jump {
            target: CodeOffset(8),
        },
        Instr::Move {
            dst: Reg(4),
            src: Reg(3),
        },
    ];
    code.extend(use_);
    let mut main = plain("main", vec![], unit(), 6, code);
    main.type_exprs = vec![int(), boolean()];
    cell_module(vec![main, k_fn()])
}

#[test]
fn a_join_of_cells_of_different_element_types_cannot_be_used() {
    for use_ in [
        Instr::CellSet {
            cell: Reg(4),
            src: Reg(1),
        },
        Instr::CellGet {
            dst: Reg(5),
            cell: Reg(4),
        },
    ] {
        assert_eq!(
            both(&two_cells_join(vec![use_.clone(), ret_unit()])),
            Err(VerifyError::CellMisuse { func: 0, pc: 8 }),
            "{use_:?}"
        );
    }
    // Control: a join of two cells of the same element type is a cell of that type.
    let mut same = two_cells_join(vec![
        Instr::CellGet {
            dst: Reg(5),
            cell: Reg(4),
        },
        ret_unit(),
    ]);
    same.functions[0].type_exprs = vec![int(), int()];
    same.functions[0].code[1] = load(1, 1);
    same.functions[0].code[3] = cell_new(3, 0, TypeRef::Open(1));
    assert_eq!(both(&same), Ok(()));
}

#[test]
fn a_cell_slot_operand_must_be_a_cell_of_exactly_the_slot_type() {
    // A closure body with one `Int` cell slot, created with a `Bool` cell.
    let body = closure_body(vec![CaptureSlot {
        kind: CaptureKind::Cell,
        ty: int(),
    }]);
    let mut main = plain(
        "main",
        vec![],
        unit(),
        3,
        vec![
            load(0, 1),
            cell_new(1, 0, TypeRef::Open(0)),
            Instr::MakeClosure {
                dst: Reg(2),
                func: FuncIdx(2),
                targs: vec![],
                caps: vec![Reg(1)],
            },
            ret_unit(),
        ],
    );
    main.type_exprs = vec![boolean()];
    assert_eq!(
        both(&cell_module(vec![main, k_fn(), body])),
        Err(VerifyError::ClosureContract {
            func: 0,
            pc: 2,
            what: "capture operand type != capture slot type"
        })
    );
}

#[test]
fn each_remaining_value_read_of_a_cell_is_a_cell_misuse() {
    // main's r1 is an `R`-typed cell; each read below is rejected as a cell misuse at its own pc (3).
    let with = |i: Instr| {
        let main = plain(
            "main",
            vec![],
            unit(),
            4,
            vec![
                load(3, 0),
                Instr::NewRecord {
                    dst: Reg(0),
                    ty: TypeRef::Instance(5),
                    field_regs: vec![Reg(3)],
                },
                cell_new(1, 0, TypeRef::Instance(5)),
                i,
                ret_unit(),
            ],
        );
        cell_module(vec![main, k_fn()])
    };
    let cases: Vec<(&str, Instr)> = vec![
        (
            "get field",
            Instr::GetField {
                dst: Reg(2),
                src: Reg(1),
                field_idx: 0,
            },
        ),
        (
            "get tag",
            Instr::GetTag {
                dst: Reg(2),
                src: Reg(1),
            },
        ),
        (
            "get payload",
            Instr::GetPayload {
                dst: Reg(2),
                src: Reg(1),
                variant: 0,
                slot: 0,
            },
        ),
        (
            "match",
            Instr::MatchDispatch {
                scrutinee: Reg(1),
                arms: vec![],
                default: CodeOffset(4),
            },
        ),
        (
            "set field target",
            Instr::SetField {
                target: Reg(1),
                field_idx: 0,
                value: Reg(3),
            },
        ),
        (
            "branch",
            Instr::JumpIfFalse {
                cond: Reg(1),
                target: CodeOffset(4),
            },
        ),
        (
            "not",
            Instr::Not {
                dst: Reg(2),
                a: Reg(1),
            },
        ),
    ];
    for (what, i) in cases {
        assert_eq!(
            both(&with(i)),
            Err(VerifyError::CellMisuse { func: 0, pc: 3 }),
            "{what}"
        );
    }
}
