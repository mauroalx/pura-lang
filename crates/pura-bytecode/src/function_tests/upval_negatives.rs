//! Format v9 open upvalues: positive controls and discriminating negative tests for the verifier rules of `UpvalOpen`,
//! `UpvalClose`, `GetUpval` and `SetUpval` — the opened register's element type (at the open and at every later write),
//! a single element type per register, the call-window rule for open-capable registers, closing only an open-capable
//! register, upvalue access only inside a closure body and only through a cell slot, the stored value's type, cell
//! confinement and function-freedom. Every case is checked on the directly constructed module and on its encode/decode
//! round trip, and must fail with its specific error (each negative differs from a passing control in one instruction).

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

/// `UpvalOpen dst <- src` with element type `Int` (entry 0 of the function's own table, as the compiler emits it).
fn open(dst: u32, src: u32) -> Instr {
    Instr::UpvalOpen {
        dst: Reg(dst),
        src: Reg(src),
        ty: TypeRef::Open(0),
    }
}

fn make_closure(dst: u32, func: u32, caps: Vec<u32>) -> Instr {
    Instr::MakeClosure {
        dst: Reg(dst),
        func: FuncIdx(func),
        targs: vec![],
        caps: caps.into_iter().map(Reg).collect(),
    }
}

fn cell_slot() -> CaptureSlot {
    CaptureSlot {
        kind: CaptureKind::Cell,
        ty: int(),
    }
}

/// consts: 0 = `Int 1`, 1 = `Bool true`.
fn upval_module(funcs: Vec<FunctionChunk>) -> BytecodeModule {
    let mut m = module(vec![], vec![], funcs);
    m.consts.intern(Const::Int(1));
    m.consts.intern(Const::Bool(true));
    m
}

/// `main` (function 0): `r0 := 1; r1 := upval(r0); r2 := closure(body, [r1]); <extra>; close r0; return`, with its
/// own type table `[Int]` and `regs` registers.
fn main_with(extra: Vec<Instr>, regs: u32) -> FunctionChunk {
    let mut code = vec![load(0, 0), open(1, 0), make_closure(2, 1, vec![1])];
    code.extend(extra);
    code.push(Instr::UpvalClose { reg: Reg(0) });
    code.push(ret_unit());
    let mut f = plain("main", vec![], unit(), regs, code);
    f.type_exprs = vec![int()];
    f
}

/// The closure body (function 1): one `Int` cell slot; `code` then `return`.
fn body_with(code: Vec<Instr>, regs: u32) -> FunctionChunk {
    let mut f = closure_body(vec![cell_slot()]);
    f.num_registers = regs;
    f.code = code;
    f.code.push(ret_unit());
    f
}

/// The reading-and-writing body: `r0 := upval[0]; r0 := r0 + r0; upval[0] := r0`.
fn rw_body() -> FunctionChunk {
    body_with(
        vec![
            Instr::GetUpval {
                dst: Reg(0),
                idx: 0,
            },
            Instr::IntArith {
                op: NumBinOp::Add,
                dst: Reg(0),
                a: Reg(0),
                b: Reg(0),
            },
            Instr::SetUpval {
                idx: 0,
                src: Reg(0),
            },
        ],
        1,
    )
}

fn contract(pc: u32, reg: u32, what: &'static str) -> Result<(), VerifyError> {
    Err(VerifyError::UpvalContract {
        func: 0,
        pc,
        reg,
        what,
    })
}

// ---- positive controls ----------------------------------------------------------------------------------------------

#[test]
fn the_open_upvalue_forms_verify_and_round_trip() {
    // The control every negative below differs from in one instruction: the declaring function writes the opened
    // register with its element type after the open (`r0 := r0 + r0`), calls the closure through a window above it,
    // and closes it; the body reads and writes the upvalue.
    let main = main_with(
        vec![
            Instr::IntArith {
                op: NumBinOp::Add,
                dst: Reg(0),
                a: Reg(0),
                b: Reg(0),
            },
            call_ind(3, 0, 2),
        ],
        4,
    );
    let m = upval_module(vec![main, rw_body()]);
    assert_eq!(both(&m), Ok(()));
    let bytes = encode(&m).expect("encodes");
    let back = decode(&bytes).expect("decodes");
    assert_eq!(back.functions[0].code, m.functions[0].code);
    assert_eq!(back.functions[1].code, m.functions[1].code);
    assert_eq!(encode(&back).expect("re-encodes"), bytes);
}

#[test]
fn an_open_register_below_a_native_call_window_is_admitted() {
    // A native call's window is only duplicated or lent to a leaf native (no program code runs): the rule concerns
    // only the windows of `Call` and `CallIndirect`. `print(r0)` with its window at r0 itself is admitted.
    let main = main_with(
        vec![Instr::CallNative {
            native: NativeIdx(0),
            base: Reg(0),
            argc: 1,
            dst: Reg(3),
        }],
        4,
    );
    assert_eq!(both(&upval_module(vec![main, rw_body()])), Ok(()));
}

// ---- the declaring function -----------------------------------------------------------------------------------------

#[test]
fn opening_an_uninitialized_register_is_rejected() {
    // r3 is opened (and closed) but never written.
    let mut main = main_with(vec![], 4);
    main.code[1] = open(1, 3);
    let n = main.code.len();
    main.code[n - 2] = Instr::UpvalClose { reg: Reg(3) };
    assert_eq!(
        both(&upval_module(vec![main, rw_body()])),
        Err(VerifyError::UseOfUninitializedRegister {
            func: 0,
            pc: 1,
            reg: 3
        })
    );
}

/// `g(p: <param>)` (function 2): opens its parameter r0 as an `Int` upvalue, makes the closure, closes, returns.
fn opens_param(param: TypeExpr) -> FunctionChunk {
    let mut g = plain(
        "g",
        vec![param],
        unit(),
        3,
        vec![
            open(1, 0),
            make_closure(2, 1, vec![1]),
            Instr::UpvalClose { reg: Reg(0) },
            ret_unit(),
        ],
    );
    g.type_exprs = vec![int()];
    g
}

#[test]
fn opening_a_register_of_another_type_than_the_element_type_is_rejected() {
    // A parameter is never written by the body, so only the open's own source check can reject it: a `Bool`
    // parameter opened as an `Int` upvalue. The control opens an `Int` parameter.
    let main = || main_with(vec![], 4);
    assert_eq!(
        both(&upval_module(vec![main(), rw_body(), opens_param(int())])),
        Ok(())
    );
    assert_eq!(
        both(&upval_module(vec![
            main(),
            rw_body(),
            opens_param(boolean())
        ])),
        Err(VerifyError::TypeMismatch {
            func: 2,
            pc: 0,
            expected: "Int",
            found: "Bool",
        })
    );
}

/// `r0 := List<Int>[]; r6 := true; r7 := upval(r6: Bool); for x in r0 (state r3..r5) { <dst> := x }; close r6`.
fn iterates_into(dst: u32) -> BytecodeModule {
    let mut m = upval_module(vec![]);
    m.closed = vec![ClosedEntry::Coll(CollEntry {
        ctor: CollCtor::List,
        args: vec![ClosedArg::Prim(PrimTy::Int)],
    })];
    let mut g = plain(
        "g",
        vec![],
        unit(),
        8,
        vec![
            Instr::CollNew {
                dst: Reg(0),
                ty: TypeRef::Instance(0),
                reserve: 0,
            },
            load(6, 1),
            Instr::UpvalOpen {
                dst: Reg(7),
                src: Reg(6),
                ty: TypeRef::Open(0),
            },
            Instr::IterInit {
                state: Reg(3),
                coll: Reg(0),
                mode: IterMode::Elements,
            },
            Instr::IterNext {
                state: Reg(3),
                dst: Reg(dst),
                dst2: None,
                exit: CodeOffset(6),
            },
            Instr::Jump {
                target: CodeOffset(4),
            },
            Instr::UpvalClose { reg: Reg(6) },
            ret_unit(),
        ],
    );
    g.type_exprs = vec![boolean()];
    m.functions = vec![g];
    m
}

#[test]
fn an_iteration_edge_write_into_an_open_capable_register_is_rejected() {
    // An `IterNext` writes its destination on its fall-through edge only (not through the instruction's own write):
    // that edge write is checked like every other. The yielded `Int` into the `Bool` open-capable r6 is rejected; the
    // control yields into r2.
    assert_eq!(both(&iterates_into(2)), Ok(()));
    assert_eq!(
        both(&iterates_into(6)),
        contract(
            4,
            6,
            "written with a value of another type than its element type"
        )
    );
}

#[test]
fn writing_an_open_capable_register_with_another_type_is_rejected() {
    // After the open, a closure may read r0 through the upvalue as an Int at any time: a Bool write is rejected (the
    // control writes an Int at the same pc).
    let main = main_with(vec![load(0, 1)], 4);
    assert_eq!(
        both(&upval_module(vec![main, rw_body()])),
        contract(
            3,
            0,
            "written with a value of another type than its element type"
        )
    );
}

#[test]
fn writing_an_open_capable_register_before_its_open_with_another_type_is_rejected() {
    // The rule is per register, not per program point: a loop could reach an earlier write while the upvalue is open.
    let mut main = main_with(vec![], 4);
    main.code.insert(0, load(0, 1));
    assert_eq!(
        both(&upval_module(vec![main, rw_body()])),
        contract(
            0,
            0,
            "written with a value of another type than its element type"
        )
    );
}

#[test]
fn a_register_opened_with_two_element_types_is_rejected() {
    let mut main = main_with(
        vec![Instr::UpvalOpen {
            dst: Reg(3),
            src: Reg(0),
            ty: TypeRef::Open(1),
        }],
        4,
    );
    main.type_exprs.push(boolean());
    assert_eq!(
        both(&upval_module(vec![main, rw_body()])),
        contract(3, 0, "opened with two element types")
    );
}

#[test]
fn an_open_capable_register_at_or_above_a_call_window_base_is_rejected() {
    // The callee's window would start at r0 and overwrite the variable an upvalue designates. The control calls at r3.
    // A window that starts below the variable and whose result lands elsewhere (r1): only the window rule sees that
    // the callee's registers cover r2. `r2 := 1; r1 := upval(r2); r0 := closure; r1 := r0() (window r1..); close r2`.
    let mut below = plain(
        "main",
        vec![],
        unit(),
        4,
        vec![
            load(2, 0),
            open(1, 2),
            make_closure(0, 1, vec![1]),
            call_ind(1, 0, 0),
            Instr::UpvalClose { reg: Reg(2) },
            ret_unit(),
        ],
    );
    below.type_exprs = vec![int()];
    assert_eq!(
        both(&upval_module(vec![below, rw_body()])),
        contract(1, 2, "at or above a call's argument window base")
    );
    {
        let base = 0;
        let main = main_with(vec![call_ind(base, 0, 2)], 4);
        assert_eq!(
            both(&upval_module(vec![main, rw_body()])),
            contract(1, 0, "at or above a call's argument window base")
        );
    }
    // The same for a direct call (function 2, `k() -> Int`), even when it is unreachable.
    let k = plain("k", vec![], int(), 1, vec![load(0, 0), ret(0)]);
    let mut main = main_with(vec![], 4);
    let end = main.code.len() as u32;
    main.code.push(Instr::Call {
        func: FuncIdx(2),
        base: Reg(0),
        argc: 0,
        dst: Reg(0),
        targs: vec![],
    });
    main.code.push(Instr::Jump {
        target: CodeOffset(end),
    });
    assert_eq!(
        both(&upval_module(vec![main, rw_body(), k])),
        contract(1, 0, "at or above a call's argument window base")
    );
}

#[test]
fn closing_a_register_that_is_never_opened_is_rejected() {
    // In a function that opens another register...
    let mut main = main_with(vec![], 4);
    let n = main.code.len();
    main.code[n - 2] = Instr::UpvalClose { reg: Reg(3) };
    assert_eq!(
        both(&upval_module(vec![main, rw_body()])),
        contract(n as u32 - 2, 3, "closed but never opened")
    );
    // ...and in a function that opens none.
    let lone = plain(
        "main",
        vec![],
        unit(),
        1,
        vec![load(0, 0), Instr::UpvalClose { reg: Reg(0) }, ret_unit()],
    );
    assert_eq!(
        both(&upval_module(vec![lone])),
        contract(1, 0, "closed but never opened")
    );
}

#[test]
fn an_upvalue_is_a_cell_never_a_value() {
    // `r3 := r1 + r1` reads the upvalue register as a value.
    let main = main_with(
        vec![Instr::IntArith {
            op: NumBinOp::Add,
            dst: Reg(3),
            a: Reg(1),
            b: Reg(1),
        }],
        4,
    );
    assert_eq!(
        both(&upval_module(vec![main, rw_body()])),
        Err(VerifyError::CellMisuse { func: 0, pc: 3 })
    );
}

#[test]
fn an_upvalue_of_a_function_type_is_rejected() {
    // A cell may hold only a function-free value (no reference cycle through the heap): the element type of an
    // upvalue is checked like `CellNew`'s. Closed entry 0 = `fn(Int) -> Int`, function 2 = `inc`.
    let mut m = upval_module(vec![]);
    m.closed = vec![ClosedEntry::Func(FuncTypeEntry {
        params: vec![ClosedArg::Prim(PrimTy::Int)],
        ret: ClosedArg::Prim(PrimTy::Int),
    })];
    let main = plain(
        "main",
        vec![],
        unit(),
        2,
        vec![
            make_func(0, 1, vec![]),
            Instr::UpvalOpen {
                dst: Reg(1),
                src: Reg(0),
                ty: TypeRef::Instance(0),
            },
            ret_unit(),
        ],
    );
    m.functions = vec![main, inc()];
    assert_eq!(
        both(&m),
        Err(VerifyError::CellNotFunctionFree { func: 0, pc: 1 })
    );
}

// ---- the closure body -----------------------------------------------------------------------------------------------

#[test]
fn an_upvalue_access_outside_a_closure_body_is_rejected() {
    for i in [
        Instr::GetUpval {
            dst: Reg(0),
            idx: 0,
        },
        Instr::SetUpval {
            idx: 0,
            src: Reg(0),
        },
    ] {
        let f = plain("main", vec![], unit(), 1, vec![load(0, 0), i, ret_unit()]);
        assert_eq!(
            both(&upval_module(vec![f])),
            Err(VerifyError::GetCaptureInvalid { func: 0, pc: 1 })
        );
    }
}

#[test]
fn an_upvalue_access_out_of_the_slot_range_is_rejected() {
    let mut body = rw_body();
    body.code[0] = Instr::GetUpval {
        dst: Reg(0),
        idx: 1,
    };
    assert_eq!(
        both(&upval_module(vec![main_with(vec![], 4), body])),
        Err(VerifyError::GetCaptureInvalid { func: 1, pc: 0 })
    );
}

#[test]
fn an_upvalue_access_through_a_value_slot_is_rejected() {
    // The slot holds a copied value, not a cell: no upvalue access may name it. Main passes an Int for it.
    let mut body = rw_body();
    body.captures = vec![CaptureSlot {
        kind: CaptureKind::Value,
        ty: int(),
    }];
    let mut main = main_with(vec![], 4);
    main.code[2] = make_closure(2, 1, vec![0]);
    assert_eq!(
        both(&upval_module(vec![main, body])),
        Err(VerifyError::CellMisuse { func: 1, pc: 0 })
    );
}

#[test]
fn storing_a_value_of_another_type_into_an_upvalue_is_rejected() {
    let body = body_with(
        vec![
            load(0, 1),
            Instr::SetUpval {
                idx: 0,
                src: Reg(0),
            },
        ],
        1,
    );
    assert_eq!(
        both(&upval_module(vec![main_with(vec![], 4), body])),
        Err(VerifyError::TypeMismatch {
            func: 1,
            pc: 1,
            expected: "Int",
            found: "Bool",
        })
    );
}

#[test]
fn storing_a_cell_into_an_upvalue_is_rejected() {
    // `r0 := cap[0]` is the cell itself: it may not become a cell's content.
    let body = body_with(
        vec![
            Instr::GetCapture {
                dst: Reg(0),
                idx: 0,
            },
            Instr::SetUpval {
                idx: 0,
                src: Reg(0),
            },
        ],
        1,
    );
    assert_eq!(
        both(&upval_module(vec![main_with(vec![], 4), body])),
        Err(VerifyError::CellMisuse { func: 1, pc: 1 })
    );
}

#[test]
fn storing_an_uninitialized_register_into_an_upvalue_is_rejected() {
    let body = body_with(
        vec![Instr::SetUpval {
            idx: 0,
            src: Reg(0),
        }],
        1,
    );
    assert_eq!(
        both(&upval_module(vec![main_with(vec![], 4), body])),
        Err(VerifyError::UseOfUninitializedRegister {
            func: 1,
            pc: 0,
            reg: 0
        })
    );
}

// ---- wire format ----------------------------------------------------------------------------------------------------

#[test]
fn the_upvalue_opcodes_reject_truncation_and_an_out_of_range_element_type() {
    let m = upval_module(vec![main_with(vec![], 4), rw_body()]);
    let bytes = encode(&m).expect("encodes");
    // Truncating anywhere inside the code is a controlled decode error.
    for cut in (bytes.len() - 24)..bytes.len() {
        assert!(decode(&bytes[..cut]).is_err(), "cut at {cut}");
    }
    // An element type naming an entry past the function's own table.
    let mut bad = m.clone();
    bad.functions[0].code[1] = Instr::UpvalOpen {
        dst: Reg(1),
        src: Reg(0),
        ty: TypeRef::Open(5),
    };
    let e = decode(&encode(&bad).expect("encodes")).unwrap_err();
    assert!(matches!(e, DecodeError::IndexOutOfRange { .. }), "{e:?}");
}
