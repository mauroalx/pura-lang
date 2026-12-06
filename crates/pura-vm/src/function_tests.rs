//! Plain function values at run time (format v5): `MakeFunc`, `CallIndirect` and `LoadSelf`; the call-boundary
//! check against the signature identity; value identity and its exact equality cost; exact step and
//! resolution accounting; and indirect recursion on the VM's own frame stack.

use std::io::Write;

use pura_bytecode::{
    verify, BytecodeModule, CapabilityBits, CodeOffset, Const, ConstIdx, FuncIdx, FunctionChunk,
    Instr, NativeIdx, PrimTy, Reg, TypeExpr,
};

use crate::error::VmError;
use crate::exec::execute;
use crate::limits::Limits;
use crate::native::NativeHost;
use crate::value::Value;

fn int() -> TypeExpr {
    TypeExpr::Prim(PrimTy::Int)
}
fn boolean() -> TypeExpr {
    TypeExpr::Prim(PrimTy::Bool)
}
fn unit() -> TypeExpr {
    TypeExpr::Prim(PrimTy::Unit)
}

fn func(
    name: &str,
    params: Vec<TypeExpr>,
    ret: TypeExpr,
    regs: u32,
    code: Vec<Instr>,
) -> FunctionChunk {
    let mut f = FunctionChunk::new(name, params.len() as u16);
    f.params_ty = params;
    f.ret_ty = ret;
    f.num_registers = regs;
    f.code = code;
    f
}
fn generic(mut f: FunctionChunk, n: usize) -> FunctionChunk {
    f.generic_params = vec![CapabilityBits::empty(); n];
    f
}
fn ret(r: u32) -> Instr {
    Instr::Return { src: Some(Reg(r)) }
}
fn load(dst: u32, k: u32) -> Instr {
    Instr::LoadConst {
        dst: Reg(dst),
        k: ConstIdx(k),
    }
}
fn make_func(dst: u32, f: u32, targs: Vec<TypeExpr>) -> Instr {
    Instr::MakeFunc {
        dst: Reg(dst),
        func: FuncIdx(f),
        targs,
    }
}
fn call_ind(base: u32, argc: u16, callee: u32) -> Instr {
    Instr::CallIndirect {
        base: Reg(base),
        argc,
        callee: Reg(callee),
    }
}
fn value_eq(dst: u32, a: u32, b: u32) -> Instr {
    Instr::ValueEq {
        ne: false,
        dst: Reg(dst),
        a: Reg(a),
        b: Reg(b),
    }
}

fn module(funcs: Vec<FunctionChunk>, consts: Vec<Const>) -> BytecodeModule {
    let mut m = BytecodeModule::new();
    m.functions = funcs;
    for c in consts {
        m.consts.intern(c);
    }
    m
}

fn exec_with(
    m: &BytecodeModule,
    entry: u32,
    args: &[Value],
    limits: &Limits,
) -> (Result<Value, VmError>, String) {
    let host = NativeHost::with_print();
    let reg = host.registry();
    let v = verify(m, &reg).expect("the module verifies");
    let mut out: Vec<u8> = Vec::new();
    let r = execute(&v, &host, FuncIdx(entry), args, &mut out, limits);
    out.flush().ok();
    (r, String::from_utf8(out).expect("utf-8 output"))
}

fn exec(m: &BytecodeModule, entry: u32) -> Result<Value, VmError> {
    exec_with(m, entry, &[], &Limits::default()).0
}

fn steps(n: u64) -> Limits {
    Limits {
        max_steps: n,
        ..Limits::default()
    }
}

/// `inc(x: Int) -> Int { return x }`.
fn inc() -> FunctionChunk {
    func("inc", vec![int()], int(), 1, vec![ret(0)])
}

#[test]
fn make_func_and_call_indirect_run_with_exact_steps() {
    // main: r0 := inc; r1 := 5; r1 := r0(r1); return r1. Steps: MakeFunc 1 (+0 type arguments); LoadConst 1;
    // CallIndirect 1 + argc 1 (+0 environment); inc's Return 1; main's Return 1 — 6.
    let m = module(
        vec![
            func(
                "main",
                vec![],
                int(),
                2,
                vec![
                    make_func(0, 1, vec![]),
                    load(1, 0),
                    call_ind(1, 1, 0),
                    ret(1),
                ],
            ),
            inc(),
        ],
        vec![Const::Int(5)],
    );
    assert!(matches!(exec(&m, 0), Ok(Value::Int(5))));
    assert!(matches!(
        exec_with(&m, 0, &[], &steps(6)).0,
        Ok(Value::Int(5))
    ));
    assert_eq!(
        exec_with(&m, 0, &[], &steps(5)).0.unwrap_err(),
        VmError::StepBudgetExceeded { max: 5 }
    );
}

/// `answer<T>() -> Int { return 42 }`.
fn answer() -> FunctionChunk {
    generic(
        func("answer", vec![], int(), 1, vec![load(0, 0), ret(0)]),
        1,
    )
}

#[test]
fn generic_function_value_charges_its_type_arguments_and_resolution() {
    // main: r0 := answer::<Int>; r1 := r0(); return r1. Steps: MakeFunc 1 + 1 type argument + L13 units
    // (the type argument `Int` 1; the signature `fn() -> Int`: the function node 1, its return 1, the lookup
    // 1) = 6; CallIndirect 1 + argc 0 + the 1-entry environment = 2; answer: LoadConst 1, Return 1 + its
    // generic return-type resolution 1 = 3; main's Return 1 — 12.
    let m = module(
        vec![
            func(
                "main",
                vec![],
                int(),
                2,
                vec![make_func(0, 1, vec![int()]), call_ind(1, 0, 0), ret(1)],
            ),
            answer(),
        ],
        vec![Const::Int(42)],
    );
    assert!(matches!(exec(&m, 0), Ok(Value::Int(42))));
    assert!(matches!(
        exec_with(&m, 0, &[], &steps(12)).0,
        Ok(Value::Int(42))
    ));
    assert_eq!(
        exec_with(&m, 0, &[], &steps(11)).0.unwrap_err(),
        VmError::StepBudgetExceeded { max: 11 }
    );
    // The `MakeFunc` site is one resolution site of 4 units (L13).
    let l13 = |n: u64| Limits {
        max_resolve_work: n,
        ..Limits::default()
    };
    assert!(matches!(
        exec_with(&m, 0, &[], &l13(4)).0,
        Ok(Value::Int(42))
    ));
    assert_eq!(
        exec_with(&m, 0, &[], &l13(3)).0.unwrap_err(),
        VmError::ResolveLimitExceeded {
            func: 0,
            pc: 0,
            max: 3
        }
    );
}

#[test]
fn generic_function_value_runs_under_its_stored_type_arguments() {
    // ident<T>(x: T) -> T; main: r0 := ident::<Int>; r1 := 7; r1 := r0(r1); return r1.
    let ident = generic(
        func(
            "ident",
            vec![TypeExpr::Param(0)],
            TypeExpr::Param(0),
            1,
            vec![ret(0)],
        ),
        1,
    );
    let m = module(
        vec![
            func(
                "main",
                vec![],
                int(),
                2,
                vec![
                    make_func(0, 1, vec![int()]),
                    load(1, 0),
                    call_ind(1, 1, 0),
                    ret(1),
                ],
            ),
            ident,
        ],
        vec![Const::Int(7)],
    );
    assert!(matches!(exec(&m, 0), Ok(Value::Int(7))));
}

/// `phantom<T, U>() -> Int`; `main` compares `phantom::<a…>` with `phantom::<b…>`.
fn phantom_eq(a: Vec<TypeExpr>, b: Vec<TypeExpr>) -> BytecodeModule {
    let phantom = generic(
        func("phantom", vec![], int(), 1, vec![load(0, 0), ret(0)]),
        2,
    );
    module(
        vec![
            func(
                "main",
                vec![],
                boolean(),
                3,
                vec![
                    make_func(0, 1, a),
                    make_func(1, 1, b),
                    value_eq(2, 0, 1),
                    ret(2),
                ],
            ),
            phantom,
        ],
        vec![Const::Int(0)],
    )
}

#[test]
fn plain_function_value_identity_and_its_exact_equality_cost() {
    // Same declaration, same type arguments: equal. Same declaration and type, different type arguments
    // (both unused in the signature): unequal. Either comparison costs exactly 1 + n_targs = 3 equality-work
    // units: the pair visit plus one per type-argument comparison; no environment is traversed.
    let same = phantom_eq(vec![int(), boolean()], vec![int(), boolean()]);
    let diff = phantom_eq(
        vec![int(), boolean()],
        vec![int(), TypeExpr::Prim(PrimTy::Str)],
    );
    assert!(matches!(exec(&same, 0), Ok(Value::Bool(true))));
    assert!(matches!(exec(&diff, 0), Ok(Value::Bool(false))));
    let eq = |n: u64| Limits {
        max_eq_work: n,
        ..Limits::default()
    };
    for (m, expect) in [(&same, true), (&diff, false)] {
        assert!(matches!(exec_with(m, 0, &[], &eq(3)).0, Ok(Value::Bool(b)) if b == expect));
        assert_eq!(
            exec_with(m, 0, &[], &eq(2)).0.unwrap_err(),
            VmError::EqLimitExceeded { func: 0, pc: 2 }
        );
    }
    // A non-generic plain function value compares in exactly 1 unit.
    let m = module(
        vec![
            func(
                "main",
                vec![],
                boolean(),
                3,
                vec![
                    make_func(0, 1, vec![]),
                    make_func(1, 1, vec![]),
                    value_eq(2, 0, 1),
                    ret(2),
                ],
            ),
            inc(),
        ],
        vec![],
    );
    assert!(matches!(
        exec_with(&m, 0, &[], &eq(1)).0,
        Ok(Value::Bool(true))
    ));
    assert_eq!(
        exec_with(&m, 0, &[], &eq(0)).0.unwrap_err(),
        VmError::EqLimitExceeded { func: 0, pc: 2 }
    );
}

#[test]
fn load_self_yields_the_active_plain_function_value() {
    // f(x: Int) -> Bool { r1 := LoadSelf; r2 := MakeFunc f; return r1 == r2 }.
    let f = func(
        "f",
        vec![int()],
        boolean(),
        3,
        vec![
            Instr::LoadSelf { dst: Reg(1) },
            make_func(2, 1, vec![]),
            value_eq(1, 1, 2),
            ret(1),
        ],
    );
    let m = module(
        vec![
            func("main", vec![], unit(), 1, vec![Instr::Return { src: None }]),
            f,
        ],
        vec![],
    );
    assert!(matches!(
        exec_with(&m, 1, &[Value::Int(1)], &Limits::default()).0,
        Ok(Value::Bool(true))
    ));
}

#[test]
fn indirect_call_checks_arguments_against_the_signature_at_run_time() {
    // r1 holds a Bool on one path and an Int on the other (a statically unknown join in a non-generic
    // function, left to the VM as an obligation); on the Bool path the call boundary rejects it.
    let m = module(
        vec![
            func(
                "main",
                vec![],
                unit(),
                4,
                vec![
                    make_func(0, 1, vec![]),
                    load(3, 0),
                    Instr::JumpIfFalse {
                        cond: Reg(3),
                        target: CodeOffset(5),
                    },
                    load(1, 0),
                    Instr::Jump {
                        target: CodeOffset(6),
                    },
                    load(1, 1),
                    call_ind(1, 1, 0),
                    Instr::Return { src: None },
                ],
            ),
            inc(),
        ],
        vec![Const::Bool(true), Const::Int(3)],
    );
    let host = NativeHost::with_print();
    let reg = host.registry();
    let v = verify(&m, &reg).expect("verifies with an obligation");
    assert!(!v.obligations().is_empty());
    assert_eq!(
        exec(&m, 0).unwrap_err(),
        VmError::ArgTypeMismatch {
            func: 0,
            pc: 6,
            arg: 0,
            expected: pura_bytecode::ValTy::Int,
            found: pura_bytecode::ValTy::Bool
        }
    );
}

#[test]
fn indirect_recursion_uses_vm_frames_and_is_depth_bounded() {
    // f(x: Int) -> Int { r1 := LoadSelf; r2 := x; r2 := r1(r2); return r2 } — unbounded indirect recursion
    // through the active callee is a controlled call-depth failure, on the VM's frame stack.
    let f = func(
        "f",
        vec![int()],
        int(),
        3,
        vec![
            Instr::LoadSelf { dst: Reg(1) },
            Instr::Move {
                dst: Reg(2),
                src: Reg(0),
            },
            call_ind(2, 1, 1),
            ret(2),
        ],
    );
    let m = module(
        vec![
            func("main", vec![], unit(), 1, vec![Instr::Return { src: None }]),
            f,
        ],
        vec![],
    );
    let l = Limits {
        max_call_depth: 64,
        ..Limits::default()
    };
    assert_eq!(
        exec_with(&m, 1, &[Value::Int(0)], &l).0.unwrap_err(),
        VmError::CallDepthExceeded { max: 64 }
    );
}

#[test]
fn a_function_value_prints_as_its_static_type() {
    let m = module(
        vec![
            func(
                "main",
                vec![],
                unit(),
                2,
                vec![
                    make_func(0, 1, vec![]),
                    Instr::CallNative {
                        native: NativeIdx(0),
                        base: Reg(0),
                        argc: 1,
                        dst: Reg(1),
                    },
                    Instr::Return { src: None },
                ],
            ),
            inc(),
        ],
        vec![],
    );
    let (r, out) = exec_with(&m, 0, &[], &Limits::default());
    assert!(r.is_ok());
    assert_eq!(out, "<fn(Int) -> Int>\n");
}
