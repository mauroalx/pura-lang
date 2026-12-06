//! Plain function values at run time (format v5): `MakeFunc`, `CallIndirect` and `LoadSelf`; the call-boundary
//! check against the signature identity; value identity and its exact equality cost; exact step and
//! resolution accounting; and indirect recursion on the VM's own frame stack.

use std::io::Write;

use pura_bytecode::{
    verify, BytecodeModule, CapabilityBits, CodeOffset, Const, ConstIdx, FuncIdx, FunctionChunk,
    Instr, NativeIdx, PrimTy, Reg, TypeExpr, ValTy,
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
    // main: r0 := answer::<Int>; r1 := r0(); return r1. Steps, as the runtime charge table specifies: MakeFunc
    // 1 + 1 type argument + the L13 resolution of that type argument (`Int`: 1 unit) = 3 — the signature identity
    // `Sig(answer, [Int])` was computed by verification for this site and is only looked up, never re-resolved;
    // CallIndirect 1 + argc 0 + the 1-entry environment = 2; answer: LoadConst 1, Return 1 + its generic
    // return-type resolution 1 = 3; main's Return 1 — 9.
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
        exec_with(&m, 0, &[], &steps(9)).0,
        Ok(Value::Int(42))
    ));
    assert_eq!(
        exec_with(&m, 0, &[], &steps(8)).0.unwrap_err(),
        VmError::StepBudgetExceeded { max: 8 }
    );
    // The `MakeFunc` site is one resolution site of 1 unit (L13): its type argument only.
    let l13 = |n: u64| Limits {
        max_resolve_work: n,
        ..Limits::default()
    };
    assert!(matches!(
        exec_with(&m, 0, &[], &l13(1)).0,
        Ok(Value::Int(42))
    ));
    assert_eq!(
        exec_with(&m, 0, &[], &l13(0)).0.unwrap_err(),
        VmError::ResolveLimitExceeded {
            func: 0,
            pc: 0,
            max: 0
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

/// `wide<T>(x₁: T, …, x_p: T) -> T { return x₁ }`; `main` makes `wide::<Int>` `k` times, then returns `Unit`.
fn repeated_make_func(p: usize, k: usize) -> BytecodeModule {
    let wide = generic(
        func(
            "wide",
            (0..p).map(|_| TypeExpr::Param(0)).collect(),
            TypeExpr::Param(0),
            p as u32,
            vec![ret(0)],
        ),
        1,
    );
    let mut code: Vec<Instr> = (0..k).map(|_| make_func(0, 1, vec![int()])).collect();
    code.push(Instr::Return { src: None });
    module(vec![func("main", vec![], unit(), 1, code), wide], vec![])
}

#[test]
fn make_func_charges_exactly_its_type_arguments_whatever_the_signature_size() {
    // Each execution of `MakeFunc wide::<Int>` costs 1 + 1 type argument + 1 L13 unit (`Int`) = 3 steps,
    // independent of the target's 200-parameter signature (its identity was computed by verification for the
    // site). 50 executions + main's Return = 151 steps, exactly; the same as for a 1-parameter target.
    for p in [1usize, 200] {
        let m = repeated_make_func(p, 50);
        assert!(
            exec_with(&m, 0, &[], &steps(151)).0.is_ok(),
            "p = {p}: 151 steps suffice"
        );
        assert_eq!(
            exec_with(&m, 0, &[], &steps(150)).0.unwrap_err(),
            VmError::StepBudgetExceeded { max: 150 },
            "p = {p}"
        );
    }
    // The values made at the site carry the signature identity verification recorded for it, so they compare
    // equal and have the function type of `wide` under `Int`.
    let m = repeated_make_func(200, 2);
    let host = NativeHost::with_print();
    let reg = host.registry();
    let v = verify(&m, &reg).unwrap();
    let sig = v
        .make_func_sig(FuncIdx(0), 0)
        .expect("recorded for the site");
    assert_eq!(v.make_func_sig(FuncIdx(0), 1), Some(sig));
    let (ps, r) = v.func_type(sig).expect("a function type");
    assert_eq!((ps.len(), r), (200, ValTy::Int));
    assert!(ps.iter().all(|t| *t == ValTy::Int));
}

#[test]
fn call_indirect_charges_its_argument_window_and_environment_copy_exactly() {
    // CallIndirect costs 1 + argc + n_targs: the argument window as Call, plus the closed type environment copied
    // into the new frame; no type resolution is charged (none is performed).
    //
    // Non-generic value, argc 2: main { r0 := add2; r1 := 5; r2 := 6; r1 := r0(r1, r2); return r1 }.
    // MakeFunc 1 (+0 type arguments) + LoadConst 1 + LoadConst 1 + CallIndirect (1 + 2 + 0) + add2's Return 1 +
    // main's Return 1 = 8.
    let add2 = func("add2", vec![int(), int()], int(), 2, vec![ret(0)]);
    let m = module(
        vec![
            func(
                "main",
                vec![],
                int(),
                3,
                vec![
                    make_func(0, 1, vec![]),
                    load(1, 0),
                    load(2, 1),
                    call_ind(1, 2, 0),
                    ret(1),
                ],
            ),
            add2,
        ],
        vec![Const::Int(5), Const::Int(6)],
    );
    assert!(matches!(
        exec_with(&m, 0, &[], &steps(8)).0,
        Ok(Value::Int(5))
    ));
    assert_eq!(
        exec_with(&m, 0, &[], &steps(7)).0.unwrap_err(),
        VmError::StepBudgetExceeded { max: 7 }
    );
    // Generic value with two closed type arguments, argc 2: main { r0 := pair::<Int, Bool>; r1 := 5; r2 := true;
    // r1 := r0(r1, r2); return r1 }, pair<A, B>(x: A, y: B) -> A { return x }.
    // MakeFunc (1 + 2 type arguments + L13 resolution of `Int` 1 and `Bool` 1) = 5; LoadConst 1 + LoadConst 1;
    // CallIndirect (1 + argc 2 + n_targs 2) = 5; pair's Return 1 + its generic return-type resolution 1 = 2;
    // main's Return 1 — 15.
    let pair = generic(
        func(
            "pair",
            vec![TypeExpr::Param(0), TypeExpr::Param(1)],
            TypeExpr::Param(0),
            2,
            vec![ret(0)],
        ),
        2,
    );
    let g = module(
        vec![
            func(
                "main",
                vec![],
                int(),
                3,
                vec![
                    make_func(0, 1, vec![int(), boolean()]),
                    load(1, 0),
                    load(2, 1),
                    call_ind(1, 2, 0),
                    ret(1),
                ],
            ),
            pair,
        ],
        vec![Const::Int(5), Const::Bool(true)],
    );
    assert!(matches!(
        exec_with(&g, 0, &[], &steps(15)).0,
        Ok(Value::Int(5))
    ));
    assert_eq!(
        exec_with(&g, 0, &[], &steps(14)).0.unwrap_err(),
        VmError::StepBudgetExceeded { max: 14 }
    );
}

#[test]
fn call_indirect_charges_its_arguments_before_allocating_the_callee_frame() {
    // The callee needs 3 registers but the run allows frames of 2, so creating its frame would fail. With a step
    // budget that covers the call's base step but not its argument, the budget is exceeded first: the charge
    // precedes the callee's frame. main { r0 := f; r1 := 5; r1 := r0(r1); return r1 }: MakeFunc 1 + LoadConst 1 +
    // CallIndirect base 1 = 3 steps, then its argument 1.
    let f = func("f", vec![int()], int(), 3, vec![ret(0)]);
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
            f,
        ],
        vec![Const::Int(5)],
    );
    let limits = |max_steps: u64| Limits {
        max_steps,
        max_frame_registers: 2,
        ..Limits::default()
    };
    assert_eq!(
        exec_with(&m, 0, &[], &limits(3)).0.unwrap_err(),
        VmError::StepBudgetExceeded { max: 3 }
    );
    // With the argument paid for, the frame limit is what fails.
    assert!(matches!(
        exec_with(&m, 0, &[], &limits(4)).0.unwrap_err(),
        VmError::FrameTooLarge {
            requested: 3,
            max: 2,
            ..
        }
    ));
}
