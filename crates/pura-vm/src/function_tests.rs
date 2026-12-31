//! Plain function values at run time (format v5): `MakeFunc`, `CallIndirect` and `LoadSelf`; the call-boundary
//! check against the signature identity; value identity and its exact equality cost; exact step and
//! resolution accounting; and indirect recursion on the VM's own frame stack.

use std::io::Write;

use pura_bytecode::{
    verify, BytecodeModule, CapabilityBits, ClosedArg, CodeOffset, Const, ConstIdx, FuncIdx,
    FunctionChunk, Instr, NativeIdx, PrimTy, Reg, TypeExpr, ValTy,
};

use crate::error::VmError;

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
    let __imp1 = crate::test_imported(m, &reg);
    let v = verify(&__imp1, &reg).expect("the module verifies");
    let mut out: Vec<u8> = Vec::new();
    let r = crate::exec::execute_value(&v, &host, FuncIdx(entry), args, &mut out, limits);
    out.flush().ok();
    (r, String::from_utf8(out).expect("utf-8 output"))
}

fn exec(m: &BytecodeModule, entry: u32) -> Result<Value, VmError> {
    exec_with(m, entry, &[], &Limits::default()).0
}

fn steps(n: u64) -> Limits {
    Limits {
        steps: crate::StepPolicy::finite(n).expect("supported step budget"),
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
    let r = exec(&m, 0);
    assert!(matches!(r, Ok(Value::Int(42))), "{r:?}");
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
    let __imp2 = crate::test_imported(&m, &reg);
    let v = verify(&__imp2, &reg).expect("verifies with an obligation");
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
    // The values made at both sites carry the signature identity verification recorded for the executable instance
    // `wide::<Int>`, so they compare equal and have the function type of `wide` under `Int`.
    let m = repeated_make_func(200, 2);
    let host = NativeHost::with_print();
    let reg = host.registry();
    let __imp3 = crate::test_imported(&m, &reg);
    let v = verify(&__imp3, &reg).unwrap();
    let int_arg = [ClosedArg::Prim(PrimTy::Int)];
    let sig = v
        .instance_sig(FuncIdx(1), &int_arg)
        .expect("recorded for the instance");
    // No other instance of `wide` was made a value, so none has an identity.
    assert_eq!(
        v.instance_sig(FuncIdx(1), &[ClosedArg::Prim(PrimTy::Bool)]),
        None
    );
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
fn call_indirect_charges_its_arguments_before_admitting_the_callee_frame() {
    // The callee needs 3 registers and fits the frame limit (3), but the run allows 4 active registers in all, so
    // pushing its frame on top of `main`'s 2 would fail. With a step budget that covers the call's base step but not
    // its argument, the budget is exceeded first: the charge precedes the callee's frame. main { r0 := f; r1 := 5; r1 := r0(r1); return r1 }: MakeFunc 1 + LoadConst 1 +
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
        steps: crate::StepPolicy::finite(max_steps).expect("supported step budget"),
        max_frame_registers: 3,
        max_total_registers: 4,
        ..Limits::default()
    };
    assert_eq!(
        exec_with(&m, 0, &[], &limits(3)).0.unwrap_err(),
        VmError::StepBudgetExceeded { max: 3 }
    );
    // With the argument paid for, the register limit is what fails.
    assert_eq!(
        exec_with(&m, 0, &[], &limits(4)).0.unwrap_err(),
        VmError::TotalFrameRegistersExceeded { max: 4 }
    );
}

// ---- Closures (immutable captures) ----------------------------------------------------------------------------

/// A closure body with value capture slots of the given types.
fn closure(
    name: &str,
    params: Vec<TypeExpr>,
    ret: TypeExpr,
    regs: u32,
    caps: Vec<TypeExpr>,
    code: Vec<Instr>,
) -> FunctionChunk {
    let mut f = func(name, params, ret, regs, code);
    f.kind = pura_bytecode::FunctionKind::ClosureBody;
    f.captures = caps
        .into_iter()
        .map(|ty| pura_bytecode::CaptureSlot {
            kind: pura_bytecode::CaptureKind::Value,
            ty,
        })
        .collect();
    f
}
fn make_closure(dst: u32, f: u32, caps: Vec<u32>) -> Instr {
    Instr::MakeClosure {
        dst: Reg(dst),
        func: FuncIdx(f),
        targs: vec![],
        caps: caps.into_iter().map(Reg).collect(),
    }
}
fn get_cap(dst: u32, idx: u16) -> Instr {
    Instr::GetCapture { dst: Reg(dst), idx }
}
fn add(dst: u32, a: u32, b: u32) -> Instr {
    Instr::IntArith {
        op: pura_bytecode::NumBinOp::Add,
        dst: Reg(dst),
        a: Reg(a),
        b: Reg(b),
    }
}

#[test]
fn a_closure_reads_its_captured_value_and_its_argument() {
    // main { r0 := 40; r1 := closure[r0]; r2 := 2; r2 := r1(r2); return r2 }, body(y) { r1 := cap0; r1 := r1 + y }.
    let body = closure(
        "body",
        vec![int()],
        int(),
        2,
        vec![int()],
        vec![get_cap(1, 0), add(1, 1, 0), ret(1)],
    );
    let m = module(
        vec![
            func(
                "main",
                vec![],
                int(),
                3,
                vec![
                    load(0, 0),
                    make_closure(1, 1, vec![0]),
                    load(2, 1),
                    call_ind(2, 1, 1),
                    ret(2),
                ],
            ),
            body,
        ],
        vec![Const::Int(40), Const::Int(2)],
    );
    let r = exec(&m, 0);
    assert!(matches!(r, Ok(Value::Int(42))), "{r:?}");
}

#[test]
fn every_closure_evaluation_is_a_distinct_instance_even_without_captures() {
    // Two evaluations of the same zero-capture literal are unequal; a copy of one instance equals it; a plain
    // function value of the same type never equals a closure.
    let body = closure("body", vec![], int(), 1, vec![], vec![load(0, 0), ret(0)]);
    let plain = func("plain", vec![], int(), 1, vec![load(0, 0), ret(0)]);
    let main = |code: Vec<Instr>| func("main", vec![], boolean(), 4, code);
    let m = |code: Vec<Instr>| {
        module(
            vec![main(code), body.clone(), plain.clone()],
            vec![Const::Int(7)],
        )
    };
    let two = m(vec![
        make_closure(0, 1, vec![]),
        make_closure(1, 1, vec![]),
        value_eq(2, 0, 1),
        ret(2),
    ]);
    assert!(matches!(exec(&two, 0), Ok(Value::Bool(false))));
    let copy = m(vec![
        make_closure(0, 1, vec![]),
        Instr::Move {
            dst: Reg(1),
            src: Reg(0),
        },
        value_eq(2, 0, 1),
        ret(2),
    ]);
    assert!(matches!(exec(&copy, 0), Ok(Value::Bool(true))));
    let mixed = m(vec![
        make_closure(0, 1, vec![]),
        make_func(1, 2, vec![]),
        value_eq(2, 0, 1),
        ret(2),
    ]);
    assert!(matches!(exec(&mixed, 0), Ok(Value::Bool(false))));
}

#[test]
fn make_closure_charges_its_captures_before_allocating() {
    // MakeClosure costs 1 + n_caps (+ n_targs, 0 here). main { r0 := 1; r1 := 2; r2 := 3; r3 := closure[r0, r1, r2];
    // return r0 }: 3 LoadConst + MakeClosure (1 + 3) + Return 1 = 8.
    let body = closure(
        "body",
        vec![],
        int(),
        1,
        vec![int(); 3],
        vec![get_cap(0, 0), ret(0)],
    );
    let m = module(
        vec![
            func(
                "main",
                vec![],
                int(),
                4,
                vec![
                    load(0, 0),
                    load(1, 1),
                    load(2, 2),
                    make_closure(3, 1, vec![0, 1, 2]),
                    ret(0),
                ],
            ),
            body,
        ],
        vec![Const::Int(1), Const::Int(2), Const::Int(3)],
    );
    assert!(matches!(
        exec_with(&m, 0, &[], &steps(8)).0,
        Ok(Value::Int(1))
    ));
    assert_eq!(
        exec_with(&m, 0, &[], &steps(7)).0.unwrap_err(),
        VmError::StepBudgetExceeded { max: 7 }
    );
}

#[test]
fn load_self_in_a_closure_recurses_through_the_instance_and_leaves_no_heap_edge() {
    // countdown(n) -> Int { if n == 0 { return 0 } ; me := self ; return me(n - 1) + 1 } — `LoadSelf` yields a callable
    // value of the body's own type that runs the same body. Then the instance, returned to the test after the
    // calls, is held only by that returned value: neither `LoadSelf` nor the frames left a reference to it, and
    // dropping it reclaims it.
    let body = closure(
        "countdown",
        vec![int()],
        int(),
        4,
        vec![],
        vec![
            load(1, 0), // 0: r1 := 0
            Instr::IntCmp {
                op: pura_bytecode::CmpOp::Eq,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            }, // 1: r2 := n == 0
            Instr::JumpIfFalse {
                cond: Reg(2),
                target: CodeOffset(4),
            }, // 2
            ret(1),     // 3: return 0
            Instr::LoadSelf { dst: Reg(3) }, // 4: r3 := self
            load(2, 1), // 5: r2 := 1
            Instr::IntArith {
                op: pura_bytecode::NumBinOp::Sub,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(2),
            }, // 6: r2 := n - 1
            call_ind(2, 1, 3), // 7: r2 := self(n - 1)
            load(1, 1), // 8
            add(2, 2, 1), // 9: r2 := r2 + 1
            ret(2),     // 10
        ],
    );
    let fty = TypeExpr::Func {
        params: vec![int()],
        ret: Box::new(int()),
    };
    // entry() -> fn(Int) -> Int { r0 := countdown; r1 := 5; r1 := r0(r1); return r0 }
    let entry = func(
        "entry",
        vec![],
        fty,
        2,
        vec![
            make_closure(0, 1, vec![]),
            load(1, 2),
            call_ind(1, 1, 0),
            ret(0),
        ],
    );
    let m = module(
        vec![entry, body],
        vec![Const::Int(0), Const::Int(1), Const::Int(5)],
    );
    // The returned closure instance: its only owner is the result (no self edge, no frame left holding it), and the
    // run's teardown reclaims it.
    crate::exec::test_hooks::on_result(|v, st| {
        let Value::Obj(h) = v else {
            panic!("a closure instance")
        };
        assert!(
            v.callee(&st.heap).is_some_and(|c| c.closure),
            "a closure instance"
        );
        assert_eq!(st.heap.rc(h), Ok(1), "the result is the only owner");
    });
    exec(&m, 0).expect("runs");
    assert_eq!(
        crate::exec::test_hooks::last_live(),
        0,
        "the instance is reclaimed"
    );
    // And the recursion itself ran 5 levels deep through `self`.
    let rec = module(
        vec![
            func(
                "main",
                vec![],
                int(),
                2,
                vec![
                    make_closure(0, 1, vec![]),
                    load(1, 2),
                    call_ind(1, 1, 0),
                    ret(1),
                ],
            ),
            m.functions[1].clone(),
        ],
        vec![Const::Int(0), Const::Int(1), Const::Int(5)],
    );
    assert!(matches!(exec(&rec, 0), Ok(Value::Int(5))));
}

/// main { r0 := leaf; r1 := n; loop: r0 := link[r0]; r1 := r1 - 1; if r1 != 0 goto loop; return () }: a chain of `n`
/// closures, each capturing the previous one, released when the frame is popped.
fn closure_chain(n: i64) -> BytecodeModule {
    let fty = TypeExpr::Func {
        params: vec![],
        ret: Box::new(int()),
    };
    let leaf = func("leaf", vec![], int(), 1, vec![load(0, 1), ret(0)]);
    let link = closure(
        "link",
        vec![],
        int(),
        1,
        vec![fty],
        vec![load(0, 1), ret(0)],
    );
    let main = func(
        "main",
        vec![],
        unit(),
        4,
        vec![
            make_func(0, 1, vec![]),     // 0
            load(1, 0),                  // 1: r1 := n
            load(2, 2),                  // 2: r2 := 1
            make_closure(0, 2, vec![0]), // 3: loop
            Instr::IntArith {
                op: pura_bytecode::NumBinOp::Sub,
                dst: Reg(1),
                a: Reg(1),
                b: Reg(2),
            }, // 4
            load(3, 1),                  // 5: r3 := 0
            Instr::IntCmp {
                op: pura_bytecode::CmpOp::Eq,
                dst: Reg(3),
                a: Reg(1),
                b: Reg(3),
            }, // 6
            Instr::JumpIfFalse {
                cond: Reg(3),
                target: CodeOffset(3),
            }, // 7
            Instr::Return { src: None }, // 8
        ],
    );
    module(
        vec![main, leaf, link],
        vec![Const::Int(n), Const::Int(0), Const::Int(1)],
    )
}

#[test]
fn a_deep_chain_of_closures_is_released_iteratively_on_a_small_stack() {
    // 100,000 closures, each owning the previous one through its capture: releasing the head must not recurse on
    // the native stack (a recursive release needs far more than the 1 MiB given here, in debug and release).
    let m = closure_chain(100_000);
    let limits = Limits {
        steps: crate::StepPolicy::finite(10_000_000).expect("supported step budget"),
        ..Limits::default()
    };
    let r = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(move || {
            let r = exec_with(&m, 0, &[], &limits).0;
            matches!(r, Ok(Value::Unit))
        })
        .expect("spawn")
        .join()
        .expect("no stack overflow while releasing the chain");
    assert!(r);
}

// ---- Cells and copy-on-write ordering ---------------------------------------------------------------------------

#[test]
fn closures_sharing_a_cell_see_each_other_and_are_reclaimed_together() {
    // entry() -> fn() -> Int { r0 := 5; r1 := cell(r0); r2 := inc[r1]; r3 := get[r1]; r2(); r2(); return r3 }:
    // inc() { c := cap0; v := c.get; v := v + 1; c.set(v) }, get() -> Int { c := cap0; return c.get }. The returned
    // `get` reads 7. Afterwards the returned instance and the cell it holds are the only remaining objects: dropping the
    // value reclaims both (no cycle through the cell).
    use pura_bytecode::{CaptureKind, CaptureSlot, TypeRef};
    let cell_slot = || CaptureSlot {
        kind: CaptureKind::Cell,
        ty: int(),
    };
    let mut inc = func(
        "inc",
        vec![],
        unit(),
        2,
        vec![
            get_cap(0, 0),
            Instr::CellGet {
                dst: Reg(1),
                cell: Reg(0),
            },
            load(1, 1),
            Instr::CellGet {
                dst: Reg(1),
                cell: Reg(0),
            },
            Instr::Return { src: None },
        ],
    );
    // v := c.get; one := 1; v := v + one; c.set(v)
    inc.code = vec![
        get_cap(0, 0),
        Instr::CellGet {
            dst: Reg(1),
            cell: Reg(0),
        },
        load(2, 1),
        add(1, 1, 2),
        Instr::CellSet {
            cell: Reg(0),
            src: Reg(1),
        },
        Instr::Return { src: None },
    ];
    inc.num_registers = 3;
    inc.kind = pura_bytecode::FunctionKind::ClosureBody;
    inc.captures = vec![cell_slot()];
    let mut get = func(
        "get",
        vec![],
        int(),
        2,
        vec![
            get_cap(0, 0),
            Instr::CellGet {
                dst: Reg(1),
                cell: Reg(0),
            },
            ret(1),
        ],
    );
    get.kind = pura_bytecode::FunctionKind::ClosureBody;
    get.captures = vec![cell_slot()];
    let fty = TypeExpr::Func {
        params: vec![],
        ret: Box::new(int()),
    };
    let mut entry = func(
        "entry",
        vec![],
        fty,
        5,
        vec![
            load(0, 0),
            Instr::CellNew {
                dst: Reg(1),
                src: Reg(0),
                ty: TypeRef::Open(0),
            },
            make_closure(2, 1, vec![1]),
            make_closure(3, 2, vec![1]),
            call_ind(4, 0, 2),
            call_ind(4, 0, 2),
            ret(3),
        ],
    );
    entry.type_exprs = vec![int()];
    let m = module(vec![entry, inc, get], vec![Const::Int(5), Const::Int(1)]);
    crate::exec::test_hooks::on_result(|v, st| {
        assert!(v.callee(&st.heap).is_some_and(|c| c.closure), "a closure");
        let cell = crate::value::capture_get(v, 0, &mut st.heap)
            .expect("capture 0")
            .unwrap();
        let inner = crate::value::cell_get(&cell, &mut st.heap)
            .expect("the captured cell")
            .unwrap();
        assert!(matches!(inner, Value::Int(7)));
        cell.release(&mut st.heap);
    });
    exec(&m, 0).expect("runs");
    assert_eq!(
        crate::exec::test_hooks::last_live(),
        0,
        "closure and cell reclaimed"
    );
}

#[test]
fn a_field_store_of_a_closure_capturing_its_target_copies_the_target() {
    // r0 := Box { f: k, n: 1 } where k is a zero-capture closure; r1 := hold[r0] (captures the record);
    // r0.f := r1. The stored closure holds the record, so the record is shared when it is written: the store takes
    // the copy path, r0 becomes a new record, and the closure still holds the original — no cycle. The new record is
    // returned; dropping it reclaims everything.
    use pura_bytecode::{ClosedEntry, InstanceEntry, TypeDef, TypeRef};
    let fty = TypeExpr::Func {
        params: vec![],
        ret: Box::new(int()),
    };
    let box_ty = TypeExpr::App {
        base: 0,
        args: vec![],
    };
    let k = closure("k", vec![], int(), 1, vec![], vec![load(0, 0), ret(0)]);
    let hold = closure(
        "hold",
        vec![],
        int(),
        1,
        vec![box_ty.clone()],
        vec![load(0, 0), ret(0)],
    );
    let entry = func(
        "entry",
        vec![],
        box_ty,
        4,
        vec![
            make_closure(1, 1, vec![]),
            load(2, 0),
            Instr::NewRecord {
                dst: Reg(0),
                ty: TypeRef::Instance(0),
                field_regs: vec![Reg(1), Reg(2)],
            },
            make_closure(3, 2, vec![0]),
            Instr::SetField {
                target: Reg(0),
                field_idx: 0,
                value: Reg(3),
            },
            ret(0),
        ],
    );
    let mut m = module(vec![entry, k, hold], vec![Const::Int(1)]);
    m.type_defs = vec![TypeDef::Record {
        name: "Box".into(),
        params: vec![],
        fields: vec![("f".into(), fty), ("n".into(), int())],
        visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
    }];
    m.closed = vec![ClosedEntry::Instance(InstanceEntry {
        base: 0,
        args: vec![],
    })];
    crate::exec::test_hooks::on_result(|v, st| {
        assert!(v.as_composite(&st.heap).is_some(), "a record");
        let stored = crate::value::dup_field(v, 0, &mut st.heap)
            .expect("field 0")
            .unwrap();
        assert!(
            stored.callee(&st.heap).is_some_and(|c| c.closure),
            "the stored closure"
        );
        let held = crate::value::capture_get(&stored, 0, &mut st.heap)
            .expect("capture 0")
            .unwrap();
        assert!(
            held.as_composite(&st.heap).is_some(),
            "the record the closure captured"
        );
        assert!(
            held != *v,
            "the store copied the shared target (distinct objects)"
        );
        let orig = crate::value::dup_field(&held, 0, &mut st.heap)
            .expect("field 0")
            .unwrap();
        let Value::Obj(oh) = &orig else {
            panic!("a closure object")
        };
        assert!(
            matches!(st.heap.get(oh), Ok(crate::value::HObj::Closure { caps, .. }) if caps.is_empty()),
            "the captured original still holds the zero-capture closure"
        );
        for x in [orig, held, stored] {
            x.release(&mut st.heap);
        }
    });
    exec(&m, 0).expect("runs");
    assert_eq!(
        crate::exec::test_hooks::last_live(),
        0,
        "no cycle: everything reclaimed"
    );
}

// ---- Generic function values, generic closures and `LoadSelf` in generic functions ----------------------------------

fn print(base: u32, dst: u32) -> Instr {
    Instr::CallNative {
        native: NativeIdx(0),
        base: Reg(base),
        argc: 1,
        dst: Reg(dst),
    }
}

fn call(func: u32, base: u32, argc: u16, dst: u32, targs: Vec<TypeExpr>) -> Instr {
    Instr::Call {
        func: FuncIdx(func),
        base: Reg(base),
        argc,
        dst: Reg(dst),
        targs,
    }
}

#[test]
fn load_self_in_a_generic_function_is_the_plain_value_of_the_executable_instance() {
    // me<T>(x: T) -> Bool { s = LoadSelf; print(s); return s == me::<T> } — the active callee of `me::<Int>` is the
    // plain function value (me, [Int]): typed by `Sig(me, Int)` and equal to the value `MakeFunc` makes for the same
    // instance.
    let me = generic(
        func(
            "me",
            vec![TypeExpr::Param(0)],
            boolean(),
            4,
            vec![
                Instr::LoadSelf { dst: Reg(1) },
                make_func(2, 1, vec![TypeExpr::Param(0)]),
                value_eq(3, 1, 2),
                print(1, 2),
                ret(3),
            ],
        ),
        1,
    );
    let main = func(
        "main",
        vec![],
        unit(),
        2,
        vec![
            load(0, 0),
            call(1, 0, 1, 0, vec![int()]),
            print(0, 1),
            load(0, 1),
            call(1, 0, 1, 0, vec![boolean()]),
            print(0, 1),
            Instr::Return { src: None },
        ],
    );
    let m = module(vec![main, me], vec![Const::Int(7), Const::Bool(false)]);
    let (r, out) = exec_with(&m, 0, &[], &Limits::default());
    assert!(r.is_ok(), "{r:?}");
    assert_eq!(out, "<fn(Int) -> Bool>\ntrue\n<fn(Bool) -> Bool>\ntrue\n");
}

#[test]
fn a_generic_closure_runs_under_the_environment_resolved_at_its_creation() {
    // outer<T>(x: T) -> fn() -> T { return body::<T>{x} }, body<T> returns its capture. main: c = outer::<Int>(41);
    // print(c); print(c()). The closure's type and its body's return check use the stored environment [Int].
    let mut body = generic(
        closure(
            "body",
            vec![],
            TypeExpr::Param(0),
            1,
            vec![TypeExpr::Param(0)],
            vec![get_cap(0, 0), ret(0)],
        ),
        1,
    );
    body.name = "body".into();
    let outer = generic(
        func(
            "outer",
            vec![TypeExpr::Param(0)],
            TypeExpr::Func {
                params: vec![],
                ret: Box::new(TypeExpr::Param(0)),
            },
            2,
            vec![
                Instr::MakeClosure {
                    dst: Reg(1),
                    func: FuncIdx(2),
                    targs: vec![TypeExpr::Param(0)],
                    caps: vec![Reg(0)],
                },
                ret(1),
            ],
        ),
        1,
    );
    let main = func(
        "main",
        vec![],
        unit(),
        3,
        vec![
            load(0, 0),
            call(1, 0, 1, 0, vec![int()]),
            Instr::Move {
                dst: Reg(1),
                src: Reg(0),
            },
            print(1, 2),
            call_ind(1, 0, 0),
            print(1, 2),
            Instr::Return { src: None },
        ],
    );
    let m = module(vec![main, outer, body], vec![Const::Int(41)]);
    let (r, out) = exec_with(&m, 0, &[], &Limits::default());
    assert!(r.is_ok(), "{r:?}");
    assert_eq!(out, "<fn() -> Int>\n41\n");
}

/// A function value whose signature identity is not its function's declared
/// signature is refused by `CallIndirect` with `NotCallable` (Integrity) before the call — even when the arguments
/// match the forged signature. Without the check the call would run `inc` and succeed.
#[test]
fn call_indirect_refuses_a_mis_signed_function_value() {
    let main = func(
        "main",
        vec![],
        int(),
        3,
        vec![
            // `is_pos` is made a value too, so the verifier assigns it a signature identity to forge with.
            make_func(2, 2, vec![]),
            make_func(0, 1, vec![]),
            load(1, 0),
            call_ind(1, 1, 0),
            ret(1),
        ],
    );
    let is_pos = func(
        "is_pos",
        vec![int()],
        boolean(),
        1,
        vec![load(0, 1), ret(0)],
    );
    let m = module(
        vec![main, inc(), is_pos],
        vec![Const::Int(5), Const::Bool(true)],
    );
    let host = NativeHost::with_print();
    let reg = host.registry();
    let __imp4 = crate::test_imported(&m, &reg);
    let v = verify(&__imp4, &reg).expect("the module verifies");
    let other = v
        .sig_id(FuncIdx(2))
        .expect("is_pos has a signature identity");
    assert_ne!(Some(other), v.sig_id(FuncIdx(1)));
    // Control: the genuine value runs.
    assert_eq!(exec(&m, 0), Ok(Value::Int(5)));
    // First MakeFunc (`is_pos`) keeps its own identity; the second (`inc`) gets `is_pos`'s.
    crate::exec::test_hooks::forge_func_sigs(vec![other, other]);
    match exec(&m, 0) {
        Err(VmError::NotCallable { found, .. }) => assert_eq!(found, ValTy::Func(other)),
        other => panic!("a mis-signed function value must be refused, got {other:?}"),
    }
}

/// Entry boundary, kind and precedence: a function
/// value naming a closure body is refused with `NotCallable` even when its signature identity is that body's own and it
/// carries no type environment (closure bodies are never minted outside the VM); a heap reference is refused only after
/// every inline argument check (`ArgTypeMismatch` wins over it) and before the function-value rule.
#[test]
fn entry_refuses_closure_body_function_values_and_keeps_e_argument_precedence() {
    let takes2 = func("takes2", vec![int(), int()], int(), 2, vec![ret(0)]);
    // `main` builds a closure over `cb`, so the verifier assigns the body a signature identity.
    let main = func(
        "main",
        vec![],
        int(),
        2,
        vec![load(0, 0), make_closure(1, 2, vec![0]), ret(0)],
    );
    let cb = closure(
        "cb",
        vec![],
        int(),
        1,
        vec![int()],
        vec![get_cap(0, 0), ret(0)],
    );
    let m = module(vec![takes2, main, cb], vec![Const::Int(5)]);
    let host = NativeHost::with_print();
    let reg = host.registry();
    let __imp5 = crate::test_imported(&m, &reg);
    let v = verify(&__imp5, &reg).expect("verifies");
    let body_sig = v
        .sig_id(FuncIdx(2))
        .expect("the closure body has a signature identity");
    let pf = |func, sig, tenv| Value::Func(crate::value::PlainFunc { func, sig, tenv });
    let ok = [Value::Int(1), Value::Int(2)];
    // Control: well-typed inline arguments run.
    assert_eq!(
        exec_with(&m, 0, &ok, &Limits::default()).0,
        Ok(Value::Int(1))
    );
    // Closure body, own signature identity, no type environment: refused by kind alone.
    let r = exec_with(
        &m,
        0,
        &[Value::Int(1), Value::Int(2), pf(2, body_sig, 0)],
        &Limits::default(),
    )
    .0;
    assert_eq!(
        r,
        Err(VmError::NotCallable {
            func: 0,
            pc: 0,
            found: ValTy::Func(body_sig)
        })
    );
    let mut other = crate::value::new_heap(u32::MAX, u64::MAX).unwrap();
    let mut foreign = || {
        crate::value::alloc_or_release(&mut other, crate::value::HObj::Str(std::rc::Rc::from("x")))
            .unwrap()
    };
    // The inline check of argument 1 wins over the foreign reference in argument 0.
    let first = [foreign(), Value::Bool(true)];
    let r = exec_with(&m, 0, &first, &Limits::default()).0;
    assert!(
        matches!(r, Err(VmError::ArgTypeMismatch { arg: 1, .. })),
        "{r:?}"
    );
    // The heap-reference refusal precedes the function-value refusal.
    let second = [Value::Int(1), Value::Int(2), pf(2, body_sig, 0), foreign()];
    let r = exec_with(&m, 0, &second, &Limits::default()).0;
    assert_eq!(r, Err(VmError::HeapIntegrity));
    for a in first.into_iter().chain(second) {
        a.release(&mut other);
    }
    assert_eq!(other.live(), 0);
}

/// Entry boundary for function values (crate-internal `execute`): a genuine
/// plain function value is accepted; a mis-signed one or one carrying a type environment is `NotCallable`, after every
/// argument type check; a heap reference (foreign to the run) is `HeapIntegrity`. The closure-body case and the
/// heap-reference precedence are covered by `entry_refuses_closure_body_function_values_and_keeps_e_argument_precedence`.
#[test]
fn entry_function_values_are_validated_after_the_argument_checks() {
    let takes = func(
        "takes",
        vec![TypeExpr::Prim(PrimTy::Int)],
        int(),
        1,
        vec![ret(0)],
    );
    let main = func(
        "main",
        vec![],
        int(),
        2,
        vec![make_func(1, 2, vec![]), load(0, 0), ret(0)],
    );
    let is_pos = func(
        "is_pos",
        vec![int()],
        boolean(),
        1,
        vec![load(0, 1), ret(0)],
    );
    let m = module(
        vec![takes, main, is_pos, inc()],
        vec![Const::Int(5), Const::Bool(true)],
    );
    let host = NativeHost::with_print();
    let reg = host.registry();
    let __imp6 = crate::test_imported(&m, &reg);
    let v = verify(&__imp6, &reg).expect("verifies");
    let good = v.sig_id(FuncIdx(2)).expect("is_pos is a value");
    let pf = |func, sig, tenv| Value::Func(crate::value::PlainFunc { func, sig, tenv });
    // Surplus arguments are not type-checked (as before); the function-value rule still applies to them.
    assert_eq!(
        exec_with(&m, 0, &[Value::Int(1), pf(2, good, 0)], &Limits::default()).0,
        Ok(Value::Int(1))
    );
    let r = exec_with(&m, 0, &[Value::Int(1), pf(3, good, 0)], &Limits::default()).0;
    assert!(
        matches!(r, Err(VmError::NotCallable { .. })),
        "mis-signed: {r:?}"
    );
    let r = exec_with(&m, 0, &[Value::Int(1), pf(2, good, 1)], &Limits::default()).0;
    assert!(
        matches!(r, Err(VmError::NotCallable { .. })),
        "type environment: {r:?}"
    );
    // The argument type error wins over a later function-value error (argument checks first).
    let r = exec_with(
        &m,
        0,
        &[Value::Bool(true), pf(3, good, 0)],
        &Limits::default(),
    )
    .0;
    assert!(
        matches!(r, Err(VmError::ArgTypeMismatch { arg: 0, .. })),
        "{r:?}"
    );
    // A heap reference from another heap is refused as an integrity error.
    let mut other = crate::value::new_heap(u32::MAX, u64::MAX).unwrap();
    let foreign =
        crate::value::alloc_or_release(&mut other, crate::value::HObj::Str(std::rc::Rc::from("x")))
            .unwrap();
    let args = [Value::Int(1), foreign];
    let r = exec_with(&m, 0, &args, &Limits::default()).0;
    assert_eq!(r, Err(VmError::HeapIntegrity));
    for a in args {
        a.release(&mut other);
    }
    assert_eq!(other.live(), 0);
}

/// Per-run decoded data, charged after the entry frame's admission: the run charges its compact instruction stream
/// (16 bytes per instruction plus a 4-byte index entry per function and one more), its reference-register sets and then
/// its constant table (16 bytes per constant) against `max_decoded_bytes`; the exact charge runs, one byte less is `DecodedBytesExceeded`
/// (ResourceLimit) before the first instruction, and the entry admission errors keep their precedence over it.
#[test]
fn per_run_decoded_data_is_charged_exactly_after_the_entry_admission() {
    let main = func("main", vec![], int(), 1, vec![load(0, 0), ret(0)]);
    let helper = func("h", vec![], int(), 1, vec![load(0, 1), ret(0)]);
    let m = module(vec![main, helper], vec![Const::Int(7), Const::Int(8)]);
    // Stream: 4 instructions x 16 + 3 index entries x 4; reference-register sets: no listed registers (only
    // inline writes) + 3 entries x 8; constants: 2 x 16.
    let need = (4 * 16 + 3 * 4) + 3 * 8 + 2 * 16;
    let lim = |max_decoded_bytes, max_call_depth| Limits {
        max_decoded_bytes,
        max_call_depth,
        ..Limits::default()
    };
    assert_eq!(exec_with(&m, 0, &[], &lim(need, 1024)).0, Ok(Value::Int(7)));
    assert_eq!(
        crate::exec::test_hooks::LAST_DECODED
            .with(std::cell::Cell::get)
            .map(|d| d.0),
        Some(need)
    );
    let r = exec_with(&m, 0, &[], &lim(need - 1, 1024)).0;
    assert_eq!(r, Err(VmError::DecodedBytesExceeded { max: need - 1 }));
    assert_eq!(
        r.unwrap_err().class(),
        crate::TerminationClass::ResourceLimit
    );
    // Below the stream alone: refused before the constant table is considered.
    assert_eq!(
        exec_with(&m, 0, &[], &lim(0, 1024)).0,
        Err(VmError::DecodedBytesExceeded { max: 0 })
    );
    // The entry admission error wins over the decoded refusal.
    assert_eq!(
        exec_with(&m, 0, &[], &lim(0, 0)).0,
        Err(VmError::CallDepthExceeded { max: 0 })
    );
}

/// Result export end to end: a heap-valued entry result is exported instead of refused; every object of the run is
/// released by teardown afterwards; a fault latched in teardown still discards the export (`HeapIntegrity`).
#[test]
fn a_heap_valued_entry_result_is_exported_and_the_heap_is_torn_down() {
    let main = func(
        "main",
        vec![],
        TypeExpr::Prim(pura_bytecode::PrimTy::Str),
        1,
        vec![load(0, 0), ret(0)],
    );
    let m = module(vec![main], vec![Const::Str("hello".into())]);
    let host = NativeHost::with_print();
    let reg = host.registry();
    let __imp7 = crate::test_imported(&m, &reg);
    let v = verify(&__imp7, &reg).expect("verifies");
    let x = crate::exec::execute(
        &v,
        &host,
        FuncIdx(0),
        &[],
        &mut std::io::sink(),
        &Limits::default(),
    )
    .unwrap();
    assert_eq!(x.root, crate::export::EVal::Ref(0));
    assert_eq!(
        x.nodes,
        vec![crate::export::ENode::Str(std::rc::Rc::from("hello"))]
    );
    assert_eq!(
        crate::exec::test_hooks::LAST_LIVE.with(std::cell::Cell::get),
        Some(0)
    );
    crate::exec::test_hooks::latch_in_next_teardown();
    let r = crate::exec::execute(
        &v,
        &host,
        FuncIdx(0),
        &[],
        &mut std::io::sink(),
        &Limits::default(),
    );
    assert_eq!(r, Err(VmError::HeapIntegrity));
}

#[test]
fn call_indirect_charges_inside_the_simple_region_reach_the_run_counter() {
    // The module of `make_func_and_call_indirect_run_with_exact_steps`: MakeFunc 1 (general path); LoadConst 1, then
    // CallIndirect 1 + argc 1 (+0 environment) and inc's integrated Return 1, all inside the simple region; main's
    // Return 1 (general) — 6. A budget failure leaves the counter at the failed charge's total; the counter the run
    // ends with is exactly the sequential one at each charge, including the argument-window charge (budget 3).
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
    for (budget, ended) in [(1, 2), (2, 3), (3, 4), (4, 5), (5, 6)] {
        let r = exec_with(&m, 0, &[], &steps(budget)).0;
        assert_eq!(
            (r.unwrap_err(), crate::exec::test_hooks::last_steps()),
            (VmError::StepBudgetExceeded { max: budget }, ended),
            "budget {budget}"
        );
    }
    assert!(matches!(
        exec_with(&m, 0, &[], &steps(6)).0,
        Ok(Value::Int(5))
    ));
    assert_eq!(crate::exec::test_hooks::last_steps(), 6);
}

#[path = "function_tests_upval.rs"]
mod upval;
