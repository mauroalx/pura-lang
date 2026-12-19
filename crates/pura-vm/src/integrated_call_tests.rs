//! The integrated Call/Return paths of the hot loop (v7): each test proves the path was taken (test-only
//! counter) and that its checks, charges and effects are exactly the general path's — the same errors at the same
//! instruction, the same step counts at the boundary, the same values and destruction.

use pura_bytecode::{
    verify, BytecodeModule, CodeOffset, Const, ConstIdx, FuncIdx, FunctionChunk, Instr, PrimTy,
    Reg, TypeExpr, ValTy,
};

use crate::error::VmError;
use crate::exec::{INTEGRATED, NO_SHADOW, PROVEN};
use crate::limits::Limits;
use crate::native::NativeHost;
use crate::value::Value;

fn int() -> TypeExpr {
    TypeExpr::Prim(PrimTy::Int)
}
fn k(dst: u32, c: u32) -> Instr {
    Instr::LoadConst {
        dst: Reg(dst),
        k: ConstIdx(c),
    }
}
fn call(f: u32, base: u32, argc: u16, dst: u32) -> Instr {
    Instr::Call {
        func: FuncIdx(f),
        base: Reg(base),
        argc,
        dst: Reg(dst),
        targs: vec![],
    }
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
/// Runs function 0 of `m` with `args`; returns the result and the integrated (calls, returns) counts.
fn exec(
    m: &BytecodeModule,
    args: &[Value],
    limits: &Limits,
) -> (Result<Value, VmError>, (u64, u64)) {
    let host = NativeHost::new();
    let reg = host.registry();
    let v = verify(m, &reg).expect("verifies");
    if matches!(limits.steps, crate::StepPolicy::Ordinary) {
        // An unmetered test first runs metered under a generous budget, so a defect that loops (e.g. a call that does
        // not advance its caller's pc) fails the test instead of hanging it; only then the unmetered instantiation
        // runs, and both must agree (outcome and integrated counts).
        let metered = Limits {
            steps: crate::StepPolicy::finite(1_000_000).unwrap(),
            ..*limits
        };
        INTEGRATED.with(|c| c.set((0, 0)));
        let rm =
            crate::exec::execute_value(&v, &host, FuncIdx(0), args, &mut std::io::sink(), &metered);
        let nm = INTEGRATED.with(std::cell::Cell::get);
        assert!(
            !matches!(rm, Err(VmError::StepBudgetExceeded { .. })),
            "did not terminate within 1,000,000 steps"
        );
        INTEGRATED.with(|c| c.set((0, 0)));
        let r =
            crate::exec::execute_value(&v, &host, FuncIdx(0), args, &mut std::io::sink(), limits);
        assert_eq!(
            (&r, INTEGRATED.with(std::cell::Cell::get)),
            (&rm, nm),
            "metered and unmetered runs agree"
        );
        return (r, nm);
    }
    INTEGRATED.with(|c| c.set((0, 0)));
    let r = crate::exec::execute_value(&v, &host, FuncIdx(0), args, &mut std::io::sink(), limits);
    (r, INTEGRATED.with(std::cell::Cell::get))
}
fn steps(n: u64) -> Limits {
    Limits {
        steps: crate::StepPolicy::finite(n).unwrap(),
        ..Limits::default()
    }
}

/// main(x: Int) -> Int { return g(x + 0) } ; g(y: Int) -> Int { return y }   (main: r1 = x copied to the window)
fn simple_module() -> BytecodeModule {
    let mut m = BytecodeModule::new();
    m.consts.intern(Const::Int(0));
    m.functions.push(func(
        "main",
        vec![int()],
        int(),
        2,
        vec![
            Instr::Move {
                dst: Reg(1),
                src: Reg(0),
            },
            call(1, 1, 1, 0),
            Instr::Return { src: Some(Reg(0)) },
        ],
    ));
    m.functions.push(func(
        "g",
        vec![int()],
        int(),
        1,
        vec![Instr::Return { src: Some(Reg(0)) }],
    ));
    m
}

#[test]
fn an_ordinary_call_and_return_take_the_integrated_paths_with_exact_charging() {
    // Steps: Move 1; Call 1 + argc 1; g's Return 1 (integrated); main's Return 1 (the entry frame: general) = 5.
    let m = simple_module();
    let (r, n) = exec(&m, &[Value::Int(42)], &steps(5));
    assert_eq!(r, Ok(Value::Int(42)));
    assert_eq!(
        n,
        (1, 1),
        "one integrated call, one integrated return (the entry's return is general)"
    );
    for b in 1..5 {
        assert_eq!(
            exec(&m, &[Value::Int(42)], &steps(b)).0,
            Err(VmError::StepBudgetExceeded { max: b }),
            "budget {b}"
        );
    }
}

#[test]
fn an_argument_type_violation_is_rejected_at_the_call_by_the_integrated_path() {
    // main(c: Bool): r1 = c ? 1 : "s" (a join: unprovable, a VM obligation), then g(r1) with g(y: Int).
    let mut m = BytecodeModule::new();
    m.consts.intern(Const::Int(1));
    m.consts.intern(Const::Str("s".into()));
    m.functions.push(func(
        "main",
        vec![TypeExpr::Prim(PrimTy::Bool)],
        int(),
        2,
        vec![
            Instr::JumpIfFalse {
                cond: Reg(0),
                target: CodeOffset(3),
            },
            k(1, 0),
            Instr::Jump {
                target: CodeOffset(4),
            },
            k(1, 1),
            call(1, 1, 1, 1),
            Instr::Return { src: Some(Reg(1)) },
        ],
    ));
    m.functions.push(func(
        "g",
        vec![int()],
        int(),
        1,
        vec![Instr::Return { src: Some(Reg(0)) }],
    ));
    let (ok, n) = exec(&m, &[Value::Bool(true)], &Limits::default());
    assert_eq!(ok, Ok(Value::Int(1)));
    assert_eq!(n.0, 1);
    let (err, n) = exec(&m, &[Value::Bool(false)], &Limits::default());
    assert_eq!(
        err,
        Err(VmError::ArgTypeMismatch {
            func: 0,
            pc: 4,
            arg: 0,
            expected: ValTy::Int,
            found: ValTy::Str
        })
    );
    assert_eq!(n, (0, 0), "rejected before the callee was entered");
}

#[test]
fn a_return_type_violation_is_rejected_at_the_return_by_the_integrated_path() {
    // main calls g(c); g(c: Bool) -> Int returns 1 or "s" (a join): the non-entry return is integrated.
    let mut m = BytecodeModule::new();
    m.consts.intern(Const::Int(1));
    m.consts.intern(Const::Str("s".into()));
    m.functions.push(func(
        "main",
        vec![TypeExpr::Prim(PrimTy::Bool)],
        int(),
        2,
        vec![
            Instr::Move {
                dst: Reg(1),
                src: Reg(0),
            },
            call(1, 1, 1, 0),
            Instr::Return { src: Some(Reg(0)) },
        ],
    ));
    m.functions.push(func(
        "g",
        vec![TypeExpr::Prim(PrimTy::Bool)],
        int(),
        2,
        vec![
            Instr::JumpIfFalse {
                cond: Reg(0),
                target: CodeOffset(3),
            },
            k(1, 0),
            Instr::Jump {
                target: CodeOffset(4),
            },
            k(1, 1),
            Instr::Return { src: Some(Reg(1)) },
        ],
    ));
    let (ok, n) = exec(&m, &[Value::Bool(true)], &Limits::default());
    assert_eq!(ok, Ok(Value::Int(1)));
    assert_eq!(n, (1, 1));
    let (err, n) = exec(&m, &[Value::Bool(false)], &Limits::default());
    assert_eq!(
        err,
        Err(VmError::ReturnTypeMismatch {
            func: 1,
            pc: 4,
            expected: ValTy::Int,
            found: ValTy::Str
        })
    );
    assert_eq!(n, (1, 0), "entered, then refused at the return");
}

#[test]
fn admission_failures_on_the_integrated_call_are_the_general_paths_errors() {
    // f(n) = f(n): unbounded recursion through the integrated call; the depth limit stops it with the admission error.
    let mut m = BytecodeModule::new();
    m.consts.intern(Const::Int(0));
    m.functions.push(func(
        "main",
        vec![],
        int(),
        1,
        vec![
            k(0, 0),
            call(1, 0, 1, 0),
            Instr::Return { src: Some(Reg(0)) },
        ],
    ));
    m.functions.push(func(
        "f",
        vec![int()],
        int(),
        1,
        vec![call(1, 0, 1, 0), Instr::Return { src: Some(Reg(0)) }],
    ));
    let lim = Limits {
        max_call_depth: 10,
        ..Limits::default()
    };
    let (err, n) = exec(&m, &[], &lim);
    assert_eq!(err, Err(VmError::CallDepthExceeded { max: 10 }));
    // The entry frame plus nine admitted calls fill depth 10; the tenth integrated call passed its checks (counted
    // when it leaves the hot loop) and was refused by admission.
    assert_eq!(n.0, 10);
    // The aggregate register limit: frames of 1 register each, overlapping in place, still count logically.
    let lim = Limits {
        max_total_registers: 5,
        max_frame_registers: 5,
        ..Limits::default()
    };
    let (err, _) = exec(&m, &[], &lim);
    assert!(
        matches!(err, Err(VmError::TotalFrameRegistersExceeded { .. })),
        "{err:?}"
    );
}

#[test]
fn values_move_through_the_integrated_call_and_are_dropped_with_the_window() {
    // A string argument is passed in place (no clone) and dropped when the callee returns something else.
    let mut m = BytecodeModule::new();
    m.consts.intern(Const::Str("payload".into()));
    m.consts.intern(Const::Int(7));
    m.functions.push(func(
        "main",
        vec![],
        int(),
        2,
        vec![
            k(1, 0),
            call(1, 1, 1, 0),
            Instr::Return { src: Some(Reg(0)) },
        ],
    ));
    m.functions.push(func(
        "g",
        vec![TypeExpr::Prim(PrimTy::Str)],
        int(),
        2,
        vec![k(1, 1), Instr::Return { src: Some(Reg(1)) }],
    ));
    let (r, n) = exec(&m, &[], &Limits::default());
    assert_eq!(r, Ok(Value::Int(7)));
    assert_eq!(n, (1, 1));
}

// ---- positive verifier evidence -------------------------------------------------------------------------------------

/// Runs function 0 and returns (result, integrated counts, proven counts).
fn exec_proven(
    m: &BytecodeModule,
    args: &[Value],
) -> (Result<Value, VmError>, (u64, u64), (u64, u64)) {
    PROVEN.with(|c| c.set((0, 0)));
    let (r, n) = exec(m, args, &Limits::default());
    // `exec` runs the module twice (metered, then unmetered) and both must prove the same boundaries.
    let p = PROVEN.with(std::cell::Cell::get);
    assert!(
        p.0.is_multiple_of(2) && p.1.is_multiple_of(2),
        "metered and unmetered runs proved differently: {p:?}"
    );
    (r, n, (p.0 / 2, p.1 / 2))
}

fn verified_evidence(m: &BytecodeModule) -> Vec<(u32, u32)> {
    let host = NativeHost::new();
    let reg = host.registry();
    let v = verify(m, &reg).expect("verifies");
    let mut out = Vec::new();
    for (fi, f) in m.functions.iter().enumerate() {
        for pc in 0..f.code.len() as u32 {
            if v.boundary_proven(fi as u32, pc) {
                out.push((fi as u32, pc));
            }
        }
    }
    // Out-of-range coordinates are never proven.
    assert!(!v.boundary_proven(m.functions.len() as u32, 0));
    assert!(!v.boundary_proven(0, u32::MAX));
    assert!(!v.boundary_proven(u32::MAX, u32::MAX));
    out
}

#[test]
fn statically_typed_call_and_return_carry_evidence_and_skip_only_the_type_comparison() {
    // main(x: Int): r1 = x; g(r1) — the argument's static type is exactly Int: the call (main pc 1) and g's return
    // (g pc 0, returning its Int parameter) are proven; main's own return is the entry's (general path, no evidence used,
    // but its bit may be set). The proven boundaries are counted when the integrated paths use them.
    let m = simple_module();
    let ev = verified_evidence(&m);
    assert!(ev.contains(&(0, 1)), "the call is proven: {ev:?}");
    assert!(ev.contains(&(1, 0)), "g's return is proven: {ev:?}");
    assert!(!ev.contains(&(0, 0)), "a Move is never a boundary: {ev:?}");
    let (r, n, p) = exec_proven(&m, &[Value::Int(42)]);
    assert_eq!(r, Ok(Value::Int(42)));
    assert_eq!((n, p), ((1, 1), (1, 1)));
}

#[test]
fn an_unprovable_argument_carries_no_evidence_and_is_still_checked() {
    // The argument is a join of Int and Str: never proven; the runtime comparison still rejects the Str.
    let mut m = BytecodeModule::new();
    m.consts.intern(Const::Int(1));
    m.consts.intern(Const::Str("s".into()));
    m.functions.push(func(
        "main",
        vec![TypeExpr::Prim(PrimTy::Bool)],
        int(),
        2,
        vec![
            Instr::JumpIfFalse {
                cond: Reg(0),
                target: CodeOffset(3),
            },
            k(1, 0),
            Instr::Jump {
                target: CodeOffset(4),
            },
            k(1, 1),
            call(1, 1, 1, 1),
            Instr::Return { src: Some(Reg(1)) },
        ],
    ));
    m.functions.push(func(
        "g",
        vec![int()],
        int(),
        1,
        vec![Instr::Return { src: Some(Reg(0)) }],
    ));
    let ev = verified_evidence(&m);
    assert!(
        !ev.contains(&(0, 4)),
        "a join-typed argument is not proven: {ev:?}"
    );
    let (r, _, p) = exec_proven(&m, &[Value::Bool(false)]);
    assert!(
        matches!(r, Err(VmError::ArgTypeMismatch { pc: 4, .. })),
        "{r:?}"
    );
    assert_eq!(p.0, 0);
}

#[test]
fn an_unprovable_return_carries_no_evidence_and_is_still_checked() {
    let mut m = BytecodeModule::new();
    m.consts.intern(Const::Int(1));
    m.consts.intern(Const::Str("s".into()));
    m.functions.push(func(
        "main",
        vec![TypeExpr::Prim(PrimTy::Bool)],
        int(),
        2,
        vec![
            Instr::Move {
                dst: Reg(1),
                src: Reg(0),
            },
            call(1, 1, 1, 0),
            Instr::Return { src: Some(Reg(0)) },
        ],
    ));
    m.functions.push(func(
        "g",
        vec![TypeExpr::Prim(PrimTy::Bool)],
        int(),
        2,
        vec![
            Instr::JumpIfFalse {
                cond: Reg(0),
                target: CodeOffset(3),
            },
            k(1, 0),
            Instr::Jump {
                target: CodeOffset(4),
            },
            k(1, 1),
            Instr::Return { src: Some(Reg(1)) },
        ],
    ));
    let ev = verified_evidence(&m);
    assert!(
        ev.contains(&(0, 1)),
        "the call (Bool argument, Bool parameter) is proven: {ev:?}"
    );
    assert!(
        !ev.contains(&(1, 4)),
        "a join-typed return is not proven: {ev:?}"
    );
    let (r, _, p) = exec_proven(&m, &[Value::Bool(false)]);
    assert!(
        matches!(r, Err(VmError::ReturnTypeMismatch { func: 1, pc: 4, .. })),
        "{r:?}"
    );
    assert_eq!(p, (1, 0));
}

#[test]
fn evidence_is_bound_to_the_module_it_was_verified_with() {
    // Two modules with the same shape but different coordinates: the evidence of one says nothing about the other's
    // instructions (a Verified borrows its own module; the API takes no other module).
    let a = simple_module();
    let mut b = simple_module();
    b.functions[0].code.insert(
        0,
        Instr::Move {
            dst: Reg(1),
            src: Reg(0),
        },
    );
    let (ea, eb) = (verified_evidence(&a), verified_evidence(&b));
    assert!(
        ea.contains(&(0, 1)) && !eb.contains(&(0, 1)) && eb.contains(&(0, 2)),
        "{ea:?} {eb:?}"
    );
}

#[test]
fn adjacent_calls_carry_exactly_their_own_evidence() {
    // Two adjacent calls: the first passes a statically typed Int (proven), the second a join of Int and Str (not
    // proven). A Str reaching the second call is rejected at the second call's pc — evidence of the first never
    // leaks to its neighbour.
    let mut m = BytecodeModule::new();
    m.consts.intern(Const::Int(1));
    m.consts.intern(Const::Str("s".into()));
    m.functions.push(func(
        "main",
        vec![TypeExpr::Prim(PrimTy::Bool)],
        int(),
        3,
        vec![
            k(2, 0),
            Instr::JumpIfFalse {
                cond: Reg(0),
                target: CodeOffset(4),
            },
            k(1, 0),
            Instr::Jump {
                target: CodeOffset(5),
            },
            k(1, 1),
            call(1, 2, 1, 2), // pc 5: g(r2: Int) — proven
            call(1, 1, 1, 1), // pc 6: g(r1: join) — not proven
            Instr::Return { src: Some(Reg(1)) },
        ],
    ));
    m.functions.push(func(
        "g",
        vec![int()],
        int(),
        1,
        vec![Instr::Return { src: Some(Reg(0)) }],
    ));
    let ev = verified_evidence(&m);
    assert!(ev.contains(&(0, 5)) && !ev.contains(&(0, 6)), "{ev:?}");
    let (r, _, p) = exec_proven(&m, &[Value::Bool(false)]);
    assert!(
        matches!(
            r,
            Err(VmError::ArgTypeMismatch {
                func: 0,
                pc: 6,
                arg: 0,
                ..
            })
        ),
        "{r:?}"
    );
    assert_eq!(p.0, 1, "only the first call used its evidence");
}

#[test]
fn evidence_bits_are_aligned_per_function() {
    // Three functions with calls and returns at different positions: every proven coordinate is exactly a boundary of
    // that function (a bit of one function never appears at another's index), and the tail of each function's range
    // reads as unproven.
    let mut m = BytecodeModule::new();
    m.consts.intern(Const::Int(0));
    m.functions.push(func(
        "main",
        vec![],
        int(),
        2,
        vec![
            k(1, 0),
            call(1, 1, 1, 0),
            Instr::Return { src: Some(Reg(0)) },
        ],
    ));
    m.functions.push(func(
        "g",
        vec![int()],
        int(),
        2,
        vec![
            Instr::Move {
                dst: Reg(1),
                src: Reg(0),
            },
            Instr::Move {
                dst: Reg(1),
                src: Reg(0),
            },
            call(2, 1, 1, 0),
            Instr::Return { src: Some(Reg(0)) },
        ],
    ));
    m.functions.push(func(
        "h",
        vec![int()],
        int(),
        1,
        vec![Instr::Return { src: Some(Reg(0)) }],
    ));
    let ev = verified_evidence(&m);
    for &(f, pc) in &ev {
        let i = &m.functions[f as usize].code[pc as usize];
        assert!(
            matches!(i, Instr::Call { .. } | Instr::Return { .. }),
            "({f}, {pc}) is {i:?}"
        );
    }
    for want in [(0, 1), (0, 2), (1, 2), (1, 3), (2, 0)] {
        assert!(ev.contains(&want), "{want:?} missing: {ev:?}");
    }
    let (r, _, p) = exec_proven(&m, &[]);
    assert_eq!(r, Ok(Value::Int(0)));
    assert_eq!(
        p,
        (2, 2),
        "two integrated calls and two integrated returns, all proven"
    );
}

#[test]
fn the_omission_path_itself_skips_only_the_type_comparison() {
    // With shadow mode off (as in release builds), the proven call and return omit their type comparisons: the result
    // and the exact step boundary are unchanged and the evidence is used. (That initialization, arity, admission and
    // charging still run on this path holds by the code order; the release differential exercises it end to end.)
    NO_SHADOW.with(|c| c.set(true));
    let m = simple_module();
    let (r, n, p) = exec_proven(&m, &[Value::Int(42)]);
    assert_eq!(r, Ok(Value::Int(42)));
    assert_eq!((n, p), ((1, 1), (1, 1)));
    assert_eq!(exec(&m, &[Value::Int(42)], &steps(5)).0, Ok(Value::Int(42)));
    assert_eq!(
        exec(&m, &[Value::Int(42)], &steps(4)).0,
        Err(VmError::StepBudgetExceeded { max: 4 })
    );
    NO_SHADOW.with(|c| c.set(false));
}

#[test]
fn coordinates_past_a_functions_code_never_read_another_functions_bits() {
    // f0 has 65 instructions (crossing a 64-bit word); its last instruction is a proven return and f1's first is a
    // proven return: asking f0 for pc == len (which would be f1's bit 0 without the range check), any larger pc, and
    // an unknown function all read "not proven".
    let mut m = BytecodeModule::new();
    m.consts.intern(Const::Int(0));
    let mut code = vec![k(0, 0)];
    for _ in 0..63 {
        code.push(Instr::Move {
            dst: Reg(0),
            src: Reg(0),
        });
    }
    code.push(Instr::Return { src: Some(Reg(0)) });
    assert_eq!(code.len(), 65);
    m.functions.push(func("main", vec![], int(), 1, code));
    m.functions.push(func(
        "g",
        vec![int()],
        int(),
        1,
        vec![Instr::Return { src: Some(Reg(0)) }],
    ));
    let host = NativeHost::new();
    let reg = host.registry();
    let v = verify(&m, &reg).expect("verifies");
    assert!(
        v.boundary_proven(0, 64),
        "f0's return (bit 64, second word)"
    );
    assert!(v.boundary_proven(1, 0), "f1's return (bit 65)");
    assert!(!v.boundary_proven(0, 65), "pc == len of f0 is not f1's bit");
    assert!(!v.boundary_proven(0, 66));
    assert!(!v.boundary_proven(1, 1));
    assert!(!v.boundary_proven(2, 0));
    assert!(!v.boundary_proven(0, 63), "a Move is never proven");
}

/// Runs `m` metered under `budget` (and `depth` frames); returns the outcome and the step counter the run ended with
/// (`state.steps` at teardown).
fn metered_steps(
    m: &BytecodeModule,
    args: &[Value],
    budget: u64,
    depth: u32,
) -> (Result<Value, VmError>, u64) {
    let lim = Limits {
        max_call_depth: depth,
        ..steps(budget)
    };
    let (r, _) = exec(m, args, &lim);
    (r, crate::exec::test_hooks::last_steps())
}

#[test]
fn the_step_counter_is_exact_at_every_exit_of_the_simple_region() {
    // simple_module: Move 1 (window); Call 1 + argc 1 (integrated call); g's Return 1 (integrated return); main's
    // Return 1 (the entry frame: general path, after the region was left) = 5. A budget failure leaves the counter at
    // the failed charge's total. Each budget below fails at a different charge — inside the window, at the call's
    // instruction step, at its argument charge (a partial call charge), at the integrated return, and on the general
    // path after a successful region exit — and the counter the run ends with must be exactly the sequential one.
    let m = simple_module();
    for (budget, ended) in [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)] {
        assert_eq!(
            metered_steps(&m, &[Value::Int(3)], budget, 64),
            (Err(VmError::StepBudgetExceeded { max: budget }), ended),
            "budget {budget}"
        );
    }
    assert_eq!(
        metered_steps(&m, &[Value::Int(3)], 5, 64),
        (Ok(Value::Int(3)), 5)
    ); // The mechanism: the call and the non-entry return ran in the integrated region (not the general path).
    assert_eq!(exec(&m, &[Value::Int(3)], &steps(5)).1, (1, 1));
}

#[test]
fn the_step_counter_includes_a_refused_integrated_calls_charges() {
    // f(n) = f(n) under a depth limit of 10: LoadConst 1, then ten integrated calls of 1 + argc 1 each, the last one
    // charged and then refused by admission — the run ends with exactly 1 + 10 * 2 = 21 steps.
    let mut m = BytecodeModule::new();
    m.consts.intern(Const::Int(0));
    m.functions.push(func(
        "main",
        vec![],
        int(),
        1,
        vec![
            k(0, 0),
            call(1, 0, 1, 0),
            Instr::Return { src: Some(Reg(0)) },
        ],
    ));
    m.functions.push(func(
        "f",
        vec![int()],
        int(),
        1,
        vec![call(1, 0, 1, 0), Instr::Return { src: Some(Reg(0)) }],
    ));
    assert_eq!(
        metered_steps(&m, &[], 1_000, 10),
        (Err(VmError::CallDepthExceeded { max: 10 }), 21)
    );
    // At budget 20 the tenth call's argument charge fails first (partial: its instruction step was accepted).
    assert_eq!(
        metered_steps(&m, &[], 20, 10),
        (Err(VmError::StepBudgetExceeded { max: 20 }), 21)
    );
}

/// Runs `m` metered under `budget` with `args`; returns the outcome, the step counter the run ended with, and the
/// integrated (calls, returns) and the proven (fast) call and return counts: integrated counts with proven counts of
/// zero show the run took the checked integrated paths — not the proven fast ones, nor the general path.
/// What [`metered_unproven`] reports: outcome, final step counter, integrated and proven (calls, returns) counts.
type MeteredRun = (Result<Value, VmError>, u64, (u64, u64), (u64, u64));

fn metered_unproven(m: &BytecodeModule, args: &[Value], budget: u64) -> MeteredRun {
    PROVEN.with(|c| c.set((0, 0)));
    let (r, n) = exec(m, args, &steps(budget));
    let p = PROVEN.with(std::cell::Cell::get);
    (r, crate::exec::test_hooks::last_steps(), n, p)
}

#[test]
fn the_step_counter_is_exact_through_the_checked_integrated_call() {
    // main(c: Bool): r1 = c ? 1 : "s" (a join: the call's argument is unprovable, so the call is the checked
    // integrated `Call`, not `CallFast`), then g(r1) with g(y: Int) -> Int. With c = true: JumpIfFalse 1, LoadConst 1,
    // Jump 1, Call 1 + argc 1, g's Return 1, main's Return 1 (general) = 7. Every budget below 7 fails at a
    // different charge (budget 3: the call's instruction step; budget 4: its argument charge) and the run ends with
    // exactly the failed charge's total.
    let mut m = BytecodeModule::new();
    m.consts.intern(Const::Int(1));
    m.consts.intern(Const::Str("s".into()));
    m.functions.push(func(
        "main",
        vec![TypeExpr::Prim(PrimTy::Bool)],
        int(),
        2,
        vec![
            Instr::JumpIfFalse {
                cond: Reg(0),
                target: CodeOffset(3),
            },
            k(1, 0),
            Instr::Jump {
                target: CodeOffset(4),
            },
            k(1, 1),
            call(1, 1, 1, 1),
            Instr::Return { src: Some(Reg(1)) },
        ],
    ));
    m.functions.push(func(
        "g",
        vec![int()],
        int(),
        1,
        vec![Instr::Return { src: Some(Reg(0)) }],
    ));
    let t = [Value::Bool(true)];
    let (ok, total, integrated, proven) = metered_unproven(&m, &t, 7);
    assert_eq!((ok, total), (Ok(Value::Int(1)), 7));
    assert_eq!(integrated.0, 1, "the call took an integrated path");
    assert_eq!(
        proven.0, 0,
        "the call took the checked integrated path, not the proven one"
    );
    for budget in 0..7 {
        let (r, ended, _, _) = metered_unproven(&m, &t, budget);
        assert_eq!(
            (r, ended),
            (Err(VmError::StepBudgetExceeded { max: budget }), budget + 1),
            "budget {budget}"
        );
    }
}

#[test]
fn the_step_counter_is_exact_through_the_checked_integrated_return() {
    // main(c: Bool) calls g(c); g(c: Bool) -> Int returns 1 or "s" (a join: the return is unprovable, so it is the
    // checked integrated `Return`, not `ReturnFast`). With c = true: Move 1, Call 1 + argc 1, JumpIfFalse 1,
    // LoadConst 1, Jump 1, g's Return 1, main's Return 1 (general) = 8; budget 6 fails at g's return.
    let mut m = BytecodeModule::new();
    m.consts.intern(Const::Int(1));
    m.consts.intern(Const::Str("s".into()));
    m.functions.push(func(
        "main",
        vec![TypeExpr::Prim(PrimTy::Bool)],
        int(),
        2,
        vec![
            Instr::Move {
                dst: Reg(1),
                src: Reg(0),
            },
            call(1, 1, 1, 0),
            Instr::Return { src: Some(Reg(0)) },
        ],
    ));
    m.functions.push(func(
        "g",
        vec![TypeExpr::Prim(PrimTy::Bool)],
        int(),
        2,
        vec![
            Instr::JumpIfFalse {
                cond: Reg(0),
                target: CodeOffset(3),
            },
            k(1, 0),
            Instr::Jump {
                target: CodeOffset(4),
            },
            k(1, 1),
            Instr::Return { src: Some(Reg(1)) },
        ],
    ));
    let t = [Value::Bool(true)];
    let (ok, total, integrated, proven) = metered_unproven(&m, &t, 8);
    assert_eq!((ok, total), (Ok(Value::Int(1)), 8));
    assert_eq!(
        integrated.1, 1,
        "g's return took an integrated path (main's, the entry's, is general)"
    );
    assert_eq!(
        proven.1, 0,
        "the return took the checked integrated path, not the proven one"
    );
    for budget in 0..8 {
        let (r, ended, _, _) = metered_unproven(&m, &t, budget);
        assert_eq!(
            (r, ended),
            (Err(VmError::StepBudgetExceeded { max: budget }), budget + 1),
            "budget {budget}"
        );
    }
}

#[test]
fn an_error_in_a_superinstructions_second_part_reports_that_parts_pc() {
    // main(x: Int) -> Int: pc 0 LoadConst r1 <- 1; pc 1 r2 = r0 + r1; pc 2 Return r2. Load-time fusion runs pc 0-1 as
    // one `IntOpK`; its addition overflows at x = i64::MAX, and the error carries the addition's own pc (1), exactly as
    // the unfused instructions would. The same program without the fusable pattern (the constant in a register loaded
    // at pc 0, the addition at pc 2, after a Move at pc 1) reports pc 2: the pc is the failing instruction's, fused or not.
    let mut m = BytecodeModule::new();
    m.consts.intern(Const::Int(1));
    m.functions.push(func(
        "main",
        vec![int()],
        int(),
        3,
        vec![
            k(1, 0),
            Instr::IntArith {
                op: pura_bytecode::NumBinOp::Add,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            Instr::Return { src: Some(Reg(2)) },
        ],
    ));
    for lim in [Limits::default(), steps(1_000)] {
        assert_eq!(
            exec(&m, &[Value::Int(i64::MAX)], &lim).0,
            Err(VmError::IntOverflow { func: 0, pc: 1 })
        );
        assert_eq!(exec(&m, &[Value::Int(41)], &lim).0, Ok(Value::Int(42)));
    }
    let mut u = BytecodeModule::new();
    u.consts.intern(Const::Int(1));
    u.functions.push(func(
        "main",
        vec![int()],
        int(),
        4,
        vec![
            k(1, 0),
            Instr::Move {
                dst: Reg(3),
                src: Reg(1),
            },
            Instr::IntArith {
                op: pura_bytecode::NumBinOp::Add,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(3),
            },
            Instr::Return { src: Some(Reg(2)) },
        ],
    ));
    for lim in [Limits::default(), steps(1_000)] {
        assert_eq!(
            exec(&u, &[Value::Int(i64::MAX)], &lim).0,
            Err(VmError::IntOverflow { func: 0, pc: 2 })
        );
    }
}

#[test]
fn a_proven_return_without_references_releases_its_frames_register_accounting() {
    // Production fast paths (no shadow re-checks): main(x) calls g twice, each a proven CallFast/ReturnFast whose
    // function holds no reference (the return skips the window visit and releases only the frame's accounting).
    // Under a total-register limit that fits main plus one g frame exactly (2 + 1), the second call is admitted only if
    // the first return released g's registers from the aggregate count; a leaked count would refuse it with
    // `TotalFrameRegistersExceeded`.
    NO_SHADOW.with(|c| c.set(true));
    let mut m = BytecodeModule::new();
    m.consts.intern(Const::Int(0));
    m.functions.push(func(
        "main",
        vec![int()],
        int(),
        2,
        vec![
            Instr::Move {
                dst: Reg(1),
                src: Reg(0),
            },
            call(1, 1, 1, 0),
            Instr::Move {
                dst: Reg(1),
                src: Reg(0),
            },
            call(1, 1, 1, 0),
            Instr::Return { src: Some(Reg(0)) },
        ],
    ));
    m.functions.push(func(
        "g",
        vec![int()],
        int(),
        1,
        vec![Instr::Return { src: Some(Reg(0)) }],
    ));
    let lim = Limits {
        max_total_registers: 3,
        max_frame_registers: 3,
        ..Limits::default()
    };
    PROVEN.with(|c| c.set((0, 0)));
    let (r, n) = exec(&m, &[Value::Int(7)], &lim);
    let p = PROVEN.with(std::cell::Cell::get);
    NO_SHADOW.with(|c| c.set(false));
    assert_eq!(r, Ok(Value::Int(7)));
    assert_eq!(
        n,
        (2, 2),
        "both calls and both non-entry returns ran integrated"
    );
    assert!(p.1 >= 2, "the returns took the proven fast path: {p:?}");
    // One register less does not fit main plus a g frame: the limit is exact.
    let tight = Limits {
        max_total_registers: 2,
        max_frame_registers: 2,
        ..Limits::default()
    };
    NO_SHADOW.with(|c| c.set(true));
    let (r2, _) = exec(&m, &[Value::Int(7)], &tight);
    NO_SHADOW.with(|c| c.set(false));
    assert!(
        matches!(r2, Err(VmError::TotalFrameRegistersExceeded { .. })),
        "{r2:?}"
    );
}
