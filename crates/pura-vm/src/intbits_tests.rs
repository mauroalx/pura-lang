//! The integer bit operation (`IntBits`) at the VM level, on hand-built verified modules. The operation has its own arm
//! in each simple-loop implementation (the simple window, in both frame views, and the switch window); these tests show
//! which arm ran through the path probe `exec::INTBITS_HITS`, and check each arm against an oracle independent of the
//! VM (Rust's own operators): results, the shift-count error at the operation's pc with the destination unchanged, the
//! runtime type check the verifier delegates at a join (`VmObligation::DynamicTypeCheck`), destination aliasing, and the
//! release of the value a destination held before the write, in both execution modes.

use pura_bytecode::{
    verify, BytecodeModule, CmpOp, CodeOffset, Const, ConstIdx, FuncIdx, FunctionChunk, Instr,
    IntBitsOp, NumBinOp, PrimTy, Reg, TypeExpr, ValTy, VmObligation,
};

use crate::exec::{INTBITS_HITS, INTBITS_SWITCH_WINDOW};
use crate::value::Value;
use crate::{Limits, NativeHost, VmError};

/// Path-probe index of the simple window's typed view (a frame of at most `frame::WIN` registers).
const TYPED: usize = 0;
/// Path-probe index of the simple window's checked view (a larger frame).
const CHECKED: usize = 1;

fn int() -> TypeExpr {
    TypeExpr::Prim(PrimTy::Int)
}

fn one_fn(code: Vec<Instr>, consts: &[Const], nregs: u32, params: Vec<TypeExpr>) -> BytecodeModule {
    let mut m = BytecodeModule::new();
    for c in consts {
        m.consts.intern(c.clone());
    }
    let mut f = FunctionChunk::new("f", params.len() as u16);
    f.params_ty = params;
    f.ret_ty = int();
    f.num_registers = nregs;
    f.code = code;
    m.functions.push(f);
    m
}

fn limits(metered: bool) -> Limits {
    if metered {
        Limits {
            steps: crate::StepPolicy::finite(1_000_000).expect("supported step budget"),
            ..Limits::default()
        }
    } else {
        Limits::default()
    }
}

/// Runs function 0 with `args`; returns the outcome and the bit operations each arm executed during the run.
fn exec(m: &BytecodeModule, args: &[Value], limits: &Limits) -> (Result<Value, VmError>, [u64; 5]) {
    let host = NativeHost::new();
    let reg = host.registry();
    let imp = crate::test_imported(m, &reg);
    let v = verify(&imp, &reg).expect("verifies");
    let mut out = std::io::sink();
    INTBITS_HITS.with(|c| c.set([0; 5]));
    let r = crate::exec::execute_value(&v, &host, FuncIdx(0), args, &mut out, limits);
    (r, INTBITS_HITS.with(std::cell::Cell::get))
}

/// `n` bit operations executed, all by the arm at probe index `arm`.
fn only(arm: usize, n: u64) -> [u64; 5] {
    let mut h = [0; 5];
    h[arm] = n;
    h
}

/// An operation and its oracle (`None`: an invalid shift count).
type Op = (IntBitsOp, fn(i64, i64) -> Option<i64>);

fn lc(dst: u32, k: u32) -> Instr {
    Instr::LoadConst {
        dst: Reg(dst),
        k: ConstIdx(k),
    }
}
fn bits(op: IntBitsOp, dst: u32, a: u32, b: u32) -> Instr {
    Instr::IntBits {
        op,
        dst: Reg(dst),
        a: Reg(a),
        b: Reg(b),
    }
}

fn shift(n: i64, f: fn(i64, u32) -> i64, a: i64) -> Option<i64> {
    u32::try_from(n).ok().filter(|n| *n < 64).map(|n| f(a, n))
}

const OPS: [Op; 6] = [
    (IntBitsOp::And, |a, b| Some(a & b)),
    (IntBitsOp::Or, |a, b| Some(a | b)),
    (IntBitsOp::Xor, |a, b| Some(a ^ b)),
    (IntBitsOp::Shl, |a, n| shift(n, i64::wrapping_shl, a)),
    (IntBitsOp::Shr, |a, n| shift(n, i64::wrapping_shr, a)),
    (IntBitsOp::UShr, |a, n| {
        shift(n, |a, n| ((a as u64) >> n) as i64, a)
    }),
];

/// Every operator over high-bit patterns and the shift boundaries (0, 63, and the invalid counts 64, 65, -1,
/// `i64::MIN`, `i64::MAX`), on both frame views of the simple window and in both execution modes, against Rust's
/// operators: each run executes exactly one bit operation, in the arm of its frame view, and an invalid count is the
/// controlled `ShiftCount` error at the operation's pc.
#[test]
fn every_operator_matches_rust_on_both_frame_views_and_modes() {
    let vals = [
        0i64,
        1,
        -1,
        5,
        -6,
        i64::MIN,
        i64::MAX,
        0x5555_5555_5555_5555,
        -0x5555_5555_5555_5556,
    ];
    let counts = [0i64, 1, 31, 32, 62, 63];
    let bad = [64i64, 65, -1, i64::MAX, i64::MIN];
    let mut checked = 0u32;
    for (op, oracle) in OPS {
        let rhs: Vec<i64> = if op.is_shift() {
            counts.iter().chain(bad.iter()).copied().collect()
        } else {
            vals.to_vec()
        };
        for &a in &vals {
            for &b in &rhs {
                for (nregs, arm) in [(4u32, TYPED), (300, CHECKED)] {
                    // Equal values share one interned constant.
                    let kb = u32::from(a != b);
                    let code = vec![
                        lc(0, 0),
                        lc(1, kb),
                        bits(op, 2, 0, 1),
                        Instr::Return { src: Some(Reg(2)) },
                    ];
                    let m = one_fn(code, &[Const::Int(a), Const::Int(b)], nregs, vec![]);
                    for metered in [false, true] {
                        let (r, hits) = exec(&m, &[], &limits(metered));
                        let what = format!("{op:?} {a} {b} nregs={nregs} metered={metered}");
                        assert_eq!(hits, only(arm, 1), "{what}");
                        match oracle(a, b) {
                            Some(w) => assert_eq!(r, Ok(Value::Int(w)), "{what}"),
                            None => assert!(
                                matches!(r, Err(VmError::ShiftCount { func: 0, pc: 2, .. })),
                                "{what}: {r:?}"
                            ),
                        }
                        checked += 1;
                    }
                }
            }
        }
    }
    assert!(checked > 1000, "{checked}");
}

/// A refused shift count does not write the destination: the destination holds a string, the shift fails at its pc,
/// and the string is still the register's value at teardown, released exactly once (nothing outlives the run). A write
/// of the failed result would have released the string early or replaced it.
#[test]
fn a_refused_shift_count_leaves_the_destination_unchanged() {
    for (nregs, arm) in [(4u32, TYPED), (300, CHECKED)] {
        let code = vec![
            lc(0, 0),
            lc(1, 1),
            lc(2, 2),
            bits(IntBitsOp::Shl, 2, 0, 1),
            Instr::Return { src: Some(Reg(0)) },
        ];
        let m = one_fn(
            code,
            &[Const::Int(41), Const::Int(64), Const::Str("kept".into())],
            nregs,
            vec![],
        );
        for metered in [false, true] {
            crate::exec::test_hooks::LAST_LIVE.with(|l| l.set(None));
            let (r, hits) = exec(&m, &[], &limits(metered));
            assert!(
                matches!(r, Err(VmError::ShiftCount { func: 0, pc: 3, .. })),
                "nregs={nregs} metered={metered}: {r:?}"
            );
            assert_eq!(hits, only(arm, 1));
            assert_eq!(
                crate::exec::test_hooks::LAST_LIVE.with(std::cell::Cell::get),
                Some(0),
                "released once, at teardown (nregs={nregs} metered={metered})"
            );
        }
    }
}

/// The destination may alias either operand, or both: `r0 := r0 op r1`, `r1 := r0 op r1`, `r0 := r0 op r0`, with
/// r0 = 0x0f0f and r1 = 4 (a valid shift count; 0x0f0f itself is an invalid one).
#[test]
fn the_destination_may_alias_either_operand() {
    let val = [0x0f0f_i64, 4];
    for (op, oracle) in OPS {
        for (dst, x, y) in [(0u32, 0u32, 1u32), (1, 0, 1), (0, 0, 0)] {
            let code = vec![
                lc(0, 0),
                lc(1, 1),
                bits(op, dst, x, y),
                Instr::Return {
                    src: Some(Reg(dst)),
                },
            ];
            let m = one_fn(code, &[Const::Int(val[0]), Const::Int(val[1])], 4, vec![]);
            let what = format!("{op:?} r{dst} := r{x} op r{y}");
            for metered in [false, true] {
                let (r, hits) = exec(&m, &[], &limits(metered));
                assert_eq!(hits, only(TYPED, 1), "{what}");
                match oracle(val[x as usize], val[y as usize]) {
                    Some(w) => assert_eq!(r, Ok(Value::Int(w)), "{what}"),
                    None => assert!(
                        matches!(r, Err(VmError::ShiftCount { func: 0, pc: 2, .. })),
                        "{what}: {r:?}"
                    ),
                }
            }
        }
    }
}

/// `f(cond)`: r1 is an `Int` (5) on one branch and a `Str` on the other; the bit operation reads the join in operand
/// position `a` or `b`. The verifier admits it with a `DynamicTypeCheck` obligation on that operand, so the VM's tag
/// check is required by the verification contract (not only defense in depth): the `Str` path must be a controlled
/// `TypeError` at the operation's pc, and the `Int` path must compute, on both frame views and in both modes.
#[test]
fn a_join_operand_is_checked_at_run_time_in_both_operand_positions() {
    for (pos_a, want) in [(false, 3i64 << 5), (true, 5i64 & 3)] {
        let op = if pos_a {
            IntBitsOp::And
        } else {
            IntBitsOp::Shl
        };
        let site = if pos_a {
            bits(op, 3, 1, 2)
        } else {
            bits(op, 3, 2, 1)
        };
        let code = vec![
            Instr::JumpIfFalse {
                cond: Reg(0),
                target: CodeOffset(3),
            },
            lc(1, 0),
            Instr::Jump {
                target: CodeOffset(4),
            },
            lc(1, 1),
            lc(2, 2),
            site,
            Instr::Return { src: Some(Reg(3)) },
        ];
        for (nregs, arm) in [(4u32, TYPED), (300, CHECKED)] {
            let m = one_fn(
                code.clone(),
                &[Const::Int(5), Const::Str("s".into()), Const::Int(3)],
                nregs,
                vec![TypeExpr::Prim(PrimTy::Bool)],
            );
            let host = NativeHost::new();
            let reg = host.registry();
            let imp = crate::test_imported(&m, &reg);
            let v = verify(&imp, &reg).expect("verifies with an obligation");
            assert!(
                v.obligations().iter().any(|o| matches!(
                    o,
                    VmObligation::DynamicTypeCheck {
                        func: 0,
                        pc: 5,
                        reg: 1,
                        expected: ValTy::Int
                    }
                )),
                "the join operand is a VM obligation: {:?}",
                v.obligations()
            );
            for metered in [false, true] {
                let what = format!("pos_a={pos_a} nregs={nregs} metered={metered}");
                let (ok, hits) = exec(&m, &[Value::Bool(true)], &limits(metered));
                assert_eq!(ok, Ok(Value::Int(want)), "{what}");
                assert_eq!(hits, only(arm, 1), "{what}");
                let (err, hits) = exec(&m, &[Value::Bool(false)], &limits(metered));
                assert_eq!(hits, only(arm, 1), "{what}");
                assert!(
                    matches!(
                        err,
                        Err(VmError::TypeError {
                            func: 0,
                            pc: 5,
                            expected: ValTy::Int,
                            found: ValTy::Str,
                        })
                    ),
                    "{what}: {err:?}"
                );
            }
        }
    }
}

/// The destination's previous value is released by the write: a string the bit operation overwrites (in `dst`, and
/// again in a register aliasing nothing) leaves no live object at teardown (a write that dropped the slot without
/// releasing would keep the string's count, and the object, alive). Both frame views, both modes.
#[test]
fn the_destination_previous_value_is_released_by_the_write() {
    for (nregs, arm) in [(5u32, TYPED), (300, CHECKED)] {
        let code = vec![
            lc(0, 0),
            lc(1, 1),
            lc(2, 2),
            bits(IntBitsOp::And, 2, 0, 1), // 6 & 3 = 2, overwriting r2's string
            lc(3, 2),
            bits(IntBitsOp::Xor, 3, 2, 0), // 2 ^ 6 = 4, overwriting r3's string
            Instr::Return { src: Some(Reg(3)) },
        ];
        let m = one_fn(
            code,
            &[Const::Int(6), Const::Int(3), Const::Str("s".into())],
            nregs,
            vec![],
        );
        for metered in [false, true] {
            crate::exec::test_hooks::LAST_LIVE.with(|l| l.set(None));
            let (r, hits) = exec(&m, &[], &limits(metered));
            assert_eq!(r, Ok(Value::Int(4)), "nregs={nregs} metered={metered}");
            assert_eq!(hits, only(arm, 2), "nregs={nregs} metered={metered}");
            assert_eq!(
                crate::exec::test_hooks::LAST_LIVE.with(std::cell::Cell::get),
                Some(0),
                "nothing outlives the run (nregs={nregs} metered={metered})"
            );
        }
    }
}

/// main() { return s(n0) } ; s(n) { if n == 0 { return 0 } ; h := (n << 3) op2 n ; return s(n - 1) + h }: a function
/// with a proven self call, so its entries run the switch window; each level runs two bit operations (pcs 5 and 6).
fn self_calling(n0: i64, op2: IntBitsOp) -> BytecodeModule {
    let call = |dst: u32, base: u32| Instr::Call {
        func: FuncIdx(1),
        base: Reg(base),
        argc: 1,
        dst: Reg(dst),
        targs: vec![],
    };
    let mut m = BytecodeModule::new();
    for c in [n0, 0, 1, 3] {
        m.consts.intern(Const::Int(c));
    }
    let mut main = FunctionChunk::new("main", 0);
    main.ret_ty = int();
    main.num_registers = 2;
    main.code = vec![lc(0, 0), call(1, 0), Instr::Return { src: Some(Reg(1)) }];
    m.functions.push(main);
    let mut s = FunctionChunk::new("s", 1);
    s.params_ty = vec![int()];
    s.ret_ty = int();
    s.num_registers = 6;
    s.code = vec![
        lc(1, 1),
        Instr::IntCmp {
            op: CmpOp::Eq,
            dst: Reg(2),
            a: Reg(0),
            b: Reg(1),
        },
        Instr::JumpIfFalse {
            cond: Reg(2),
            target: CodeOffset(4),
        },
        Instr::Return { src: Some(Reg(1)) },
        lc(3, 3),
        bits(IntBitsOp::Shl, 4, 0, 3),
        bits(op2, 4, 4, 0),
        lc(1, 2),
        Instr::IntArith {
            op: NumBinOp::Sub,
            dst: Reg(5),
            a: Reg(0),
            b: Reg(1),
        },
        call(5, 5),
        Instr::IntArith {
            op: NumBinOp::Add,
            dst: Reg(5),
            a: Reg(5),
            b: Reg(4),
        },
        Instr::Return { src: Some(Reg(5)) },
    ];
    m.functions.push(s);
    m
}

/// The switch window's arm: the bit operations of a self-calling function run there (probe), in both modes, with the
/// results of Rust's operators; every operation runs in exactly one arm.
#[test]
fn the_switch_window_runs_the_operation_of_a_self_calling_function() {
    let n0 = 20i64;
    for (op2, f) in [
        (IntBitsOp::Xor, (|a, b| a ^ b) as fn(i64, i64) -> i64),
        (IntBitsOp::Or, |a, b| a | b),
        (IntBitsOp::And, |a, b| a & b),
    ] {
        let want: i64 = (1..=n0).map(|n| f(n << 3, n)).sum();
        let m = self_calling(n0, op2);
        for metered in [false, true] {
            crate::exec::SWITCH_WINDOW_ENTRIES.with(|c| c.set(0));
            let (r, hits) = exec(&m, &[], &limits(metered));
            assert_eq!(r, Ok(Value::Int(want)), "{op2:?} metered={metered}");
            assert!(
                crate::exec::SWITCH_WINDOW_ENTRIES.with(std::cell::Cell::get) > 0,
                "the function runs the switch window"
            );
            assert!(
                hits[INTBITS_SWITCH_WINDOW] > 0,
                "the switch window's arm ran: {hits:?}"
            );
            assert_eq!(
                hits.iter().sum::<u64>(),
                2 * n0 as u64,
                "two per level, each in exactly one arm: {hits:?}"
            );
        }
    }
}

/// The switch window's arm refuses an invalid shift count at its pc: `n << x` with x = 64 at a deep level (the levels
/// above it ran the operation in the switch window), and x = 3 elsewhere.
#[test]
fn the_switch_windows_arm_refuses_an_invalid_count_at_its_pc() {
    let m = self_calling_join(10, 5, false, Const::Int(64));
    for metered in [false, true] {
        let (r, hits) = exec(&m, &[], &limits(metered));
        assert!(
            matches!(
                r,
                Err(VmError::ShiftCount {
                    func: 1,
                    pc: 10,
                    ..
                })
            ),
            "metered={metered}: {r:?}"
        );
        assert!(hits[INTBITS_SWITCH_WINDOW] >= 5, "{hits:?}");
    }
}

/// s(n) { if n == 0 { return 0 } ; x := if n == trig { bad } else { 3 } ; h := x & n (or n << x) ; return s(n - 1) + h }:
/// a self-calling function whose bit operation reads `x` in operand position `a` or `b`, in the switch window (`bad`
/// a `Str`: a join the verifier delegates; an `Int` 64: an invalid count at that level).
fn self_calling_join(n0: i64, trig: i64, pos_a: bool, bad: Const) -> BytecodeModule {
    let call = |dst: u32, base: u32| Instr::Call {
        func: FuncIdx(1),
        base: Reg(base),
        argc: 1,
        dst: Reg(dst),
        targs: vec![],
    };
    let mut m = BytecodeModule::new();
    // Distinct values, so that the constant indices are their positions.
    for c in [
        Const::Int(n0),
        Const::Int(0),
        Const::Int(1),
        Const::Int(3),
        Const::Int(trig),
        bad,
    ] {
        m.consts.intern(c);
    }
    let mut main = FunctionChunk::new("main", 0);
    main.ret_ty = int();
    main.num_registers = 2;
    main.code = vec![lc(0, 0), call(1, 0), Instr::Return { src: Some(Reg(1)) }];
    m.functions.push(main);
    let mut s = FunctionChunk::new("s", 1);
    s.params_ty = vec![int()];
    s.ret_ty = int();
    s.num_registers = 7;
    let eq = |a: u32, b: u32| Instr::IntCmp {
        op: CmpOp::Eq,
        dst: Reg(2),
        a: Reg(a),
        b: Reg(b),
    };
    s.code = vec![
        lc(1, 1),
        eq(0, 1),
        Instr::JumpIfFalse {
            cond: Reg(2),
            target: CodeOffset(4),
        },
        Instr::Return { src: Some(Reg(1)) },
        lc(6, 4),
        eq(0, 6),
        Instr::JumpIfFalse {
            cond: Reg(2),
            target: CodeOffset(9),
        },
        lc(3, 5),
        Instr::Jump {
            target: CodeOffset(10),
        },
        lc(3, 3),
        if pos_a {
            bits(IntBitsOp::And, 4, 3, 0)
        } else {
            bits(IntBitsOp::Shl, 4, 0, 3)
        },
        lc(1, 2),
        Instr::IntArith {
            op: NumBinOp::Sub,
            dst: Reg(5),
            a: Reg(0),
            b: Reg(1),
        },
        call(5, 5),
        Instr::IntArith {
            op: NumBinOp::Add,
            dst: Reg(5),
            a: Reg(5),
            b: Reg(4),
        },
        Instr::Return { src: Some(Reg(5)) },
    ];
    m.functions.push(s);
    m
}

/// The switch window's arm checks a join operand at run time in both operand positions: with the `Str` branch never
/// taken the result is Rust's; with it taken at a deep level the run is the controlled `TypeError` at the operation's
/// pc, after the levels above it ran the operation in the switch window.
#[test]
fn the_switch_windows_arm_checks_a_join_operand_in_both_positions() {
    let n0 = 10i64;
    for pos_a in [false, true] {
        let want: i64 = (1..=n0).map(|n| if pos_a { 3 & n } else { n << 3 }).sum();
        for metered in [false, true] {
            let what = format!("pos_a={pos_a} metered={metered}");
            let m = self_calling_join(n0, -7, pos_a, Const::Str("s".into()));
            let (r, hits) = exec(&m, &[], &limits(metered));
            assert_eq!(r, Ok(Value::Int(want)), "{what}");
            assert!(hits[INTBITS_SWITCH_WINDOW] > 0, "{what}: {hits:?}");
            let m = self_calling_join(n0, 5, pos_a, Const::Str("s".into()));
            let (r, hits) = exec(&m, &[], &limits(metered));
            assert!(
                matches!(
                    r,
                    Err(VmError::TypeError {
                        func: 1,
                        pc: 10,
                        expected: ValTy::Int,
                        found: ValTy::Str,
                    })
                ),
                "{what}: {r:?}"
            );
            assert!(hits[INTBITS_SWITCH_WINDOW] >= 5, "{what}: {hits:?}");
        }
    }
}

/// The same self-calling function with the operation at pc 10 replaced by an integer addition that overflows at the
/// same level (`n + i64::MAX`, n >= 1): a reference whose arm's precharged accounting is already established.
fn self_calling_overflow(n0: i64, trig: i64) -> BytecodeModule {
    let mut m = self_calling_join(n0, trig, false, Const::Int(i64::MAX));
    m.functions[1].code[10] = Instr::IntArith {
        op: NumBinOp::Add,
        dst: Reg(4),
        a: Reg(0),
        b: Reg(3),
    };
    m
}

/// The switch window's arm in the metered window's covered (precharged) blocks: with a large budget the shift-count
/// error is raised inside a covered block (path probes), and at **every** step budget up to past the failure the
/// outcome — the budget refusal with its bound, or the error with its function and pc — equals that of the reference
/// whose failing instruction is an integer addition overflowing at the same place. So the failure boundary (the
/// smallest budget that reaches the error, and the refusal one below it) is the reference's.
#[test]
fn the_switch_windows_arm_in_precharged_blocks_fails_at_the_references_boundary() {
    use crate::exec::{PRECHARGED_BLOCKS, PRECHARGED_BLOCK_ERRORS};
    let bits = self_calling_join(10, 5, false, Const::Int(64));
    let arith = self_calling_overflow(10, 5);
    let class = |r: &Result<Value, VmError>| match r {
        Err(VmError::StepBudgetExceeded { max }) => format!("budget {max}"),
        Err(VmError::ShiftCount { func, pc, .. } | VmError::IntOverflow { func, pc }) => {
            format!("error {func}:{pc}")
        }
        other => format!("unexpected {other:?}"),
    };
    let budget = |n: u64| Limits {
        steps: crate::StepPolicy::finite(n).expect("supported step budget"),
        ..Limits::default()
    };
    // Large budget: the error is raised inside a covered block of the switch window.
    PRECHARGED_BLOCKS.with(|c| c.set(0));
    PRECHARGED_BLOCK_ERRORS.with(|c| c.set(0));
    let (r, hits) = exec(&bits, &[], &budget(1_000_000));
    let steps_bits = crate::exec::test_hooks::last_steps();
    assert_eq!(class(&r), "error 1:10", "{r:?}");
    assert!(hits[INTBITS_SWITCH_WINDOW] >= 5, "{hits:?}");
    assert!(
        PRECHARGED_BLOCKS.with(std::cell::Cell::get) > 0,
        "covered blocks ran"
    );
    assert_eq!(
        PRECHARGED_BLOCK_ERRORS.with(std::cell::Cell::get),
        1,
        "the error left a covered block"
    );
    // The steps charged through the failing instruction equal the reference's (the covered block's steps through it).
    let (ra, _) = exec(&arith, &[], &budget(1_000_000));
    assert_eq!(class(&ra), "error 1:10", "{ra:?}");
    assert_eq!(
        steps_bits,
        crate::exec::test_hooks::last_steps(),
        "steps at the error"
    );
    // Every budget: the same outcome as the reference; the boundary is found and crossed.
    let mut first_error = None;
    for n in 1..=400u64 {
        let (rb, _) = exec(&bits, &[], &budget(n));
        let sb = crate::exec::test_hooks::last_steps();
        let (ra, _) = exec(&arith, &[], &budget(n));
        let sa = crate::exec::test_hooks::last_steps();
        assert_eq!((class(&rb), sb), (class(&ra), sa), "budget {n}");
        if first_error.is_none() && class(&rb).starts_with("error") {
            first_error = Some(n);
        }
    }
    let b = first_error.expect("the failure boundary is inside the swept range");
    let (below, _) = exec(&bits, &[], &budget(b - 1));
    assert_eq!(
        class(&below),
        format!("budget {}", b - 1),
        "refused one below the boundary"
    );
}
