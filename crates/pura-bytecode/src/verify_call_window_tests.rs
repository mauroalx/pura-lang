//! The v7 call-window rule (overlapping register windows): soundness of the analysis (which reads are rejected with
//! `ReadAfterCallWindow` and which are not), its resource accounting at exact boundaries (module-wide work, cumulative
//! state including join replacements and coexisting temporaries), allocation-failure behaviour, and its cost on
//! adversarial shapes (huge declared register counts, large operand lists, high fan-out, repeated joins, loops).

use super::*;
use crate::{CodeOffset, ConstIdx, FuncIdx, FunctionChunk, Reg};

fn chunk(code: Vec<Instr>, regs: u32) -> FunctionChunk {
    let mut f = FunctionChunk::new("f", 0);
    f.num_registers = regs;
    f.code = code;
    f
}
fn call(base: u32, dst: u32) -> Instr {
    Instr::Call {
        func: FuncIdx(0),
        base: Reg(base),
        argc: 0,
        dst: Reg(dst),
        targs: vec![],
    }
}
fn k(dst: u32) -> Instr {
    Instr::LoadConst {
        dst: Reg(dst),
        k: ConstIdx(0),
    }
}
fn ret(r: u32) -> Instr {
    Instr::Return { src: Some(Reg(r)) }
}
fn jif(cond: u32, t: u32) -> Instr {
    Instr::JumpIfFalse {
        cond: Reg(cond),
        target: CodeOffset(t),
    }
}
fn jump(t: u32) -> Instr {
    Instr::Jump {
        target: CodeOffset(t),
    }
}
fn limits(work: u64, state: u64) -> VerifyLimits {
    VerifyLimits {
        max_fixpoint_work: work,
        max_state_entries: state,
        ..VerifyLimits::default()
    }
}
/// Runs the rule with a fresh module-wide work counter; returns (work, peak state units).
fn run(f: &FunctionChunk, lim: &VerifyLimits) -> Result<(u64, u64), VerifyError> {
    let mut work = 0;
    let st = call_window_rule(f, 0, lim, &mut work)?;
    Ok((work, st.peak))
}
fn rejected(pc: u32, reg: u32) -> Result<(u64, u64), VerifyError> {
    Err(VerifyError::ReadAfterCallWindow { func: 0, pc, reg })
}
fn ok(f: &FunctionChunk) {
    let r = run(f, &VerifyLimits::default());
    assert!(r.is_ok(), "{r:?}");
}

// ---- soundness ------------------------------------------------------------------------------------------------------

#[test]
fn a_register_at_or_above_the_window_is_invalidated_by_the_call() {
    for reg in [10u32, 11, 19] {
        let f = chunk(vec![k(reg), call(10, 5), ret(reg)], 20);
        assert_eq!(
            run(&f, &VerifyLimits::default()),
            rejected(2, reg),
            "r{reg}"
        );
    }
}

#[test]
fn the_result_registers_below_the_window_and_redefinitions_stay_valid() {
    // The result (inside the window or below it), registers below the base, and a register written after the call.
    ok(&chunk(vec![k(10), call(10, 10), ret(10)], 20));
    ok(&chunk(vec![k(10), call(10, 3), ret(3)], 20));
    ok(&chunk(vec![k(9), call(10, 10), ret(9)], 20));
    ok(&chunk(vec![k(12), call(10, 10), k(12), ret(12)], 20));
    // A register revived after a first call is invalidated again by a later call whose window starts at or below it
    // (the revived set is truncated at the new base), and kept if it lies below the later window.
    let f = chunk(vec![call(0, 0), k(12), call(10, 10), ret(12)], 20);
    assert_eq!(run(&f, &VerifyLimits::default()), rejected(3, 12));
    let f = chunk(
        vec![
            call(0, 0),
            k(12),
            call(12, 12),
            k(13),
            call(13, 13),
            ret(12),
        ],
        20,
    );
    ok(&f);
    // A later call with a higher base does not revive what an earlier, lower call invalidated.
    let f = chunk(vec![k(12), call(10, 10), call(15, 15), ret(12)], 20);
    assert_eq!(run(&f, &VerifyLimits::default()), rejected(3, 12));
}

#[test]
fn call_indirect_invalidates_and_its_result_lands_in_its_base_while_native_calls_do_not() {
    let ind = |base: u32, callee: u32| Instr::CallIndirect {
        base: Reg(base),
        argc: 0,
        callee: Reg(callee),
    };
    // The callee register below the window, the result in the base.
    ok(&chunk(vec![k(1), ind(10, 1), ret(10)], 20));
    let f = chunk(vec![k(1), k(11), ind(10, 1), ret(11)], 20);
    assert_eq!(run(&f, &VerifyLimits::default()), rejected(3, 11));
    let native = Instr::CallNative {
        native: crate::NativeIdx(0),
        base: Reg(10),
        argc: 1,
        dst: Reg(0),
    };
    ok(&chunk(vec![k(10), k(11), native, ret(11)], 20));
}

#[test]
fn reads_in_every_operand_position_are_checked() {
    // A record built from an invalidated register (a non-first operand position) is rejected.
    let rec = Instr::NewRecord {
        dst: Reg(0),
        ty: crate::TypeRef::Instance(0),
        field_regs: vec![Reg(1), Reg(12)],
    };
    let f = chunk(vec![k(1), k(12), call(10, 10), rec, ret(0)], 20);
    assert_eq!(run(&f, &VerifyLimits::default()), rejected(3, 12));
    // The arguments of a later call are reads too.
    let c = Instr::Call {
        func: FuncIdx(0),
        base: Reg(12),
        argc: 1,
        dst: Reg(0),
        targs: vec![],
    };
    let f = chunk(vec![k(12), call(10, 10), c, ret(0)], 20);
    assert_eq!(run(&f, &VerifyLimits::default()), rejected(2, 12));
    // A `Move` source, a branch condition, a field write's value, an indirect call's callee.
    let after = |i: Instr| {
        chunk(
            vec![k(0), k(12), call(10, 10), i, Instr::Return { src: None }],
            20,
        )
    };
    for (i, what) in [
        (
            Instr::Move {
                dst: Reg(0),
                src: Reg(12),
            },
            "Move src",
        ),
        (jif(12, 4), "JumpIfFalse cond"),
        (
            Instr::SetField {
                target: Reg(0),
                field_idx: 0,
                value: Reg(12),
            },
            "SetField value",
        ),
        (
            Instr::CallIndirect {
                base: Reg(14),
                argc: 0,
                callee: Reg(12),
            },
            "CallIndirect callee",
        ),
    ] {
        assert_eq!(
            run(&after(i), &VerifyLimits::default()),
            rejected(3, 12),
            "{what}"
        );
    }
}

#[test]
fn joins_require_validity_on_every_path_and_loops_are_checked_around_back_edges() {
    // if c { call base 10 } ; read r12  -> rejected (invalidated on one path)
    let f = chunk(vec![k(0), k(12), jif(0, 4), call(10, 10), ret(12)], 20);
    assert_eq!(run(&f, &VerifyLimits::default()), rejected(4, 12));
    // ... redefined on the calling path before the join -> valid.
    ok(&chunk(
        vec![k(0), k(12), jif(0, 5), call(10, 10), k(12), ret(12)],
        20,
    ));
    // A loop whose body calls: the register read at the head is invalidated around the back edge.
    let f = chunk(
        vec![
            k(0),
            k(12),
            jif(0, 6),
            Instr::Move {
                dst: Reg(1),
                src: Reg(12),
            },
            call(10, 10),
            jump(2),
            Instr::Return { src: None },
        ],
        20,
    );
    assert_eq!(run(&f, &VerifyLimits::default()), rejected(3, 12));
}

#[test]
fn a_join_keeps_a_register_only_if_it_is_valid_on_both_paths() {
    // Both paths call at base 10; only one redefines r12 afterwards. After the join r12 is valid on one path only, so
    // a read of it is rejected; a register redefined on both paths stays valid.
    let one_side = chunk(
        vec![
            k(0),
            jif(0, 5),
            call(10, 10),
            k(12),
            jump(6),
            call(10, 10),
            ret(12),
        ],
        20,
    );
    assert_eq!(run(&one_side, &VerifyLimits::default()), rejected(6, 12));
    let both = chunk(
        vec![
            k(0),
            jif(0, 5),
            call(10, 10),
            k(12),
            jump(7),
            call(10, 10),
            k(12),
            ret(12),
        ],
        20,
    );
    ok(&both);
}

#[test]
fn a_block_ends_after_every_return_so_dead_code_after_it_is_not_analysed() {
    // The read of r5 after the return is unreachable: it must not be checked against the state after the call (which
    // invalidated r5). A `Return` has no successors, so the block ends there only through the leader marked after it.
    ok(&chunk(vec![call(0, 0), ret(0), ret(5)], 6));
    // The same read reachable (jumped to) is rejected.
    let f = chunk(vec![k(0), call(1, 1), jif(0, 4), ret(0), ret(5)], 6);
    assert_eq!(run(&f, &VerifyLimits::default()), rejected(4, 5));
}

#[test]
fn the_highest_register_index_is_handled_without_a_sentinel_collision() {
    // r(u32::MAX) is a real register: valid before any call (the no-call floor is 2^32, above every index), invalidated
    // by a call at a lower base, revived by a write.
    let top = u32::MAX;
    ok(&chunk(vec![k(top), ret(top)], u32::MAX));
    let f = chunk(vec![k(top), call(0, 0), ret(top)], u32::MAX);
    assert_eq!(run(&f, &VerifyLimits::default()), rejected(2, top));
    ok(&chunk(vec![call(0, 0), k(top), ret(top)], u32::MAX));
}

// ---- resources ------------------------------------------------------------------------------------------------------

#[test]
fn state_does_not_grow_with_declared_registers() {
    // `num_registers = u32::MAX`, registers far below and far above a call: a few units of work and state (a dense
    // per-instruction bitset proportional to `num_registers` would need ~1 GiB here).
    let f = chunk(vec![k(5), k(3_000_000_000), call(10, 10), ret(5)], u32::MAX);
    let (work, peak) = run(&f, &limits(64, 64)).unwrap();
    // (The peak includes the per-function tables and the first arena spine reservation.)
    assert!(work <= 32 && peak <= 32, "work {work}, peak {peak}");
}

/// A call at base 10 first (floor 10), then `defs` registers revived above it, then a loop whose body calls again
/// and joins back at the head.
fn revived_loop(defs: u32) -> FunctionChunk {
    let mut code = vec![k(0), call(10, 10)];
    for r in 20..20 + defs {
        code.push(k(r));
    }
    let head = code.len() as u32;
    code.push(jif(0, head + 4));
    code.push(call(10, 10));
    code.push(k(0));
    code.push(jump(head));
    code.push(Instr::Return { src: None });
    chunk(code, 20 + defs)
}

#[test]
fn exhausted_budgets_refuse_exactly_at_the_boundary() {
    let f = revived_loop(200);
    let (work, peak) = run(&f, &VerifyLimits::default()).unwrap();
    // The revived set is what costs: compared with the same shape without the 200 definitions above the call, the
    // loop-head state (and the states joined into it) hold the 200 registers, and every visit of the loop copies them.
    let (work0, peak0) = run(&revived_loop(0), &VerifyLimits::default()).unwrap();
    assert!(peak >= peak0 + 2 * 200 * 4 / 16, "peak {peak} vs {peak0}");
    assert!(work >= work0 + 3 * 200, "work {work} vs {work0}");
    assert_eq!(
        run(&f, &limits(work - 1, u64::MAX)),
        Err(VerifyError::ResourceLimitExceeded {
            what: "call-window analysis work"
        })
    );
    assert_eq!(
        run(&f, &limits(u64::MAX, peak - 1)),
        Err(VerifyError::ResourceLimitExceeded {
            what: "call-window analysis state"
        })
    );
    assert_eq!(run(&f, &limits(work, peak)).unwrap(), (work, peak));
}

#[test]
fn states_grown_and_replaced_by_joins_are_counted_cumulatively() {
    // Path A reaches the join J first with no call (everything valid, empty revived set); path B calls at base 0 and
    // then defines `defs` registers, so the join at J lowers the floor to 0 and REPLACES J's state with one holding the
    // `defs` registers (valid on both sides). The replacement counts on top of the first adoption (never credited
    // back): compared with the same code where path B defines the registers BEFORE its call (J's join then stores an
    // empty set), the stored total is larger by at least the `defs` entries.
    let defs = 300u32;
    let shape = |defs_after_call: bool| {
        let mut code = vec![k(0), jif(0, 0)];
        if !defs_after_call {
            for r in 1..=defs {
                code.push(k(r));
            }
        }
        code.push(call(0, 0));
        if defs_after_call {
            for r in 1..=defs {
                code.push(k(r));
            }
        }
        let j = code.len() as u32;
        code[1] = jif(0, j);
        for _ in 0..50 {
            code.push(Instr::Move {
                dst: Reg(1),
                src: Reg(0),
            });
        }
        code.push(ret(0));
        chunk(code, defs + 1)
    };
    let stats = |f: &FunctionChunk| {
        let mut w = 0;
        (
            call_window_rule(f, 0, &VerifyLimits::default(), &mut w).unwrap(),
            w,
        )
    };
    let (after, work) = stats(&shape(true));
    let (before, _) = stats(&shape(false));
    assert!(
        after.stored >= before.stored + u64::from(defs) * 4 / 16,
        "{after:?} vs {before:?}"
    );
    let f = shape(true);
    assert_eq!(
        run(&f, &limits(u64::MAX, after.peak - 1)),
        Err(VerifyError::ResourceLimitExceeded {
            what: "call-window analysis state"
        })
    );
    assert!(run(&f, &limits(work, after.peak)).is_ok());
}

#[test]
fn a_join_counts_its_result_buffer_together_with_the_coexisting_output_state() {
    // A loop whose body defines one more register: the back edge brings a different view, so the join at the head
    // merges both sets into a buffer reserved for both (`>= 2 * defs` entries), checked on top of the stored states
    // together with the block's working state. The peak is reached there; one unit less refuses before it allocates.
    // (An unchanged back edge would be the same view: an O(1) join, no buffer.)
    let defs = 400u32;
    let mut code = vec![k(0), call(0, 0)];
    for r in 1..=defs {
        code.push(k(r));
    }
    let head = code.len() as u32;
    code.push(jif(0, head + 3));
    code.push(k(defs + 1));
    code.push(jump(head));
    code.push(ret(1));
    let f = chunk(code, defs + 2);
    let mut work = 0;
    let st = call_window_rule(&f, 0, &VerifyLimits::default(), &mut work).unwrap();
    let peak = st.peak;
    assert!(peak >= st.stored + 2 * u64::from(defs) * 4 / 16, "{st:?}");
    assert_eq!(
        run(&f, &limits(u64::MAX, peak - 1)),
        Err(VerifyError::ResourceLimitExceeded {
            what: "call-window analysis state"
        })
    );
}

#[test]
fn a_join_of_the_very_same_view_is_constant_work() {
    // `M` branches whose target is the next instruction, after a call that leaves `d` revived registers: each join is
    // the same view (O(1)), so the work grows with `M`, not `M * d`.
    let work_for = |m: u32| {
        let d = 2_000u32;
        let mut code = vec![call(0, 0)];
        for r in 1..=d {
            code.push(k(r));
        }
        for _ in 0..m {
            let here = code.len() as u32;
            code.push(jif(1, here + 1));
        }
        code.push(ret(0));
        run(&chunk(code, d + 1), &VerifyLimits::default())
            .unwrap()
            .0
    };
    let (a, b) = (work_for(1_000), work_for(2_000));
    assert!(b - a < 20 * 1_000, "{a} {b}");
}

#[test]
fn work_is_charged_to_the_module_wide_counter() {
    // The same function twice against one counter: each fits alone, the pair is refused in aggregate.
    let f = revived_loop(50);
    let (w, _) = run(&f, &VerifyLimits::default()).unwrap();
    let lim = limits(2 * w - 1, u64::MAX);
    let mut work = 0;
    assert!(call_window_rule(&f, 0, &lim, &mut work).is_ok());
    assert_eq!(work, w);
    assert_eq!(
        call_window_rule(&f, 1, &lim, &mut work),
        Err(VerifyError::ResourceLimitExceeded {
            what: "call-window analysis work"
        })
    );
}

#[test]
fn straight_line_work_is_quasi_linear_in_the_definitions_after_a_call() {
    // The compiler's ordinary shape (the regression the per-instruction-state design had): a call at base 0 first, then
    // `d` distinct definitions above it, then a record reading all of them. One block: the state is carried in place,
    // so the work is `O(d log d)`, not `O(d^2)` — doubling `d` costs a little over twice the work.
    let work_for = |d: u32| {
        let mut code = vec![call(0, 0)];
        for r in 1..=d {
            code.push(k(r));
        }
        code.push(Instr::NewRecord {
            dst: Reg(0),
            ty: crate::TypeRef::Instance(0),
            field_regs: (1..=d).map(Reg).collect(),
        });
        code.push(ret(0));
        run(&chunk(code, d + 1), &VerifyLimits::default()).unwrap()
    };
    let (a, pa) = work_for(2_000);
    let (b, pb) = work_for(4_000);
    assert!(b > 2 * a && b < 2 * a + a / 4, "{a} {b}");
    // Each operand read pays its binary search: at least 4,000 x (1 + 12).
    assert!(b >= 4_000 * (1 + 12), "{b}");
    // The stored state is the tables only (one block, no successor): linear in the instruction count.
    assert!(pb < 2 * pa + 64, "{pa} {pb}");
    // A shape that would be quadratic under per-block copying — 6,700 definitions after a call — is far inside the
    // default budgets.
    let (w, p) = work_for(6_700);
    assert!(w < MAX_SUPPORTED_FIXPOINT_WORK / 100, "{w}");
    assert!(p < MAX_SUPPORTED_STATE_ENTRIES / 100, "{p}");
}

#[test]
fn many_calls_among_many_locals_stay_quasi_linear() {
    // `d` locals defined after a first call, then `c` further calls with bases above them, each followed by a read and
    // a write of locals: every call truncates at its partition point (`O(log d)`), never rescans the locals.
    let work_for = |c: u32| {
        let d = 2_000u32;
        let mut code = vec![call(0, 0)];
        for r in 1..=d {
            code.push(k(r));
        }
        for i in 0..c {
            code.push(call(d + 1, d + 1));
            code.push(Instr::Move {
                dst: Reg(1 + i % d),
                src: Reg(1 + (i * 7) % d),
            });
        }
        code.push(ret(0));
        run(&chunk(code, d + 2), &VerifyLimits::default())
            .unwrap()
            .0
    };
    let (a, b) = (work_for(5_000), work_for(10_000));
    let per_call = (b - a) / 5_000;
    assert!(per_call < 64, "per call {per_call} (a {a}, b {b})");
}

#[test]
fn high_fan_out_and_repeated_joins_stay_within_the_budgets_and_refuse_controlled() {
    // A dispatch with many arms, every arm joining at one target after its own call: repeated joins at one point.
    let arms = 2_000u32;
    let mut code = vec![k(0), k(5)];
    let disp = code.len();
    code.push(Instr::Return { src: None }); // placeholder
    let mut targets = Vec::new();
    for _ in 0..arms {
        targets.push(code.len() as u32);
        code.push(call(3, 3));
        code.push(jump(0)); // patched
    }
    let join = code.len() as u32;
    code.push(ret(0));
    for t in &targets {
        code[*t as usize + 1] = jump(join);
    }
    code[disp] = Instr::MatchDispatch {
        scrutinee: Reg(5),
        arms: targets
            .iter()
            .enumerate()
            .map(|(i, &t)| (i as u16, CodeOffset(t)))
            .collect(),
        default: CodeOffset(join),
    };
    let f = chunk(code, 10);
    let (work, peak) = run(&f, &VerifyLimits::default()).unwrap();
    assert!(work < 20 * f.code.len() as u64, "work {work}");
    assert_eq!(
        run(&f, &limits(work - 1, u64::MAX)),
        Err(VerifyError::ResourceLimitExceeded {
            what: "call-window analysis work"
        })
    );
    assert_eq!(
        run(&f, &limits(u64::MAX, peak - 1)),
        Err(VerifyError::ResourceLimitExceeded {
            what: "call-window analysis state"
        })
    );
}

#[test]
fn every_allocation_failure_is_a_controlled_refusal() {
    // Fail each reservation the rule makes in turn: each is the controlled allocation error, never a panic; once the
    // injection runs past the last reservation the analysis completes.
    let f = revived_loop(20);
    let mut failures = 0;
    for at in 0..10_000u64 {
        CW_FAIL_AT.with(|c| c.set(Some(at)));
        let r = run(&f, &VerifyLimits::default());
        let leftover = CW_FAIL_AT.with(|c| c.replace(None));
        match r {
            Err(VerifyError::ResourceLimitExceeded {
                what: "call-window analysis allocation",
            }) => failures += 1,
            Ok(_) => {
                assert!(
                    leftover.is_some(),
                    "completed although reservation {at} was to fail"
                );
                break;
            }
            other => panic!("reservation {at}: {other:?}"),
        }
    }
    // The per-function tables (4), the working state's growth and every adoption/join reservation.
    assert!(failures >= 6, "{failures}");
}

#[test]
fn defined_register_spot_checks() {
    // The full agreement with the type analysis's writes is a debug assertion on every verified instruction (all
    // verifier tests and the corpus run through it); these pin the convention-specific cases.
    assert_eq!(defined_register(&k(3)), Some(3));
    assert_eq!(defined_register(&call(1, 3)), Some(3));
    assert_eq!(
        defined_register(&Instr::CallIndirect {
            base: Reg(4),
            argc: 0,
            callee: Reg(1)
        }),
        Some(4),
        "an indirect call's result lands in its window base"
    );
    assert_eq!(
        defined_register(&Instr::SetField {
            target: Reg(3),
            field_idx: 0,
            value: Reg(1)
        }),
        None,
        "a field write does not define its target as a whole value"
    );
}

#[test]
fn the_full_verifier_charges_every_functions_rule_share_to_one_module_budget() {
    // A module of `n` identical functions (each with a call, so the rule has real work): the least accepted
    // `max_fixpoint_work` grows exactly linearly with `n` (one module-wide counter, no per-function reset), and one unit
    // less is refused by the call-window rule — the last analysis of the last function.
    fn module(n: usize) -> BytecodeModule {
        let mut m = BytecodeModule::new();
        m.consts.intern(crate::Const::Int(1));
        let mut main_f = chunk(vec![Instr::Return { src: None }], 0);
        main_f.name = "main".into();
        m.functions.push(main_f);
        for i in 0..n {
            let mut f = chunk(
                vec![
                    k(0),
                    k(1),
                    Instr::Call {
                        func: FuncIdx(0),
                        base: Reg(1),
                        argc: 0,
                        dst: Reg(1),
                        targs: vec![],
                    },
                    Instr::Return { src: None },
                ],
                2,
            );
            f.name = format!("f{i}");
            m.functions.push(f);
        }
        m
    }
    let reg = crate::NativeRegistry::new();
    let at = |m: &BytecodeModule, w: u64| {
        verify_with_limits(
            m,
            &reg,
            &VerifyLimits {
                max_fixpoint_work: w,
                ..VerifyLimits::default()
            },
        )
        .map(|_| ())
    };
    let least = |m: &BytecodeModule| {
        let (mut lo, mut hi) = (1u64, 1u64 << 20);
        assert!(at(m, hi).is_ok());
        while lo < hi {
            let mid = (lo + hi) / 2;
            if at(m, mid).is_ok() {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        hi
    };
    // The boundary evidence is one flat bitset for the whole module (`ceil(total / 64)` words): its charge is not
    // per function, so it is taken out before comparing.
    let net = |m: &BytecodeModule| least(m) - evidence_words(m);
    let w1 = net(&module(1));
    let w0 = net(&module(0));
    for n in [2usize, 8, 64] {
        let m = module(n);
        let w = least(&m);
        assert_eq!(
            w - evidence_words(&m) - w0,
            n as u64 * (w1 - w0),
            "n = {n}: aggregate work is linear"
        );
        assert_eq!(
            at(&m, w - 1),
            Err(VerifyError::ResourceLimitExceeded {
                what: "call-window analysis work"
            }),
            "n = {n}"
        );
    }
}

#[test]
fn the_documented_work_formula_is_charged_exactly() {
    // Derived by hand from the documented charges (not by running the rule); `s(len) = ceil(log2(len + 1))`.
    // One block (no control instruction before the return):
    //   leader pass 5; block visit 1                                                               = 6
    //   pc0 Call base 0: 1; call 1 + s(0); defines r0 >= floor 0: 1 + s(0), appended (shared tail 0) = 3 (9)
    //   pc1 r1 := k (len 1): 1; define 1 + s(1) = 2, appended                                       = 3 (12)
    //   pc2 r2 := k (len 2): 1; define 1 + s(2) = 3, appended                                       = 4 (16)
    //   pc3 NewRecord r0 <- r1, r2 (len 3): 1 + 2 * (1 + s(3) = 3); r0 already revived: 1 + s(3)    = 10 (26)
    //   pc4 Return r0 (len 3): 1 + 1 * (1 + 2)                                                      = 4 (30)
    //   block end: the owned tail (3 entries) is stored                                             = 3 (33)
    let code = vec![
        call(0, 0),
        k(1),
        k(2),
        Instr::NewRecord {
            dst: Reg(0),
            ty: crate::TypeRef::Instance(0),
            field_regs: vec![Reg(1), Reg(2)],
        },
        ret(0),
    ];
    let f = chunk(code, 3);
    assert_eq!(run(&f, &VerifyLimits::default()).unwrap().0, 33);
    assert_eq!(
        run(&f, &limits(32, u64::MAX)),
        Err(VerifyError::ResourceLimitExceeded {
            what: "call-window analysis work"
        })
    );
    // A definition inside a set the block already owns is a sorted insert paying the elements it shifts:
    //   leader 4; visit 1                                                 = 5
    //   pc0 Call base 0: 1 + (1 + 0) + define r0 (1 + 0), appended        = 3 (8)
    //   pc1 r2 := k (len 1): 1 + (1 + 1), appended                        = 3 (11)
    //   pc2 r1 := k (len 2): 1 + (1 + 2) + 1 shifted                      = 5 (16)
    //   pc3 Return r1 (len 3): 1 + (1 + 2)                                = 4 (20)
    //   block end: the owned set (3 entries) is stored as a tail          = 3 (23)
    let f = chunk(vec![call(0, 0), k(2), k(1), ret(1)], 3);
    assert_eq!(run(&f, &VerifyLimits::default()).unwrap().0, 23);
    // A definition inside a shared (stored) set takes ownership of the whole set, paying every element once:
    //   leader 5 (the jump makes pc 3 a leader)                           = 5
    //   block 0 visit 1; pc0 Call: 3; pc1 r2 := k: 3; pc2 Jump: 1; store tail (2); adopt pc3 (1) = 11 (16)
    //   block 3 visit 1; pc3 r1 := k (len 2): 1 + (1 + 2) + take 3        = 7; pc4 Return r1 (len 3): 4;
    //   store the owned set as a tail (3)                                 = 15 (31)
    let f = chunk(vec![call(0, 0), k(2), jump(3), k(1), ret(1)], 3);
    assert_eq!(run(&f, &VerifyLimits::default()).unwrap().0, 31);
    // Blocks, O(1) adoptions and a join (`1 + 2 * in + out`):
    //   leader pass 4                                                                          = 4
    //   block 0 visit 1; pc0 Call: 1 + (1 + 0) + define r0 (1 + 0) = 3; pc1 JumpIfFalse r0 (len 1):
    //   1 + (1 + 1) = 3; store the owned tail (1); adopt pc2: 1; adopt pc3: 1                   = 10 (14)
    //   block 2 visit 1; pc2 r1 := k (len 1): 1 + (1 + 1), appended after copying the shared tail (1);
    //   store the owned tail (2); join into pc3: 1 + 2 * 1 + 2 (keeps [0]: unchanged)          = 12 (26)
    //   block 3 visit 1; pc3 Return r0 (len 1): 1 + (1 + 1)                                    = 4 (30)
    let f = chunk(vec![call(0, 0), jif(0, 3), k(1), ret(0)], 2);
    assert_eq!(run(&f, &VerifyLimits::default()).unwrap().0, 30);
    assert_eq!(
        run(&f, &limits(29, u64::MAX)),
        Err(VerifyError::ResourceLimitExceeded {
            what: "call-window analysis work"
        })
    );
}

#[test]
fn definitions_inside_the_set_retain_one_copy_per_block_not_one_per_definition() {
    // A call at base 0, then `d` definitions in descending order (each one inside the set): the block owns the set
    // after the first and inserts in place, so the retained state is linear in `d` (one stored set at the block's
    // end), while the work pays the shifts (quadratic in `d`, charged).
    let stored_for = |d: u32| {
        let mut code = vec![call(0, 0), k(d)];
        for r in (1..d).rev() {
            code.push(k(r));
        }
        code.push(ret(0));
        let mut w = 0;
        call_window_rule(&chunk(code, d + 1), 0, &VerifyLimits::default(), &mut w).unwrap()
    };
    let (a, b) = (stored_for(1_000), stored_for(2_000));
    // Doubling `d` roughly doubles what is retained (tables + one set), never quadruples it.
    assert!(b.stored < 3 * a.stored, "{a:?} {b:?}");
    // At 4,000 descending definitions (the frame-size limit's order) the retained state is far below the budget.
    let c = stored_for(4_000);
    assert!(c.stored < MAX_SUPPORTED_STATE_ENTRIES / 100, "{c:?}");
}

#[test]
fn single_predecessor_blocks_share_the_state_instead_of_copying_it() {
    // A call at base 0, then `d` locals, then `g` guard blocks
    // (`if cond { return }`) that define nothing new. Adoptions and block starts share the vectors, so the cost is
    // linear in `d + g`, not `d * g`.
    let shape = |d: u32, g: u32| {
        let mut code = vec![call(0, 0)];
        for r in 1..=d {
            code.push(k(r));
        }
        for _ in 0..g {
            let here = code.len() as u32;
            code.push(jif(1, here + 2));
            code.push(ret(1));
        }
        code.push(ret(0));
        run(&chunk(code, d + 1), &VerifyLimits::default()).unwrap()
    };
    let (w1, p1) = shape(4_000, 1_000);
    let (w2, p2) = shape(4_000, 2_000);
    // Doubling the guards adds about 1,000 guards' constant work, not another 1,000 x 4,000.
    assert!(w2 - w1 < 50 * 1_000, "{w1} {w2}");
    assert!(p2 - p1 < 20 * 1_000, "{p1} {p2}");
    // A case that per-block copying would refuse (4,000 locals, 2,100 guards) is far inside the default budgets.
    let (w, p) = shape(4_000, 2_100);
    assert!(
        w < MAX_SUPPORTED_FIXPOINT_WORK / 100 && p < MAX_SUPPORTED_STATE_ENTRIES / 100,
        "{w} {p}"
    );
}

#[test]
fn a_replaced_non_empty_state_is_never_credited_back() {
    // A loop head first adopts 300 revived registers from the preheader; the back edge brings a state with only the
    // registers below the body's call base, so the join REPLACES a 300-entry state with a smaller one. Compared with
    // the same shape whose body call lies above every revived register (no replacement), the stored total grows by the
    // replacement's full reserved capacity (`in + out`): a design that credited the replaced 300 entries back would
    // fall short of that bound.
    let shape = |body_base: u32| {
        let mut code = vec![k(0), call(10, 10)];
        for r in 20..320 {
            code.push(k(r));
        }
        let head = code.len() as u32;
        code.push(jif(0, head + 3));
        code.push(call(body_base, body_base));
        code.push(jump(head));
        code.push(Instr::Return { src: None });
        chunk(code, 400)
    };
    let stored = |f: &FunctionChunk| {
        let mut w = 0;
        call_window_rule(f, 0, &VerifyLimits::default(), &mut w)
            .unwrap()
            .stored
    };
    let (replaced, kept) = (stored(&shape(170)), stored(&shape(390)));
    // The replacement at the head reserves 300 + 151 entries (its old state and the back edge's [10, 20..170)) and is
    // counted on top of the 300-entry state it replaces, which stays counted: at least (451 + 300) entries more than
    // the shape without the replacement. A design crediting the replaced state back would add only ~451 - 300.
    assert!(
        replaced >= kept + (451 + 300) * 4 / 16,
        "{replaced} vs {kept}"
    );
}
