//! The dataflow analysis by basic blocks: propagation within and across blocks, joins, loops, unreachable code, and the
//! two resource meters (work and retained state), each tested at its exact boundary.

use super::*;
use crate::{CodeOffset, Const, ConstIdx, FunctionChunk, NumBinOp, Reg};

const INT: ConstIdx = ConstIdx(0);
const BOOL: ConstIdx = ConstIdx(1);

fn module(code: Vec<Instr>, num_registers: u32) -> BytecodeModule {
    let mut m = BytecodeModule::new();
    m.consts.intern(Const::Int(1));
    m.consts.intern(Const::Bool(true));
    let mut f = FunctionChunk::new("f", 0);
    f.num_registers = num_registers;
    f.code = code;
    m.functions.push(f);
    m
}

fn check(m: &BytecodeModule, limits: &VerifyLimits) -> Result<(), VerifyError> {
    verify_with_limits(m, &NativeRegistry::new(), limits).map(|_| ())
}

fn ok(m: &BytecodeModule) -> Result<(), VerifyError> {
    check(m, &VerifyLimits::default())
}

fn load(dst: u32, k: ConstIdx) -> Instr {
    Instr::LoadConst { dst: Reg(dst), k }
}

fn add(dst: u32, a: u32, b: u32) -> Instr {
    Instr::IntArith {
        op: NumBinOp::Add,
        dst: Reg(dst),
        a: Reg(a),
        b: Reg(b),
    }
}

fn jif(cond: u32, target: u32) -> Instr {
    Instr::JumpIfFalse {
        cond: Reg(cond),
        target: CodeOffset(target),
    }
}

fn jump(target: u32) -> Instr {
    Instr::Jump {
        target: CodeOffset(target),
    }
}

const RET: Instr = Instr::Return { src: None };

fn uninit(pc: u32, reg: u32) -> Result<(), VerifyError> {
    Err(VerifyError::UseOfUninitializedRegister { func: 0, pc, reg })
}

/// The state-operation cost rules of the contract, applied to a working state independently of the implementation:
/// a first write creates a one-entry base (1); a uniquely owned base takes a write in place (1 + entries moved, plus
/// every entry when it is full and grows by half again, at least 4) when at most 32 entries move, and otherwise chains
/// it (1); a shared state chains (1); the change that would make a chain 32 long flattens it (1 + 2 x (entries +
/// chain)) into a uniquely owned base with room for that change. Writes are of new registers; `moved(len)` gives how
/// many entries each one moves. Returns the total cost and the state's (entries, capacity, chain).
fn model_writes(
    n: u64,
    shared_start: Option<u64>,
    moved: impl Fn(u64) -> u64,
) -> (u64, u64, u64, u64) {
    // (entries, capacity, chain, unique base?)
    let (mut len, mut cap, mut depth, mut unique) = match shared_start {
        None => (0u64, 0u64, 0u64, false),
        Some(l) => (l, l, 0, false),
    };
    let mut cost = 0;
    for _ in 0..n {
        if len == 0 && shared_start.is_none() && cap == 0 {
            cost += 1;
            (len, cap, unique) = (1, 1, true);
            continue;
        }
        let shift = moved(len);
        // In place only when at most 32 entries move (the flattening interval); otherwise chained.
        if unique && depth == 0 && shift <= 32 {
            if len == cap {
                cost += len;
                cap += (cap / 2).max(4);
            }
            cost += 1 + shift;
            len += 1;
        } else if depth + 1 < 32 {
            cost += 1;
            depth += 1;
            len += 1;
            unique = false;
        } else {
            cost += 1 + 2 * (len + depth);
            len += 1;
            cap = len;
            depth = 0;
            unique = true;
        }
    }
    (cost, len, cap, depth)
}

#[test]
fn blocks_start_at_the_entry_at_every_target_and_after_every_branch() {
    let code = vec![
        load(0, BOOL), // 0
        jif(0, 4),     // 1: successors 2, 4
        load(1, INT),  // 2
        jump(5),       // 3
        load(1, INT),  // 4
        RET,           // 5
        RET,           // 6: unreachable
    ];
    let b = Blocks::new(&code, vec![true; code.len()]);
    assert_eq!(b.leader, vec![true, false, true, false, true, true, true]);
    assert_eq!(
        (b.last(0), b.last(2), b.last(4), b.last(5), b.last(6)),
        (1, 3, 4, 5, 6)
    );
}

#[test]
fn a_write_reaches_later_reads_of_its_block_and_of_every_block_it_flows_into() {
    // r0 is written at the start; it is read in the same block, after a jump and after a join.
    let m = module(
        vec![
            load(0, INT),  // 0
            add(1, 0, 0),  // 1: same block
            load(2, BOOL), // 2
            jif(2, 6),     // 3
            add(3, 0, 1),  // 4: fall-through block
            jump(7),       // 5
            add(3, 1, 0),  // 6: target block
            add(4, 3, 0),  // 7: join of 5 and 6
            RET,
        ],
        5,
    );
    assert_eq!(ok(&m), Ok(()));
}

#[test]
fn a_read_before_the_write_of_its_own_block_is_rejected() {
    // The state is rebuilt instruction by instruction inside a block: r1 is not initialized at pc 1.
    let m = module(vec![load(0, INT), add(2, 1, 0), load(1, INT), RET], 3);
    assert_eq!(ok(&m), uninit(1, 1));
}

#[test]
fn a_register_written_on_one_branch_only_is_uninitialized_after_the_join() {
    let m = module(
        vec![
            load(0, BOOL), // 0
            jif(0, 3),     // 1
            load(1, INT),  // 2: then-branch writes r1, falls through into the join
            add(2, 1, 1),  // 3: join (target of 1, fall-through of 2) reads r1
            RET,
        ],
        3,
    );
    assert_eq!(ok(&m), uninit(3, 1));
    // Written on both paths: accepted.
    let m = module(
        vec![
            load(0, BOOL),
            jif(0, 4),
            load(1, INT),
            jump(5),
            load(1, INT),
            add(2, 1, 1),
            RET,
        ],
        3,
    );
    assert_eq!(ok(&m), Ok(()));
}

#[test]
fn types_that_disagree_at_a_join_are_merged_not_assumed() {
    // r1 is an Int on one path and a Bool on the other. The join makes it `Unknown`: a typed read of it is not rejected
    // statically (it keeps the VM's run-time tag check), exactly as before the analysis worked by blocks. What the
    // join must not do is drop the register: it is initialized on both paths.
    let m = module(
        vec![
            load(0, BOOL),
            jif(0, 4),
            load(1, INT),
            jump(5),
            load(1, BOOL),
            add(2, 1, 1),
            RET,
        ],
        3,
    );
    assert_eq!(ok(&m), Ok(()));
}

#[test]
fn a_loop_header_meets_the_entry_path_and_the_back_edge() {
    // r1 is written only in the loop body: on the entry path it is uninitialized at the header.
    let m = module(
        vec![
            load(0, BOOL), // 0
            add(2, 1, 1),  // 1: header reads r1
            load(1, INT),  // 2
            jif(0, 1),     // 3: back edge to the header
            RET,           // 4
        ],
        3,
    );
    assert_eq!(ok(&m), uninit(1, 1));
    // A register initialized before the loop and on its back edge is initialized at the header.
    let m = module(
        vec![
            load(0, BOOL), // 0
            load(1, INT),  // 1
            add(2, 1, 1),  // 2: header reads r1
            load(1, INT),  // 3
            jif(0, 2),     // 4: back edge
            RET,
        ],
        3,
    );
    assert_eq!(ok(&m), Ok(()));
}

#[test]
fn unreachable_code_is_checked_structurally_but_not_by_the_dataflow() {
    // An unreachable block reading an uninitialized register is accepted ...
    let m = module(vec![RET, add(1, 0, 0), RET], 2);
    assert_eq!(ok(&m), Ok(()));
    // ... but an unreachable instruction naming a register outside the frame is rejected.
    let m = module(vec![RET, add(5, 0, 0), RET], 2);
    assert!(
        matches!(ok(&m), Err(VerifyError::RegisterOutOfFrame { pc: 1, .. })),
        "{:?}",
        ok(&m)
    );
}

fn straight(n: u32) -> BytecodeModule {
    let mut code: Vec<Instr> = (0..n).map(|r| load(r, INT)).collect();
    code.push(RET);
    module(code, n)
}

/// The block tables of a function of `n` instructions, in entries of retained state (the contract: per instruction a
/// state slot, three flags and a worklist position).
fn tables(n: u64) -> u64 {
    let per_instruction =
        std::mem::size_of::<Option<FrameMap>>() as u64 + 3 + std::mem::size_of::<usize>() as u64;
    (n * per_instruction).div_ceil(std::mem::size_of::<(u32, AbsTy)>() as u64)
}

#[test]
fn a_straight_line_function_retains_only_its_block_tables() {
    // One block: its writes stay in the working state and are never stored, so the function needs exactly its block
    // tables of retained state, however many registers it writes.
    let m = straight(20_000);
    let at = |s: u64| {
        check(
            &m,
            &VerifyLimits {
                max_state_entries: s,
                ..VerifyLimits::default()
            },
        )
    };
    let need = tables(20_001);
    assert_eq!(at(need), Ok(()));
    assert_eq!(
        at(need - 1),
        Err(VerifyError::ResourceLimitExceeded {
            what: "retained dataflow state"
        })
    );
}

#[test]
fn straight_line_work_is_linear_in_the_function_length() {
    // Fixpoint: 1 visit + (n + 1) transfers + the n insertions; read/type pass: (n + 1) instructions + n replayed
    // transfers + the same insertions (each pass grows its own working state from empty).
    let n: u64 = 3000;
    let (insertions, ..) = model_writes(n, None, |_| 0);
    let total = 1 + (n + 1) + insertions + (n + 1) + n + insertions;
    // Linear: appending never moves entries, and the growth copies add up to a constant factor of n.
    assert!(insertions < 5 * n, "{insertions}");
    let m = straight(n as u32);
    let at = |w: u64| {
        check(
            &m,
            &VerifyLimits {
                max_fixpoint_work: w,
                ..VerifyLimits::default()
            },
        )
    };
    assert_eq!(at(total), Ok(()));
    assert_eq!(
        at(total - 1),
        Err(VerifyError::ResourceLimitExceeded {
            what: "read/type analysis work"
        })
    );
}

fn diamonds(live: u32, count: u32) -> BytecodeModule {
    // `live` registers initialized, then `count` diamonds, each branch writing the same temporary register.
    let mut code: Vec<Instr> = (0..live).map(|r| load(r, INT)).collect();
    let (c, t) = (live, live + 1);
    code.push(load(c, BOOL));
    for _ in 0..count {
        let at = code.len() as u32;
        code.push(jif(c, at + 3)); // at
        code.push(add(t, 0, 0)); // at + 1
        code.push(jump(at + 4)); // at + 2
        code.push(add(t, 0, 0)); // at + 3: falls through into the join at at + 4
    }
    code.push(RET);
    module(code, live + 2)
}

#[test]
fn a_join_that_changes_a_state_is_charged_for_the_state_it_stores() {
    // L registers and a condition, then a branch that writes t on one path only, joining before the return:
    //   0..L: r0..r(L-1) := 1     L: rc := true     L+1: if !rc goto L+4
    //   L+2: t := 1               L+3: goto L+5
    //   L+4: rc := true (falls through into the join)
    //   L+5: return
    // Stored, in order: the entry block's state, adopted by the then-block (the else-block's adoption shares it); the
    // then-block's write of t, adopted by the join; then the join meets the else-block's exit: t is initialized on one
    // path only, so the state changes and the join stores its L + 1 entries.
    let l: u32 = 10;
    let (c, t) = (l, l + 1);
    let mut code: Vec<Instr> = (0..l).map(|r| load(r, INT)).collect();
    code.extend([
        load(c, BOOL),
        jif(c, l + 4),
        load(t, INT),
        jump(l + 5),
        load(c, BOOL),
        RET,
    ]);
    let m = module(code, l + 2);
    let store = |s: u64| {
        check(
            &m,
            &VerifyLimits {
                max_state_entries: s,
                ..VerifyLimits::default()
            },
        )
    };
    // In entries of retained storage (node and capacity, the contract's unit): the entry block's state (a node and the
    // capacity its L + 1 appended writes grew to), adopted by the then-block; the then-block's write of t (a chained
    // node), adopted by the join; the join's new state, stored exactly (a node and L + 1 entries).
    let node = crate::regmap::node_entries::<AbsTy>() as u64;
    let (_, _, entry_capacity, _) = model_writes(u64::from(l) + 1, None, |_| 0);
    let expected =
        tables(u64::from(l) + 6) + (node + entry_capacity) + node + (node + u64::from(l) + 1);
    assert_eq!(store(expected), Ok(()));
    assert_eq!(
        store(expected - 1),
        Err(VerifyError::ResourceLimitExceeded {
            what: "retained dataflow state"
        })
    );
}

#[test]
fn a_block_that_starts_from_a_shared_state_pays_for_its_flattening() {
    // Block A writes L registers and jumps over an unreachable return to block B, which writes 40 more registers into
    // the state it shares with its entry: chained changes, one flattening, then appends in place.
    //   fixpoint  A: 1 visit + (L + 1) transfers + A's insertions + 1 edge + 1 queue
    //             B: 1 visit + 41 transfers + B's insertions
    //   read pass: (L + 1) + 41 instructions, A replays L transfers + A's insertions, B replays 40 + B's insertions
    let l: u64 = 10;
    let (a, ..) = model_writes(l, None, |_| 0);
    let (b, ..) = model_writes(40, Some(l), |_| 0);
    let expected = (1 + (l + 1) + a + 2) + (1 + 41 + b) + ((l + 1) + 41 + l + a + 40 + b);
    let mut code: Vec<Instr> = (0..l as u32).map(|r| load(r, INT)).collect();
    code.push(jump(l as u32 + 2));
    code.push(RET); // unreachable
    code.extend((l as u32..l as u32 + 40).map(|r| load(r, INT)));
    code.push(RET);
    let m = module(code, l as u32 + 40);
    let at = |w: u64| {
        check(
            &m,
            &VerifyLimits {
                max_fixpoint_work: w,
                ..VerifyLimits::default()
            },
        )
    };
    assert_eq!(at(expected), Ok(()));
    assert!(at(expected - 1).is_err());
}

#[test]
fn a_loop_processed_again_is_charged_again() {
    // Two loops of the same shape: in the second, the body changes r1's type, so the back edge changes the header's
    // state and the loop is processed again; it needs strictly more work.
    let once = module(
        vec![
            load(0, BOOL),
            load(1, INT),
            load(2, INT),
            load(1, INT),
            jif(0, 2),
            RET,
        ],
        3,
    );
    let twice = module(
        vec![
            load(0, BOOL),
            load(1, INT),
            load(2, INT),
            load(1, BOOL),
            jif(0, 2),
            RET,
        ],
        3,
    );
    let need = |m: &BytecodeModule| {
        (0..10_000u64)
            .find(|&w| {
                check(
                    m,
                    &VerifyLimits {
                        max_fixpoint_work: w,
                        ..VerifyLimits::default()
                    },
                )
                .is_ok()
            })
            .expect("admitted")
    };
    assert!(
        need(&twice) > need(&once),
        "{} vs {}",
        need(&twice),
        need(&once)
    );
}

#[test]
fn the_retained_state_limit_has_a_supported_ceiling() {
    let limits = VerifyLimits {
        max_state_entries: MAX_SUPPORTED_STATE_ENTRIES + 1,
        ..VerifyLimits::default()
    };
    assert_eq!(
        check(&straight(1), &limits),
        Err(VerifyError::UnsupportedLimit {
            what: "max_state_entries",
            configured: MAX_SUPPORTED_STATE_ENTRIES + 1,
            supported_max: MAX_SUPPORTED_STATE_ENTRIES,
        })
    );
    let limits = VerifyLimits {
        max_state_entries: MAX_SUPPORTED_STATE_ENTRIES,
        ..VerifyLimits::default()
    };
    assert_eq!(check(&straight(1), &limits), Ok(()));
}

#[test]
fn writes_that_would_shift_the_state_are_charged_for_what_they_do() {
    // Registers written in decreasing order: each new register goes before every register already in the state, so it
    // moves all of them; past 32 the writes are chained and flattened instead. Fixpoint: 1 visit + (n + 1) transfers +
    // the insertions; read/type pass: (n + 1) instructions + n replayed transfers + the same insertions.
    let n: u64 = 2000;
    let (insertions, ..) = model_writes(n, None, |len| len);
    let total = 1 + (n + 1) + insertions + (n + 1) + n + insertions;
    // Far below the quadratic cost of moving every entry at every write.
    assert!(insertions < n * (n - 1) / 2 / 8, "{insertions}");
    let mut code: Vec<Instr> = (0..n as u32).rev().map(|r| load(r, INT)).collect();
    code.push(RET);
    let m = module(code, n as u32);
    let at = |w: u64| {
        check(
            &m,
            &VerifyLimits {
                max_fixpoint_work: w,
                ..VerifyLimits::default()
            },
        )
    };
    assert_eq!(at(total), Ok(()));
    assert!(at(total - 1).is_err());
}

#[test]
fn every_join_is_charged_for_the_states_it_compares() {
    // The same 30 diamonds over 40 or 80 live registers (the loads that initialize them cost only a few units each).
    let need = |m: &BytecodeModule| {
        let mut lo = 0u64;
        let mut hi = 1u64 << 24;
        while lo < hi {
            let mid = (lo + hi) / 2;
            let fits = check(
                m,
                &VerifyLimits {
                    max_fixpoint_work: mid,
                    ..VerifyLimits::default()
                },
            )
            .is_ok();
            if fits {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        lo
    };
    // Each join materializes both incoming states and builds and compares this side's canonical form: 40 more live
    // registers cost at least 2 x (40 + 40) more work per join.
    let (small, large) = (need(&diamonds(40, 30)), need(&diamonds(80, 30)));
    assert!(large - small >= 30 * 2 * (40 + 40), "{small} -> {large}");
}
