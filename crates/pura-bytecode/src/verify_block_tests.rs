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

/// The contract's growth of a working state that appends `n` registers from empty: a first write creates a one-entry
/// base (a node and 1 entry); a full base grows by half again, at least 4, and while it grows its old and new buffers
/// coexist. Returns (the largest storage held at once: the node and the current capacity, plus the new buffer while it
/// is being grown; the final capacity).
fn appended_peak(n: u64) -> (u64, u64) {
    let node = crate::regmap::node_entries::<AbsTy>() as u64;
    let (mut len, mut cap, mut fresh) = (1u64, 1u64, node + 1);
    let mut peak = fresh;
    while len < n {
        if len == cap {
            let grown = cap + (cap / 2).max(4);
            peak = peak.max(fresh + grown);
            fresh += grown - cap;
            cap = grown;
        }
        len += 1;
    }
    (peak, cap)
}

#[test]
fn a_straight_line_function_needs_its_block_tables_and_its_working_state() {
    // One block: its writes stay in the working state and are never retained, but the working state is temporary
    // storage held while the block is analyzed, so it must fit on top of the block tables (in both passes, each of
    // which grows its own working state from empty).
    let n = 20_000u32;
    let m = straight(n);
    let at = |s: u64| {
        check(
            &m,
            &VerifyLimits {
                max_state_entries: s,
                ..VerifyLimits::default()
            },
        )
    };
    let (peak, _) = appended_peak(u64::from(n));
    let need = tables(u64::from(n) + 1) + peak;
    assert_eq!(at(need), Ok(()));
    assert_eq!(
        at(need - 1),
        Err(VerifyError::ResourceLimitExceeded {
            what: "retained dataflow state"
        })
    );
    // The working state alone, without the tables, is not enough either: both are counted.
    assert!(at(tables(u64::from(n) + 1)).is_err());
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
    // The positive boundary evidence bitset is charged first (one unit per 64-bit word and per function).
    let total = total + evidence_words(&m);
    let at = |w: u64| {
        check(
            &m,
            &VerifyLimits {
                max_fixpoint_work: w,
                ..VerifyLimits::default()
            },
        )
    };
    // The existing passes use exactly `total`; the v7 call-window rule then needs its share of the same module-wide
    // budget.
    assert_eq!(
        at(total),
        Err(VerifyError::ResourceLimitExceeded {
            what: "call-window analysis work"
        })
    );
    assert_eq!(at(total + call_free_call_window_work(&m)), Ok(()));
    assert_eq!(
        at(total + call_free_call_window_work(&m) - 1),
        Err(VerifyError::ResourceLimitExceeded {
            what: "call-window analysis work"
        })
    );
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
    // In entries (node and capacity, the contract's unit). Retained before the join: the block tables, the entry
    // block's state (a node and the capacity its L + 1 appended writes grew to), adopted by the then-block, and the
    // then-block's write of t (a chained node), adopted by the join. The join is the largest moment: on top of that,
    // the else-block's write of rc (a chained node, not adopted by anyone), both sides materialized (each its entries
    // plus its chain, and the list of its chain's changes: (L + 2 + 1) + 1 for the then-side, (L + 1 + 1) + 1 for the
    // else-side), and the result it stores (a node and exactly its L + 1 entries).
    let node = crate::regmap::node_entries::<AbsTy>() as u64;
    let l64 = u64::from(l);
    let (_, entry_capacity) = appended_peak(l64 + 1);
    let retained = tables(l64 + 6) + (node + entry_capacity) + node;
    let temporaries = node + ((l64 + 3) + 1) + ((l64 + 2) + 1);
    let expected = retained + temporaries + (node + l64 + 1);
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
    // The positive boundary evidence bitset is charged first (one unit per 64-bit word and per function).
    let expected = expected + evidence_words(&m);
    let at = |w: u64| {
        check(
            &m,
            &VerifyLimits {
                max_fixpoint_work: w,
                ..VerifyLimits::default()
            },
        )
    };
    assert_eq!(
        at(expected),
        Err(VerifyError::ResourceLimitExceeded {
            what: "call-window analysis work"
        })
    );
    assert_eq!(at(expected + call_free_call_window_work(&m)), Ok(()));
    assert_eq!(
        at(expected + call_free_call_window_work(&m) - 1),
        Err(VerifyError::ResourceLimitExceeded {
            what: "call-window analysis work"
        })
    );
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
    // The positive boundary evidence bitset is charged first (one unit per 64-bit word and per function).
    let total = total + evidence_words(&m);
    let at = |w: u64| {
        check(
            &m,
            &VerifyLimits {
                max_fixpoint_work: w,
                ..VerifyLimits::default()
            },
        )
    };
    assert_eq!(
        at(total),
        Err(VerifyError::ResourceLimitExceeded {
            what: "call-window analysis work"
        })
    );
    assert_eq!(at(total + call_free_call_window_work(&m)), Ok(()));
    assert_eq!(
        at(total + call_free_call_window_work(&m) - 1),
        Err(VerifyError::ResourceLimitExceeded {
            what: "call-window analysis work"
        })
    );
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
    // Each join materializes both incoming states, walks their merge to count and compare the result (walking this
    // side once more) and walks it again to build the result: 40 more live registers on each side cost at least
    // 3 x (40 + 40) + 40 more work per join.
    let (small, large) = (need(&diamonds(40, 30)), need(&diamonds(80, 30)));
    assert!(
        large - small >= 30 * (3 * (40 + 40) + 40),
        "{small} -> {large}"
    );
}

/// A state of `n` registers (`from`, `from + 1`, ...), shared with a clone the caller keeps (so it is chained), or
/// uniquely owned.
fn state(from: u32, n: u32) -> FrameMap {
    let mut m = FrameMap::new();
    for r in from..from + n {
        m.insert(r, AbsTy::Unknown);
    }
    m
}

fn meter(work: &mut u64, max_work: u64, stored: u64, max_stored: u64) -> Meter<'_> {
    Meter {
        work,
        max_work,
        work_what: "fixpoint work",
        stored,
        max_stored,
    }
}

const NO_HANDLES: &dyn Fn(VTy) -> bool = &|_| false;

fn materialized() -> u64 {
    crate::regmap::MATERIALIZED.with(|c| c.get())
}

#[test]
fn a_join_is_charged_and_checked_before_it_materializes_or_allocates_anything() {
    // A large state met with a small one sharing only register 0: a small intersection.
    let big = state(0, 1000);
    let small = state(0, 1).clone();
    let cost = big.meet_cost(&small);
    let temps = big.meet_temp_bound(&small);
    let node = crate::regmap::node_entries::<AbsTy>() as u64;
    let result = node + 1;
    let run = |max_work: u64, max_stored: u64| {
        let mut slot = Some(big.clone());
        let mut work = 0u64;
        let mut m = meter(&mut work, max_work, 100, max_stored);
        let before = materialized();
        let mut pending = 0u64;
        let r = meet_into(&mut slot, &small, &mut pending, &[], NO_HANDLES, &mut m);
        let stored = m.stored;
        let kept_big = slot.as_ref().is_some_and(|s| s.get(999).is_some());
        (r, materialized() - before, stored, kept_big)
    };
    let fixpoint = |what| Err(VerifyError::ResourceLimitExceeded { what });
    // Work one unit short: nothing materialized, nothing changed.
    assert_eq!(
        run(cost - 1, u64::MAX),
        (fixpoint("fixpoint work"), 0, 100, true)
    );
    // Temporaries one entry short: nothing materialized.
    assert_eq!(
        run(cost, 100 + temps - 1),
        (fixpoint("retained dataflow state"), 0, 100, true)
    );
    // The result one entry short (on top of the temporaries): the sides were materialized, but the state is unchanged
    // and nothing more is retained.
    assert_eq!(
        run(cost, 100 + temps + result - 1),
        (fixpoint("retained dataflow state"), 2, 100, true)
    );
    // Exactly enough: the result is retained, exactly.
    assert_eq!(
        run(cost, 100 + temps + result),
        (Ok((true, 0)), 2, 100 + result, false)
    );
}

#[test]
fn a_join_of_disjoint_states_allocates_no_result() {
    // Two states with no register in common (none a parameter): the join's result is empty. It is counted and
    // compared without allocating, so nothing is retained for it.
    let a = state(0, 500);
    let b = state(500, 500);
    let mut slot = Some(a.clone());
    let mut work = 0u64;
    let temps = a.meet_temp_bound(&b);
    let mut m = meter(&mut work, u64::MAX, 7, 7 + temps);
    let mut pending = 0u64;
    assert_eq!(
        meet_into(&mut slot, &b, &mut pending, &[], NO_HANDLES, &mut m),
        Ok((true, 0))
    );
    assert_eq!(m.stored, 7);
    assert!(slot.is_some_and(|s| s.get(0).is_none() && s.get(500).is_none()));
}

#[test]
fn an_adopted_state_retains_its_block_storage_once() {
    // The first adoption retains what the block allocated (charged before), and clears it; a second adoption of the
    // same exit state shares it and retains nothing more.
    let mut working = state(0, 10);
    let mut pending = working.take_fresh() as u64;
    assert!(pending > 0);
    let mut work = 0u64;
    let mut m = meter(&mut work, u64::MAX, 0, pending - 1);
    let mut first = None;
    let mut p = pending;
    assert!(meet_into(&mut first, &working, &mut p, &[], NO_HANDLES, &mut m).is_err());
    assert!(first.is_none()); // rejected: not adopted (the failed verification is abandoned)
    let mut m = meter(&mut work, u64::MAX, 0, pending);
    assert_eq!(
        meet_into(&mut first, &working, &mut pending, &[], NO_HANDLES, &mut m),
        Ok((true, 0))
    );
    let mut second = None;
    assert_eq!(
        meet_into(&mut second, &working, &mut pending, &[], NO_HANDLES, &mut m),
        Ok((true, 0))
    );
    assert_eq!(
        (pending, m.stored),
        (0, crate::regmap::node_entries::<AbsTy>() as u64 + 13)
    );
    working.insert(99, AbsTy::Unknown);
}

#[test]
fn parameter_join_work_is_charged_before_the_state_changes() {
    // Two states that each write a different half of 8 parameters: every parameter register is present on one side
    // only and is met with its declared type. One unit each, charged before the state is replaced.
    let params = [VTy::C(ValTy::Int); 8];
    let a = state(0, 4);
    let b = state(4, 4);
    let cost = a.meet_cost(&b);
    let run = |max_work: u64| {
        let mut slot = Some(a.clone());
        let mut work = 0u64;
        let mut m = meter(&mut work, max_work, 0, u64::MAX);
        let mut pending = 0u64;
        let r = meet_into(&mut slot, &b, &mut pending, &params, NO_HANDLES, &mut m);
        let stored = m.stored;
        (
            r,
            stored,
            slot.is_some_and(|s| s.get(0).is_some() && s.get(4).is_none()),
        )
    };
    assert_eq!(
        run(cost + 8 - 1),
        (
            Err(VerifyError::ResourceLimitExceeded {
                what: "fixpoint work"
            }),
            0,
            true
        )
    );
    let (r, stored, unchanged) = run(cost + 8);
    assert_eq!((r, unchanged), (Ok((true, 8)), false));
    assert!(stored > 0);
}

#[test]
fn an_insertion_is_checked_for_what_it_allocates_before_it_allocates() {
    // A uniquely owned full base: the next new register grows it, and while it grows the old and new buffers coexist.
    let mut w = state(0, 5); // capacities 1, then 5: full
    let alloc = w.insert_alloc_bound(5) as u64;
    let held = w.fresh() as u64;
    assert_eq!(alloc, 5 + 4); // the whole new buffer: half again, at least 4
    let mut work = 0u64;
    let mut m = meter(&mut work, u64::MAX, 10, 10 + held + alloc - 1);
    assert_eq!(
        charged_insert(&mut w, 5, AbsTy::Unknown, &mut m),
        Err(VerifyError::ResourceLimitExceeded {
            what: "retained dataflow state"
        })
    );
    assert_eq!((w.get(5), w.fresh() as u64), (None, held));
    let mut m = meter(&mut work, u64::MAX, 10, 10 + held + alloc);
    assert_eq!(charged_insert(&mut w, 5, AbsTy::Unknown, &mut m), Ok(()));
    assert_eq!((w.get(5).is_some(), m.stored), (true, 10)); // checked, not retained
}

#[test]
fn many_predecessors_meeting_one_block_need_storage_linear_in_their_number() {
    // m blocks, each writing the same k registers and one of its own, all jumping to one block: each join is a
    // temporary and the join's state shrinks to the common registers, so the storage needed grows with the tables
    // (linearly in m), never with m times the state.
    let fan = |k: u32, m: u32| {
        let mut code = vec![load(0, BOOL)];
        let mut jumps = vec![];
        for i in 0..m {
            let at = code.len();
            code.push(RET);
            code.extend((1..=k).map(|r| load(r, INT)));
            code.push(load(k + 1 + i, INT));
            jumps.push(code.len());
            code.push(RET);
            let next = code.len() as u32;
            code[at] = jif(0, next);
        }
        let j = code.len() as u32;
        code.push(RET);
        for p in jumps {
            code[p] = jump(j);
        }
        module(code, k + m + 1)
    };
    let need = |m: &BytecodeModule| {
        let (mut lo, mut hi) = (0u64, MAX_SUPPORTED_STATE_ENTRIES);
        while lo < hi {
            let mid = (lo + hi) / 2;
            let fits = check(
                m,
                &VerifyLimits {
                    max_state_entries: mid,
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
    let (a, b, c) = (need(&fan(60, 20)), need(&fan(60, 40)), need(&fan(60, 80)));
    // Doubling the predecessors doubles the increment, up to the rounding of the tables.
    assert!((c - b).abs_diff(2 * (b - a)) <= 4, "{a} {b} {c}");
    // And the increment is about the tables of the added blocks, not their states.
    let per_block = tables((60 + 3) * 20);
    assert!((b - a) < per_block + 4 * 60, "{a} {b} {per_block}");
}
