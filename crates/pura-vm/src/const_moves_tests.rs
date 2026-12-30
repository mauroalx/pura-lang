//! Load-time constant forwarding into `Move`s (`compact::const_moves`): a `Move dst, t` whose source provably holds a
//! small `Int` constant becomes `LoadIntK dst, k` at the same pc. Each test proves the rewrite ran (or did not run) with
//! the test-only counter and compares every observable against the reference lowering (the pass turned off): result,
//! output, the exact step counter at the minimal budget, and the outcome at every smaller budget (the failing
//! instruction's error and the output produced before it).

use pura_bytecode::{verify, BytecodeModule, CodeOffset, Const, ConstPool, FuncIdx, Instr, Reg};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::compact::{lower_slice, CInstr, CONST_MOVES, CONST_MOVES_OFF};
use crate::exec::REGION;
use crate::{Limits, NativeHost, StepBudget, StepPolicy};

fn compile(src: &str) -> BytecodeModule {
    let (_, parsed) = parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
    let a = analyze(&parsed.program);
    assert!(!a.diagnostics.has_errors(), "analysis: {src}");
    let model = a.model.expect("valid model");
    let consts = evaluate_consts(&parsed.program, &model);
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    assert!(!r.diagnostics.has_errors(), "lower: {src}");
    r.module
}

#[derive(Debug, PartialEq, Eq)]
struct Obs {
    result: String,
    output: String,
    steps: u64,
    live: u32,
}

/// Runs `main` with the pass on (`off == false`) or off; returns the observation, the rewrites made while lowering this
/// run and the (constant, move) region counts.
fn run(m: &BytecodeModule, limits: &Limits, off: bool) -> (Obs, u64, (u64, u64)) {
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(m, &reg).expect("verifies");
    let main = m
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main") as u32;
    let mut out: Vec<u8> = Vec::new();
    CONST_MOVES_OFF.with(|c| c.set(off));
    CONST_MOVES.with(|c| c.set(0));
    REGION.with(|c| c.set((0, 0)));
    let res = crate::exec::execute(&v, &host, FuncIdx(main), &[], &mut out, limits);
    CONST_MOVES_OFF.with(|c| c.set(false));
    (
        Obs {
            result: format!("{res:?}"),
            output: String::from_utf8(out).expect("utf-8"),
            steps: crate::exec::test_hooks::last_steps(),
            live: crate::exec::test_hooks::last_live(),
        },
        CONST_MOVES.with(std::cell::Cell::get),
        REGION.with(std::cell::Cell::get),
    )
}

fn finite(n: u64) -> Limits {
    Limits {
        steps: StepPolicy::Finite(StepBudget::new(n).expect("supported budget")),
        ..Limits::default()
    }
}

/// Differential contract: the pass changes no observable in either mode at any budget. Returns (rewrites, minimal
/// budget, regions with the pass, regions without).
fn same_everywhere(src: &str) -> (u64, u64, (u64, u64), (u64, u64)) {
    let m = compile(src);
    let (on, rewrites, reg_on) = run(&m, &Limits::default(), false);
    let (off, none, reg_off) = run(&m, &Limits::default(), true);
    assert_eq!(none, 0, "the reference lowering rewrites nothing");
    assert_eq!(on, off, "ordinary run");
    assert_eq!(on.live, 0);
    // The minimal budget, measured on the reference lowering.
    let mut n = 1u64;
    while run(&m, &finite(n), true).0.result != off.result {
        n *= 2;
    }
    let (mut lo, mut hi) = (n / 2, n);
    while lo + 1 < hi {
        let mid = (lo + hi) / 2;
        if run(&m, &finite(mid), true).0.result == off.result {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    let n = hi;
    for b in (0..=n).rev().take(400).chain(0..n.min(64)) {
        let (a, _, _) = run(&m, &finite(b), false);
        let (r, _, _) = run(&m, &finite(b), true);
        assert_eq!(a, r, "budget {b} of {n}");
    }
    let (at, _, _) = run(&m, &finite(n), false);
    assert_eq!(
        (at.result.as_str(), at.steps),
        (off.result.as_str(), n),
        "minimal budget"
    );
    (rewrites, n, reg_on, reg_off)
}

#[test]
fn constant_arguments_staged_through_registers_load_directly() {
    // The call16 shape: constants hoisted to registers in the entry prefix, moved into the argument window in a loop.
    let src = "fn f(a: Int, b: Int, c: Int, d: Int, e: Int, g: Int) -> Int { return a + b * 2 + c * 3 + d + e + g }\n\
               fn main() {\n    var i = 0\n    var s = 0\n    while i < 30 { s = s + f(1, 2, 3, 4, 5, 6); i = i + 1 }\n    print(s)\n}\n";
    let (rewrites, n, on, off) = same_everywhere(src);
    assert!(rewrites > 0, "the pass rewrote the staged moves (n = {n})");
    assert!(
        on.0 > off.0,
        "the rewritten moves now run as constant loads: {on:?} vs {off:?}"
    );
}

#[test]
fn a_register_written_twice_is_not_forwarded() {
    // `x` is reassigned in the loop: its `Move`s into the argument window must stay moves (the value changes).
    let src = "fn f(a: Int, b: Int) -> Int { return a * 10 + b }\n\
               fn main() {\n    var x = 1\n    var i = 0\n    var s = 0\n    while i < 5 { s = s + f(x, 7); x = x + 1; i = i + 1 }\n    print(s)\n}\n";
    let m = compile(src);
    let (on, _, _) = run(&m, &Limits::default(), false);
    let (off, _, _) = run(&m, &Limits::default(), true);
    assert_eq!(on, off);
    assert_eq!(on.output.trim(), "185");
    same_everywhere(src);
}

#[test]
fn arithmetic_overflow_and_step_exhaustion_at_rewritten_pcs_match_the_reference() {
    // The callee overflows on the third call; the error, its location and the output before it are the reference's.
    let src = "fn f(a: Int, b: Int, n: Int) -> Int { if n > 2 { return a * b * 4611686018427387904 } return a + b + n }\n\
               fn main() {\n    var i = 0\n    while i < 5 { print(f(1, 2, i)); i = i + 1 }\n}\n";
    let m = compile(src);
    let (on, rw, _) = run(&m, &Limits::default(), false);
    let (off, _, _) = run(&m, &Limits::default(), true);
    assert_eq!(on, off);
    assert!(
        on.result.contains("Overflow") || on.result.contains("overflow"),
        "{}",
        on.result
    );
    assert!(rw > 0, "the constant arguments were forwarded");
    same_everywhere(src);
}

// ---- The pass itself, on hand-written code (which shapes are and are not rewritten).

fn k(i: u32) -> pura_bytecode::ConstIdx {
    pura_bytecode::ConstIdx(i)
}
fn lc(dst: u32, c: u32) -> Instr {
    Instr::LoadConst {
        dst: Reg(dst),
        k: k(c),
    }
}
fn mv(dst: u32, src: u32) -> Instr {
    Instr::Move {
        dst: Reg(dst),
        src: Reg(src),
    }
}
fn call(base: u32, argc: u16, dst: u32) -> Instr {
    Instr::Call {
        func: FuncIdx(0),
        base: Reg(base),
        argc,
        dst: Reg(dst),
        targs: vec![],
    }
}
fn pool() -> ConstPool {
    let mut p = ConstPool::new();
    assert_eq!(p.intern(Const::Int(7)), k(0));
    assert_eq!(p.intern(Const::Int(1 << 40)), k(1));
    assert_eq!(p.intern(Const::Str("s".into())), k(2));
    p
}
fn lowered(code: &[Instr], room: u64) -> (Vec<CInstr>, u64) {
    let mut out = lower_slice(code);
    CONST_MOVES.with(|c| c.set(0));
    crate::compact::fuse_for_test(code, &pool(), &mut out, room);
    (out, CONST_MOVES.with(std::cell::Cell::get))
}

#[test]
fn the_pass_rewrites_exactly_the_provable_moves() {
    let ret = Instr::Return { src: None };
    // Rewritten: prefix definition of r1 = 7, below the call base 4, moved after the loop head.
    let code = [
        lc(1, 0),
        Instr::Jump {
            target: CodeOffset(2),
        },
        mv(4, 1),
        call(4, 1, 5),
        ret.clone(),
    ];
    let (out, n) = lowered(&code, u64::MAX);
    assert_eq!((n, out[2]), (1, CInstr::LoadIntK { dst: 4, k: 7 }));

    // Not: the definition is after a jump target (it may run more than once, or not before the move).
    let code = [
        Instr::Jump {
            target: CodeOffset(1),
        },
        lc(1, 0),
        mv(4, 1),
        call(4, 1, 5),
        ret.clone(),
    ];
    assert_eq!(
        lowered(&code, u64::MAX).1,
        0,
        "definition outside the entry prefix"
    );
    // Not: a second writer of the source.
    let code = [lc(1, 0), mv(4, 1), mv(1, 4), call(4, 1, 5), ret.clone()];
    let (out, n) = lowered(&code, u64::MAX);
    assert_eq!(n, 0, "second writer: {out:?}");
    // Not: the source lies at or above a call's argument base (a callee window overlaps it).
    let code = [lc(4, 0), mv(5, 4), call(4, 2, 6), ret.clone()];
    assert_eq!(
        lowered(&code, u64::MAX).1,
        0,
        "source inside a callee window"
    );
    // Not: the move precedes the definition.
    let code = [mv(4, 1), lc(1, 0), call(4, 1, 5), ret.clone()];
    assert_eq!(lowered(&code, u64::MAX).1, 0, "move before definition");
    // Not: a constant that is not a small Int (a large Int, a string).
    for c in [1, 2] {
        let code = [lc(1, c), mv(4, 1), call(4, 1, 5), ret.clone()];
        assert_eq!(lowered(&code, u64::MAX).1, 0, "constant {c}");
    }
    // Not: an instruction with register effects the pass does not model, anywhere in the function.
    let code = [
        lc(1, 0),
        mv(4, 1),
        Instr::GetTag {
            dst: Reg(6),
            src: Reg(4),
        },
        ret.clone(),
    ];
    assert_eq!(lowered(&code, u64::MAX).1, 0, "unmodelled instruction");
    // Not: no room for the temporary (charged before allocation); one entry of room is enough.
    let code = [lc(1, 0), mv(4, 1), call(4, 1, 5), ret.clone()];
    assert_eq!(lowered(&code, 0).1, 0, "no room");
    assert_eq!(
        lowered(&code, crate::compact::CONST_DEF_BYTES - 1).1,
        0,
        "room one byte short"
    );
    assert_eq!(
        lowered(&code, crate::compact::CONST_DEF_BYTES).1,
        1,
        "exact room"
    );
    // A fused `Move2` ending at a rewritten move is split back to its first part.
    let code = [lc(1, 0), lc(2, 0), mv(4, 2), mv(5, 1), call(4, 2, 6), ret];
    let (out, n) = lowered(&code, u64::MAX);
    assert_eq!(n, 2);
    assert_eq!(out[3], CInstr::LoadIntK { dst: 5, k: 7 });
    assert!(!matches!(out[2], CInstr::Move2 { .. }), "{:?}", out[2]);
}
