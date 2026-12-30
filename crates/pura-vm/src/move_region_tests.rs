//! Proven move regions over every kind of the verifier's scalar-`Move` evidence.
//!
//! - A `Unit` move inside a proven run executes in the precharged prefix (it was refused as a contradiction before).
//! - Every evidence kind has a region representation (round trip through `Scalar`).
//! - A differential sweep over generated move-run programs (random mixes of `Int`/`Float`/`Bool`/`Unit`/heap moves,
//!   self moves, conditional jump-ins, loop-carried runs): plain, metered with the precharge and metered forced
//!   per-element agree on result and output, and both metered paths on the step count, at the unbounded budget and at
//!   budgets below it.

use pura_bytecode::{verify, BytecodeModule, FuncIdx};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::exec::{NO_REGION_PROVEN, REGION_PROVEN};
use crate::{Limits, NativeHost, StepBudget, StepPolicy};

fn finite(n: u64) -> Limits {
    Limits {
        steps: StepPolicy::Finite(StepBudget::new(n).expect("within the supported budget")),
        ..Limits::default()
    }
}

fn compile(src: &str) -> BytecodeModule {
    let (_, parsed) = parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
    let a = analyze(&parsed.program);
    assert!(
        !a.diagnostics.has_errors(),
        "analysis: {:?}\n{src}",
        a.diagnostics.semantic_ids()
    );
    let model = a.model.expect("valid model");
    let consts = evaluate_consts(&parsed.program, &model);
    assert!(!consts.diagnostics.has_errors(), "const-eval: {src}");
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    assert!(!r.diagnostics.has_errors(), "lower: {src}");
    r.module
}

/// (result, output, steps, precharged regions entered).
fn run(m: &BytecodeModule, limits: &Limits, forced: bool) -> (String, String, u64, u64) {
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(m, &reg).unwrap_or_else(|e| panic!("verifies: {e:?}"));
    let main = m
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main") as u32;
    let mut out: Vec<u8> = Vec::new();
    REGION_PROVEN.with(|c| c.set(0));
    NO_REGION_PROVEN.with(|c| c.set(forced));
    let res = crate::exec::execute(&v, &host, FuncIdx(main), &[], &mut out, limits);
    NO_REGION_PROVEN.with(|c| c.set(false));
    (
        format!("{res:?}"),
        String::from_utf8(out).expect("utf-8"),
        crate::exec::test_hooks::last_steps(),
        REGION_PROVEN.with(std::cell::Cell::get),
    )
}

const UNIT_RUN: &str = "fn nothing() {\n}\n\nfn main() {\n    var a = 1\n    var b = 2\n    var c = 3\n    var d = 4\n    var u = nothing()\n    var i = 0\n    while i < 3 {\n        var t1 = a\n        var t2 = b\n        var w = u\n        var t3 = c\n        var t4 = d\n        u = w\n        a = t2\n        b = t1\n        c = t4\n        d = t3\n        i = i + 1\n    }\n    print(a, b, c, d)\n}\n";

#[test]
fn a_unit_move_inside_a_proven_run_moves_in_the_precharged_prefix() {
    let m = compile(UNIT_RUN);
    let plain = run(&m, &Limits::default(), false);
    let pre = run(&m, &finite(1 << 40), false);
    let per = run(&m, &finite(1 << 40), true);
    assert!(plain.0.starts_with("Ok("), "plain: {}", plain.0);
    assert_eq!(plain.1, "2 1 4 3\n");
    assert!(pre.3 > 0, "the precharged branch ran");
    assert_eq!(per.3, 0, "the forced run took the per-element path");
    assert_eq!(
        (&pre.0, &pre.1, pre.2),
        (&plain.0, &plain.1, per.2),
        "a Unit move in a proven run: precharged = plain outcome, = per-element steps"
    );
    assert_eq!(per.0, plain.0);
}

#[test]
fn every_evidence_kind_is_a_region_element() {
    for k in pura_bytecode::InlineScalar::ALL {
        let v = crate::exec::test_hooks::region_witness(k);
        assert_eq!(
            crate::exec::test_hooks::region_kind(&v),
            Some(k),
            "evidence kind {k:?} has no region representation"
        );
    }
}

/// A small deterministic generator (64-bit LCG).
struct Gen(u64);

impl Gen {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 33
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

const KINDS: [char; 6] = ['a', 'f', 'b', 'u', 's', 'l'];

fn block(g: &mut Gen, out: &mut String, indent: &str, depth: u32) {
    let n = 3 + g.below(10);
    for _ in 0..n {
        let r = g.below(100);
        if r < 80 {
            // A move of a variable of one kind (scalar or heap); self moves included.
            let k = KINDS[g.below(KINDS.len() as u64) as usize];
            let (x, y) = (g.below(3), g.below(3));
            out.push_str(&format!("{indent}{k}{x} = {k}{y}\n"));
        } else if r < 88 {
            let (x, y) = (g.below(3), g.below(3));
            if g.below(2) == 0 {
                out.push_str(&format!("{indent}a{x} = a{y} + 1\n"));
            } else {
                out.push_str(&format!("{indent}f{x} = f{y} * 0.5\n"));
            }
        } else if r < 94 && depth < 2 {
            let c = g.below(3);
            out.push_str(&format!("{indent}if b{c} {{\n"));
            block(g, out, &format!("{indent}    "), depth + 1);
            out.push_str(&format!("{indent}}}\n"));
        } else {
            let x = g.below(3);
            out.push_str(&format!("{indent}b{x} = !b{x}\n"));
        }
    }
}

fn program(seed: u64) -> String {
    let mut g = Gen(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let mut s = String::from("fn nothing() {\n}\n\nfn main() {\n");
    for i in 0..3 {
        s.push_str(&format!(
            "    var a{i} = {}\n    var f{i} = {}.25\n    var b{i} = {}\n    var u{i} = nothing()\n    var s{i} = \"s{i}\"\n    var l{i}: List<Int> = [{i}]\n",
            i + 1,
            i,
            if i % 2 == 0 { "true" } else { "false" }
        ));
    }
    s.push_str("    var k = 0\n    while k < 3 {\n");
    block(&mut g, &mut s, "        ", 0);
    s.push_str("        if k == 1 {\n");
    block(&mut g, &mut s, "            ", 1);
    s.push_str("        }\n");
    block(&mut g, &mut s, "        ", 0);
    s.push_str("        k = k + 1\n    }\n");
    s.push_str("    print(a0, a1, a2, f0, f1, f2, b0, b1, b2, s0, s1, s2, l0.len() + l1.len() + l2.len())\n}\n");
    s
}

#[test]
fn differential_sweep_over_generated_move_runs() {
    let mut precharged_programs = 0u32;
    for seed in 0..300u64 {
        let src = program(seed);
        let m = compile(&src);
        let plain = run(&m, &Limits::default(), false);
        let pre = run(&m, &finite(1 << 40), false);
        let per = run(&m, &finite(1 << 40), true);
        assert!(
            plain.0.starts_with("Ok("),
            "seed {seed}: plain: {}\n{src}",
            plain.0
        );
        assert_eq!(per.3, 0, "seed {seed}: the forced run precharged");
        assert_eq!(
            (&pre.0, &pre.1),
            (&plain.0, &plain.1),
            "seed {seed}: precharged vs plain\n{src}"
        );
        assert_eq!(
            (&per.0, &per.1),
            (&plain.0, &plain.1),
            "seed {seed}: per-element vs plain\n{src}"
        );
        assert_eq!(
            pre.2, per.2,
            "seed {seed}: precharged vs per-element steps\n{src}"
        );
        if pre.3 > 0 {
            precharged_programs += 1;
        }
        let n = pre.2;
        for b in [n - 1, n / 2, n / 3, n / 7] {
            let p = run(&m, &finite(b), false);
            let q = run(&m, &finite(b), true);
            assert_eq!(
                (&p.0, &p.1, p.2),
                (&q.0, &q.1, q.2),
                "seed {seed}: budget {b} of {n}: precharged vs per-element\n{src}"
            );
            assert!(
                p.0.contains(&format!("StepBudgetExceeded {{ max: {b} }}")),
                "seed {seed}: budget {b}: {}",
                p.0
            );
        }
    }
    assert!(
        precharged_programs >= 100,
        "the sweep reached the precharged path in only {precharged_programs} of 300 programs"
    );
}

/// The load-time compact stream of every function of a verified module, built as a run builds it (verified evidence,
/// reference sets, every fusion site paid for), and the verifier's scalar-`Move` evidence per function and pc.
fn compact_streams(m: &BytecodeModule) -> (Vec<Vec<crate::compact::CInstr>>, Vec<Vec<bool>>) {
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(m, &reg).unwrap_or_else(|e| panic!("verifies: {e:?}"));
    let resolver = v.try_type_resolver().expect("type resolver");
    let ctx = crate::ext::LowerCtx::new(&v, &resolver, &host).expect("lowering context");
    ctx.set_fusion_quota(u64::MAX);
    let limits = Limits::default();
    let mut decoded = 0u64;
    let sets = crate::compact::RefSets::build_verified(m, &v, &limits, &mut decoded)
        .expect("reference sets");
    let cc = crate::compact::CompactCode::build(m, Some(&ctx), Some(&sets), &limits, &mut decoded)
        .expect("compact stream");
    let streams = (0..m.functions.len() as u32)
        .map(|f| cc.of(f).to_vec())
        .collect();
    let proven = m
        .functions
        .iter()
        .enumerate()
        .map(|(fi, f)| {
            (0..f.code.len() as u32)
                .map(|pc| v.scalar_move_proven(fi as u32, pc))
                .collect()
        })
        .collect();
    (streams, proven)
}

/// Pass order of the proven move runs: the fusions that change which entries are `Move`-like (`Move2` and its split
/// by the constant forwarding, `LoadUnitMove`) and the region marking all run before the proven runs are counted, so
/// a run ends at the first entry that does not execute as a `Move`. Fixture `g`: fourteen consecutive verifier-proven
/// scalar `Move`s in the source order, two of which (`t3 = k`, `t9 = k`) the constant forwarding rewrites to
/// `LoadIntK`, the first one splitting the `Move2` before it; the region of five moves between them must carry a
/// proven count of exactly five. Fixture `main`: a match statement ending in `LoadUnitMove` whose `Move` heads a region
/// of moves that contains `Unit` moves. Every marked entry's count is checked against the definition (stream entry
/// `Move`-like, original `Move`, verifier-proven, maximal), and plain, metered with the precharge and metered forced
/// per-element runs agree on result and output, and both metered runs on the step count, under budgets down to the
/// minimal one minus three times the longest function.
#[test]
fn pass_order_fused_entries_end_the_proven_run() {
    use crate::compact::{move_like, CInstr};
    use pura_bytecode::Instr;
    let src = "fn nothing() {\n}\n\nfn g(n: Int) -> Int {\n    var k = 7\n    var a = 1\n    var b = 2\n    var c = 3\n    var i = 0\n    while i < n {\n        var t1 = a\n        var t2 = b\n        var t3 = k\n        var t4 = c\n        var t5 = t1\n        var t6 = t2\n        var t7 = t3\n        var t8 = t4\n        var t9 = k\n        a = t6\n        b = t5\n        c = t8\n        t1 = t7\n        t2 = t9\n        i = i + 1\n    }\n    return a + b + c\n}\n\nfn main() {\n    var a = 1\n    var b = 2\n    var c = 3\n    var d = 4\n    var u = nothing()\n    let o: Option<Int> = Some(1)\n    var i = 0\n    while i < 3 {\n        match o {\n            Some(v) => { }\n            None => { }\n        }\n        var t1 = a\n        var t2 = b\n        var w = u\n        var t3 = c\n        var t4 = d\n        u = w\n        a = t2\n        b = t1\n        c = t4\n        d = t3\n        i = i + 1\n    }\n    print(a, b, c, d, g(4))\n}\n";
    let m = compile(src);
    let (streams, evidence) = compact_streams(&m);
    let idx = |name: &str| {
        m.functions
            .iter()
            .position(|f| f.name == name)
            .unwrap_or_else(|| panic!("function {name}"))
    };
    let dump = |fi: usize| {
        let f = &m.functions[fi];
        f.code
            .iter()
            .zip(&streams[fi])
            .enumerate()
            .map(|(pc, (i, e))| format!("{pc:3} {i:?} => {e:?} proven={}\n", evidence[fi][pc]))
            .collect::<String>()
    };
    // The definition, checked on every marked entry of every function.
    for (fi, f) in m.functions.iter().enumerate() {
        let s = &streams[fi];
        let member = |pc: usize| {
            pc < s.len()
                && move_like(&s[pc]).is_some()
                && matches!(f.code[pc], Instr::Move { .. })
                && evidence[fi][pc]
        };
        for (pc, e) in s.iter().enumerate() {
            if let CInstr::MoveR { proven, .. } = *e {
                let p = usize::from(proven);
                assert!(
                    (pc..pc + p).all(member) && !member(pc + p),
                    "function {}: pc {pc}: proven {p} is not the maximal run\n{}",
                    f.name,
                    dump(fi)
                );
            }
        }
    }
    // Fixture g: the two rewritten `Move`s, the split `Move2` and the five-move region between them.
    let gi = idx("g");
    let (gc, gs) = (&m.functions[gi].code, &streams[gi]);
    let rewritten: Vec<usize> = (0..gc.len())
        .filter(|&pc| {
            matches!(gc[pc], Instr::Move { .. }) && matches!(gs[pc], CInstr::LoadIntK { .. })
        })
        .collect();
    assert_eq!(
        rewritten.len(),
        2,
        "fixture: two forwarded constant moves\n{}",
        dump(gi)
    );
    let (p3, p9) = (rewritten[0], rewritten[1]);
    assert_eq!(p9 - p3, 6, "fixture: five moves between them\n{}", dump(gi));
    assert!(
        (p3 - 2..p9 + 6).all(|pc| matches!(gc[pc], Instr::Move { .. }) && evidence[gi][pc]),
        "fixture: fourteen consecutive proven scalar moves in the code\n{}",
        dump(gi)
    );
    assert!(
        matches!(gs[p3 - 2], CInstr::Move2 { .. }) && matches!(gs[p3 - 1], CInstr::Move { .. }),
        "the Move2 before the forwarded move is split back to its first part\n{}",
        dump(gi)
    );
    // The five moves between the forwarded ones: the region head counts exactly five (the code's run of fourteen
    // proven moves is cut by both `LoadIntK` entries).
    assert!(
        matches!(gs[p3 + 1], CInstr::MoveR { proven: 5, .. }),
        "the region between the forwarded moves has proven count 5\n{}",
        dump(gi)
    );
    assert!(
        matches!(gs[p9 + 1], CInstr::MoveR { proven: 5, .. }),
        "the region after the second forwarded move\n{}",
        dump(gi)
    );
    // Fixture main: `LoadUnitMove`, its `Move` the head of a region that contains `Unit` moves.
    let mi = idx("main");
    let (mc, ms) = (&m.functions[mi].code, &streams[mi]);
    // The `Some` arm ends in `LoadUnitMove` (its `Move` is followed by the arm's `Jump`, so it is no region); the
    // `None` arm's `Unit` constant is followed by a `Move` fused into a `Move2`, so it stays `LoadUnit`, and that `Move`
    // heads the region of the loop body's moves, which contains `Unit` moves.
    assert!(
        (0..ms.len()).any(|pc| matches!(ms[pc], CInstr::LoadUnitMove { .. })
            && matches!(ms.get(pc + 1), Some(CInstr::Move { .. }))),
        "fixture: a LoadUnitMove\n{}",
        dump(mi)
    );
    // Registers holding `Unit`: results of `nothing()` and of `Unit` constants, closed under `Move`.
    let unit_k =
        |k: pura_bytecode::ConstIdx| matches!(m.consts.get(k), Some(pura_bytecode::Const::Unit));
    let nothing = idx("nothing") as u32;
    let mut units: Vec<u32> = mc
        .iter()
        .filter_map(|i| match *i {
            Instr::Call { func, dst, .. } if func.0 == nothing => Some(dst.0),
            Instr::LoadConst { dst, k } if unit_k(k) => Some(dst.0),
            _ => None,
        })
        .collect();
    loop {
        let more: Vec<u32> = mc
            .iter()
            .filter_map(|i| match *i {
                Instr::Move { dst, src } if units.contains(&src.0) && !units.contains(&dst.0) => {
                    Some(dst.0)
                }
                _ => None,
            })
            .collect();
        if more.is_empty() {
            break;
        }
        units.extend(more);
    }
    let unit_move = |pc: usize| matches!(mc[pc], Instr::Move { src, .. } if units.contains(&src.0));
    let head = (0..ms.len())
        .find(|&pc| {
            matches!(ms[pc], CInstr::LoadUnit { .. })
                && matches!(ms.get(pc + 1), Some(CInstr::MoveR { .. }))
        })
        .unwrap_or_else(|| panic!("fixture: a LoadUnit before a region\n{}", dump(mi)));
    let region = match ms[head + 1] {
        CInstr::MoveR { proven, .. } => usize::from(proven),
        _ => 0,
    };
    assert!(
        region >= 5
            && (head + 1..head + 1 + region)
                .filter(|&pc| unit_move(pc))
                .count()
                >= 3,
        "the region after the LoadUnit is proven and contains three Unit moves (run {region})\n{}",
        dump(mi)
    );
    // Execution: plain = metered precharged = metered per-element.
    let plain = run(&m, &Limits::default(), false);
    let pre = run(&m, &finite(1 << 40), false);
    let per = run(&m, &finite(1 << 40), true);
    assert_eq!(plain.1, "2 1 4 3 6\n", "plain: {}", plain.0);
    assert!(pre.3 > 0, "the precharged branch ran");
    assert_eq!(per.3, 0, "the forced run took the per-element path");
    assert_eq!(
        (&pre.0, &pre.1, pre.2),
        (&plain.0, &plain.1, per.2),
        "fused entries in a would-be proven run: precharged = plain outcome, = per-element steps"
    );
    assert_eq!((&per.0, &per.1), (&plain.0, &plain.1));
    let len = m
        .functions
        .iter()
        .map(|f| f.code.len() as u64)
        .max()
        .unwrap_or(0);
    let n = pre.2;
    for b in n.saturating_sub(3 * len)..=n + 1 {
        let p = run(&m, &finite(b), false);
        let q = run(&m, &finite(b), true);
        assert_eq!(
            (&p.0, &p.1, p.2),
            (&q.0, &q.1, q.2),
            "budget {b} of {n}: precharged vs per-element"
        );
    }
}
