//! The inline-result classification of the reference-register sets (`compact::written`): every instruction listed as
//! writing an inline value is exercised as the only writer of a register outside its function's set, the exact case
//! where the classification carries the release of a frame (a reference written there would never be released), and
//! the program runs with shadow on and off with the same observables and nothing alive at teardown. In shadow builds
//! every frame release asserts that the registers outside the set own nothing, so an executor that wrote a reference
//! through one of these instructions would stop the run at that register. Reference writers (`LoadConst` of a string,
//! `IndexGet`) are listed in the set. The fused `Option` match writes its tag register the same way.
//!
//! These tests demonstrate the property on the paths they run; they are not a proof over every executor path.
use std::cell::Cell;

use pura_bytecode::{
    verify, BytecodeModule, CmpOp, CodeOffset, Const, FuncIdx, Instr, KeyOp, MapMatchOp, NumBinOp,
    PrimTy, Reg,
};

use crate::exec::NO_SHADOW;
use crate::switch_window_frame_tests::compile;
use crate::{Limits, NativeHost};

fn func_idx(m: &BytecodeModule, name: &str) -> u32 {
    m.functions
        .iter()
        .position(|f| f.name == name)
        .unwrap_or_else(|| panic!("function {name}")) as u32
}

/// One run of `main`: (result, output, objects alive at teardown).
fn run(m: &BytecodeModule, shadow_off: bool, opt_fused: bool) -> (String, String, Option<u32>) {
    struct Restore;
    impl Drop for Restore {
        fn drop(&mut self) {
            NO_SHADOW.with(|c| c.set(false));
            crate::compact::OPT_MATCH_OFF.with(|c| c.set(false));
        }
    }
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(m, &reg).unwrap_or_else(|e| panic!("verifies: {e:?}"));
    let main = func_idx(m, "main");
    let _r = Restore;
    NO_SHADOW.with(|c| c.set(shadow_off));
    crate::compact::OPT_MATCH_OFF.with(|c| c.set(!opt_fused));
    crate::exec::test_hooks::LAST_LIVE.with(|c| c.set(None));
    let mut out: Vec<u8> = Vec::new();
    let res = crate::exec::execute(&v, &host, FuncIdx(main), &[], &mut out, &Limits::default());
    (
        format!("{res:?}"),
        String::from_utf8(out).expect("utf-8"),
        crate::exec::test_hooks::LAST_LIVE.with(Cell::get),
    )
}

/// `k` holds a parameter of every operand kind the variants need (registers 0..=12 in declaration order) and placeholders
/// `let hN = 0` (a scalar `LoadConst` into a register nothing reads). Each placeholder but the last is replaced in the
/// bytecode by one writer of that register, with the same instruction count (no offset changes): an inline-classified
/// variant, then two reference writers (a `LoadConst` of a string, an `IndexGet` of a list of strings). Each is then its
/// register's only writer, so an inline variant's register is outside `k`'s set and a reference writer's register must
/// be in it; the real verifier must accept the rewritten module. The last placeholder stays (`LoadConst` of a scalar).
/// `weak_of` puts the weak reference type `MakeWeak` writes into the module's types.
const SRC: &str = "enum E { A(Int), B }
record P { x: Int }
fn k(e: E, xs: List<String>, m: Map<Int, Int>, st: Set<Int>, li: List<Int>, a: String, b: String, p: P, q: P, x: Bool, y: Bool, fl: Float, n: Int) -> Int {
    let h1 = 0
    let h2 = 0
    let h3 = 0
    let h4 = 0
    let h5 = 0
    let h6 = 0
    let h7 = 0
    let h8 = 0
    let h9 = 0
    let h10 = 0
    let h11 = 0
    let h12 = 0
    let h13 = 0
    let h14 = 0
    let h15 = 0
    let h16 = 0
    let h17 = 0
    let h18 = 0
    let h19 = 0
    let h20 = 0
    let h21 = 0
    let h22 = 0
    let h23 = 0
    let h24 = 0
    let h25 = 0
    let s = \"held\"
    if n == 0 {
        return 0
    }
    return k(e, xs, m, st, li, a, b, p, q, x, y, fl, n - 1) + 1
}
fn weak_of(xs: List<String>) -> Weak<List<String>> {
    return weak(xs)
}
fn main() {
    let m: Map<Int, Int> = [1: 10, 2: 20, 3: 30]
    let st: Set<Int> = Set::of()
    let li: List<Int> = [1]
    print(k(E::A(7), [\"p\", \"q\", \"r\", \"s\"], m, st, li, \"a\", \"b\", P { x: 1 }, P { x: 1 }, true, false, 1.5, 3), m.len(), st.len(), li.len())
}
";

/// The parameter registers of `k`.
const R_E: Reg = Reg(0);
const R_XS: Reg = Reg(1);
const R_M: Reg = Reg(2);
const R_ST: Reg = Reg(3);
const R_LI: Reg = Reg(4);
const R_A: Reg = Reg(5);
const R_B: Reg = Reg(6);
const R_P: Reg = Reg(7);
const R_Q: Reg = Reg(8);
const R_X: Reg = Reg(9);
const R_Y: Reg = Reg(10);
const R_FL: Reg = Reg(11);
const R_N: Reg = Reg(12);

type Variant = (&'static str, fn(Reg, u32) -> Instr);

/// Every instruction the classification lists as writing an inline value, with operands of `k`'s parameters
/// (`pc` is the instruction's own position, for a branch target).
fn variants() -> Vec<Variant> {
    fn ck(op: KeyOp, coll: Reg, d: Reg) -> Instr {
        Instr::CollKey {
            op,
            dst: d,
            coll,
            key: R_N,
        }
    }
    vec![
        ("IntArith", |d, _| Instr::IntArith {
            op: NumBinOp::Add,
            dst: d,
            a: R_N,
            b: R_N,
        }),
        ("FloatArith", |d, _| Instr::FloatArith {
            op: NumBinOp::Mul,
            dst: d,
            a: R_FL,
            b: R_FL,
        }),
        ("NegInt", |d, _| Instr::NegInt { dst: d, a: R_N }),
        ("NegFloat", |d, _| Instr::NegFloat { dst: d, a: R_FL }),
        ("Not", |d, _| Instr::Not { dst: d, a: R_X }),
        ("IntCmp", |d, _| Instr::IntCmp {
            op: CmpOp::Lt,
            dst: d,
            a: R_N,
            b: R_N,
        }),
        ("FloatCmp", |d, _| Instr::FloatCmp {
            op: CmpOp::Ge,
            dst: d,
            a: R_FL,
            b: R_FL,
        }),
        ("BoolEq", |d, _| Instr::BoolEq {
            ne: false,
            dst: d,
            a: R_X,
            b: R_Y,
        }),
        ("StrEq", |d, _| Instr::StrEq {
            ne: true,
            dst: d,
            a: R_A,
            b: R_B,
        }),
        ("CompositeEq", |d, _| Instr::CompositeEq {
            ne: false,
            dst: d,
            a: R_P,
            b: R_Q,
        }),
        ("ValueEq", |d, _| Instr::ValueEq {
            ne: false,
            dst: d,
            a: R_A,
            b: R_B,
        }),
        ("ValueCmp", |d, _| Instr::ValueCmp {
            op: CmpOp::Lt,
            dst: d,
            a: R_A,
            b: R_B,
        }),
        ("GetTag", |d, _| Instr::GetTag { dst: d, src: R_E }),
        ("Len", |d, _| Instr::Len { dst: d, coll: R_XS }),
        ("CollKey(MapContainsKey)", |d, _| {
            ck(KeyOp::MapContainsKey, R_M, d)
        }),
        ("CollKey(SetContains)", |d, _| {
            ck(KeyOp::SetContains, R_ST, d)
        }),
        ("CollKey(SetInsert)", |d, _| ck(KeyOp::SetInsert, R_ST, d)),
        ("CollKey(SetRemove)", |d, _| ck(KeyOp::SetRemove, R_ST, d)),
        ("CollKey(ListPush)", |d, _| ck(KeyOp::ListPush, R_LI, d)),
        ("MakeWeak", |d, _| Instr::MakeWeak { dst: d, src: R_XS }),
        ("MapMatch(Get)", |d, pc| Instr::MapMatch {
            op: MapMatchOp::Get,
            map: R_M,
            key: R_N,
            dst: Some(d),
            val: PrimTy::Int,
            none: CodeOffset(pc + 1),
        }),
        ("MapMatch(Remove)", |d, pc| Instr::MapMatch {
            op: MapMatchOp::Remove,
            map: R_M,
            key: R_N,
            dst: Some(d),
            val: PrimTy::Int,
            none: CodeOffset(pc + 1),
        }),
    ]
}

/// The rewritten module, the variants' (name, destination), the placeholder left in place, and the destinations of
/// the two reference writers (`LoadConst` of a string, `IndexGet` of `xs[n]`).
fn rewritten() -> (BytecodeModule, Vec<(&'static str, u32)>, u32, Vec<u32>) {
    let mut m = compile(SRC);
    let ki = func_idx(&m, "k") as usize;
    let consts = m.consts.clone();
    let f = &mut m.functions[ki];
    let jf = f
        .code
        .iter()
        .position(|i| matches!(i, Instr::JumpIfFalse { .. }))
        .expect("the n == 0 test");
    let ph: Vec<(usize, Reg)> = (0..jf)
        .filter_map(|i| match f.code[i] {
            Instr::LoadConst { dst, k } if consts.get(k) == Some(&Const::Int(0)) => Some((i, dst)),
            _ => None,
        })
        .collect();
    let vs = variants();
    let held = (0..consts.len() as u32)
        .find(|&i| matches!(consts.get(pura_bytecode::ConstIdx(i)), Some(Const::Str(_))))
        .expect("a string constant");
    assert!(
        ph.len() > vs.len() + 2,
        "placeholders: {ph:?} in {:?}",
        &f.code[..jf]
    );
    let mut sites = Vec::new();
    for ((pc, dst), (name, mk)) in ph.iter().zip(vs) {
        f.code[*pc] = mk(*dst, *pc as u32);
        sites.push((name, dst.0));
    }
    let n = sites.len();
    let (s_pc, s_dst) = ph[n];
    f.code[s_pc] = Instr::LoadConst {
        dst: s_dst,
        k: pura_bytecode::ConstIdx(held),
    };
    let (e_pc, e_dst) = ph[n + 1];
    f.code[e_pc] = Instr::IndexGet {
        dst: e_dst,
        coll: R_XS,
        key: R_N,
    };
    let left = ph[n + 2].1 .0;
    (m, sites, left, vec![s_dst.0, e_dst.0])
}

/// Every inline-classified writer is the only writer of a register outside `k`'s set in a module the verifier accepts;
/// the reference writers' destinations are in the set; the program runs with shadow on and off with the same
/// observables, the variants' effects visible in the output, and nothing alive at teardown.
#[test]
fn inline_classified_writers_are_outside_the_set_and_own_nothing() {
    let (m, sites, left, refs) = rewritten();
    assert_eq!(sites.len(), variants().len());
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(&m, &reg).unwrap_or_else(|e| panic!("the rewritten module verifies: {e:?}"));
    let ki = func_idx(&m, "k");
    let mut charged = 0u64;
    let sets = crate::compact::RefSets::build_verified(&m, &v, &Limits::default(), &mut charged)
        .expect("sets");
    let set = sets.of(ki);
    for (name, d) in &sites {
        assert!(
            !set.contains(*d),
            "{name}: its destination r{d} must be outside the set"
        );
    }
    assert!(
        !set.contains(left),
        "LoadConst of a scalar: outside the set"
    );
    assert_eq!(
        refs.len(),
        2,
        "a string constant and a list element: {refs:?}"
    );
    for d in &refs {
        assert!(
            set.contains(*d),
            "reference writer's destination r{d} listed"
        );
    }
    drop(v);
    let on = run(&m, false, true);
    let off = run(&m, true, true);
    // `k(…, 3)` = 3, its four activations (n = 3, 2, 1, 0) running every variant: the map lost keys 3, 2 and 1 to the
    // removals; the set gained and lost each key; the list gained four elements.
    assert_eq!(
        (on.0.starts_with("Ok"), on.1.as_str(), on.2),
        (true, "3 0 0 5\n", Some(0)),
        "{on:?}"
    );
    assert_eq!(on, off, "shadow on vs off");
}

/// A `match m.get(…)` whose key is a call keeps the generic native call, which the load-time `Option` match fusion runs
/// as one entry: the fused entry writes the tag register itself. With the tag in a register that only the tag read
/// writes, that register is outside the function's set; the fused entry runs, and the fused and unfused runs agree,
/// with shadow on and off and nothing alive at teardown.
#[test]
fn the_fused_option_match_writes_its_tag_outside_the_set() {
    let src = "fn id(x: Int) -> Int {
    return x
}
fn o(m: Map<Int, Int>, n: Int) -> Int {
    var t = 0
    match m.get(id(n)) {
        Some(v) => { t = v }
        None => { t = 100 }
    }
    if n == 0 {
        return t
    }
    return o(m, n - 1) + t
}
fn main() {
    let m: Map<Int, Int> = [1: 10, 3: 30]
    print(o(m, 4))
}
";
    let mut m = compile(src);
    let oi = func_idx(&m, "o");
    // The compiler reuses the tag's temporary register later, and a later write would release whatever it held. The
    // tag read and its comparison are moved to a fresh register that nothing else writes, so the tag register holds
    // what the fused entry wrote until the frame is released.
    let f = &mut m.functions[oi as usize];
    let fresh = Reg(f.num_registers);
    f.num_registers += 1;
    let g = f
        .code
        .iter()
        .position(|i| matches!(i, Instr::GetTag { .. }))
        .expect("the tag read");
    let Instr::GetTag { dst: t, src } = f.code[g] else {
        unreachable!()
    };
    f.code[g] = Instr::GetTag { dst: fresh, src };
    let cmp = (g + 1..f.code.len())
        .find(|&j| matches!(f.code[j], Instr::IntCmp { .. }))
        .expect("the tag comparison");
    if let Instr::IntCmp { a, b, .. } = &mut f.code[cmp] {
        assert!(*a == t || *b == t, "the comparison reads the tag");
        for r in [a, b] {
            if *r == t {
                *r = fresh;
            }
        }
    }
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(&m, &reg).expect("verifies");
    let mut charged = 0u64;
    let sets = crate::compact::RefSets::build_verified(&m, &v, &Limits::default(), &mut charged)
        .expect("sets");
    let set = sets.of(oi);
    let writers = m.functions[oi as usize]
        .code
        .iter()
        .filter(|i| crate::compact::written_reg_for_test(i) == Some(fresh.0))
        .count();
    assert_eq!(
        writers, 1,
        "the tag read is the fresh register's only writer"
    );
    assert!(
        !set.contains(fresh.0),
        "the tag register r{} is outside the set",
        fresh.0
    );
    drop(v);
    let want = (true, "340\n", Some(0));
    let mut runs = Vec::new();
    for opt_fused in [true, false] {
        for shadow_off in [false, true] {
            crate::exec::test_hooks::OPT_MATCHES.with(|c| c.set(0));
            let r = run(&m, shadow_off, opt_fused);
            let fused = crate::exec::test_hooks::OPT_MATCHES.with(Cell::get);
            assert_eq!(
                fused > 0,
                opt_fused,
                "the fused entry ran iff enabled: {fused}"
            );
            assert_eq!((r.0.starts_with("Ok"), r.1.as_str(), r.2), want, "{r:?}");
            runs.push(r);
        }
    }
    assert!(runs.windows(2).all(|w| w[0] == w[1]), "{runs:?}");
}
