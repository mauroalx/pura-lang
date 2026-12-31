//! The typed map index write (`Instr::MapSetInt`, format 12, opcode 54).
//!
//! The compiler emits it from the receiver's static type only (`Map<Int, V>`, `V` an inline scalar); the verifier
//! checks the receiver, key and value types; the decoder refuses malformed bytes and the previous format. End to end,
//! each program is lowered with the typed form and with the generic `IndexSet` (compiler seam) and run in the same
//! binary: identical result (with the error and its pc), output and exact step total, and identical outcome at every
//! swept object limit, heap-byte limit, step budget and key-work limit; counters show the typed path ran.

use pura_bytecode::{verify, BytecodeModule, FuncIdx, Instr, PrimTy, Reg};
use pura_compile::{evaluate_consts, lower_module, set_map_set_int_for_tests};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::{Limits, NativeHost, StepBudget, StepPolicy};

/// Restores the compiler switch when dropped.
struct Seam;
impl Drop for Seam {
    fn drop(&mut self) {
        set_map_set_int_for_tests(true);
    }
}

fn lower(src: &str, typed: bool) -> BytecodeModule {
    let _g = Seam;
    set_map_set_int_for_tests(typed);
    let (_, parsed) = parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
    let a = analyze(&parsed.program);
    assert!(!a.diagnostics.has_errors(), "analysis: {src}");
    let model = a.model.expect("valid model");
    let consts = evaluate_consts(&parsed.program, &model);
    assert!(!consts.diagnostics.has_errors(), "const-eval: {src}");
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    assert!(!r.diagnostics.has_errors(), "lower: {src}");
    r.module
}

fn run(m: &BytecodeModule, limits: &Limits) -> (String, String) {
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let __imp1 = crate::test_imported(m, &reg);
    let v = verify(&__imp1, &reg).unwrap_or_else(|e| panic!("verifies: {e:?}"));
    let main = m
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main") as u32;
    let mut out: Vec<u8> = Vec::new();
    let res = crate::exec::execute_value(&v, &host, FuncIdx(main), &[], &mut out, limits);
    (format!("{res:?}"), String::from_utf8(out).expect("utf-8"))
}

fn finite(n: u64) -> Limits {
    Limits {
        steps: StepPolicy::Finite(StepBudget::new(n).expect("budget")),
        ..Limits::default()
    }
}

/// The least step budget whose outcome equals the unlimited outcome (one less differs).
fn steps(m: &BytecodeModule, reference: &(String, String)) -> u64 {
    let ok = |n: u64| &run(m, &finite(n)) == reference;
    let mut hi = 1u64 << 12;
    while !ok(hi) {
        assert!(hi < 1 << 30, "completes within 2^30 steps");
        hi *= 2;
    }
    let mut lo = 1u64;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if ok(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    assert!(!ok(lo - 1), "one step less differs");
    lo
}

/// The typed writes of a module: their value types.
fn typed_writes(m: &BytecodeModule) -> Vec<PrimTy> {
    m.functions
        .iter()
        .flat_map(|f| f.code.iter())
        .filter_map(|i| match i {
            Instr::MapSetInt { val, .. } => Some(*val),
            _ => None,
        })
        .collect()
}

fn index_sets(m: &BytecodeModule) -> usize {
    m.functions
        .iter()
        .flat_map(|f| f.code.iter())
        .filter(|i| matches!(i, Instr::IndexSet { .. }))
        .count()
}

fn take_typed() -> u64 {
    crate::coll_ops::MAP_SET_INT_RUNS.with(|c| c.replace(0))
}

/// The selection is by the receiver's static type only: a `Map<Int, V>` with an inline scalar `V` takes the typed
/// write; any other key or value type, a list, and the seam off keep `IndexSet`.
#[test]
fn selection_is_by_static_type_only() {
    let prog = |decl: &str, key: &str, val: &str| {
        format!("fn main() {{\n    let c: {decl} = {init}\n    c[{key}] = {val}\n    print(c.len())\n}}\n",
            init = if decl.starts_with("List") { "[0]" } else { "[:]" })
    };
    for (decl, key, val, want) in [
        ("Map<Int, Int>", "1", "2", Some(PrimTy::Int)),
        ("Map<Int, Float>", "1", "2.5", Some(PrimTy::Float)),
        ("Map<Int, Bool>", "1", "true", Some(PrimTy::Bool)),
        ("Map<String, Int>", "\"a\"", "2", None),
        ("Map<Int, String>", "1", "\"b\"", None),
        ("Map<Bool, Int>", "true", "2", None),
        ("List<Int>", "0", "2", None),
    ] {
        let src = prog(decl, key, val);
        let on = lower(&src, true);
        assert_eq!(
            typed_writes(&on),
            want.into_iter().collect::<Vec<_>>(),
            "{decl}"
        );
        assert_eq!(index_sets(&on), usize::from(want.is_none()), "{decl}");
        let off = lower(&src, false);
        assert!(typed_writes(&off).is_empty(), "{decl}: seam off");
        assert_eq!(index_sets(&off), 1, "{decl}: seam off");
        assert_eq!(
            run(&on, &Limits::default()),
            run(&off, &Limits::default()),
            "{decl}"
        );
    }
}

/// Growth (several re-layouts), overwrites, removals with compaction and shrink, a key that is absent then present,
/// negative and large keys, a `Float`-valued map and a heap-valued map (generic form) in the same program.
const PROG: &str = "fn main() {
    let m: Map<Int, Int> = [:]
    let f: Map<Int, Float> = [:]
    let h: Map<Int, String> = [:]
    var i = 0
    while i < 70 {
        m[i * 3] = i
        f[i] = 0.5
        i = i + 1
    }
    i = 0
    while i < 70 {
        m[i * 3] = i + 1000
        match m.remove(i * 6) {
            Some(v) => { m[-i] = v }
            None => { m[i + 100000000] = i }
        }
        h[i] = \"s\"
        i = i + 2
    }
    var s = 0
    i = -80
    while i < 260 {
        match m.get(i) {
            Some(v) => { s = s + v }
            None => { }
        }
        i = i + 1
    }
    print(m.len(), f.len(), h.len(), s)
}
";

fn fingerprint(m: &BytecodeModule) -> Vec<String> {
    let reference = run(m, &Limits::default());
    let total = steps(m, &reference);
    let mut fp = vec![format!("unlimited {reference:?}"), format!("steps {total}")];
    for n in 0..=24u32 {
        let l = Limits {
            max_objects: n,
            ..Limits::default()
        };
        fp.push(format!("objects {n} {:?}", run(m, &l)));
    }
    for b in (0..=16384u64).step_by(16) {
        let l = Limits {
            max_heap_bytes: b,
            ..Limits::default()
        };
        fp.push(format!("bytes {b} {:?}", run(m, &l)));
    }
    for s in 0..=total + 2 {
        fp.push(format!("budget {s} {:?}", run(m, &finite(s))));
    }
    for kw in 0..=6 {
        let l = Limits {
            max_key_work: kw,
            ..Limits::default()
        };
        fp.push(format!("keywork {kw} {:?}", run(m, &l)));
    }
    fp
}

/// The typed write admits, charges and fails exactly as `IndexSet`: the same result (with the pc), output and step
/// total, and the same outcome at every swept limit; the typed path ran (counter) only in the typed form.
#[test]
fn typed_write_matches_index_set_at_every_limit() {
    let on = lower(PROG, true);
    let off = lower(PROG, false);
    assert_eq!(typed_writes(&on).len(), 5, "m (4 sites) and f");
    assert_eq!(index_sets(&on), 1, "h keeps IndexSet");
    assert_eq!(index_sets(&off), 6);
    take_typed();
    let a = fingerprint(&on);
    assert!(take_typed() > 0, "the typed path ran");
    let b = fingerprint(&off);
    assert_eq!(take_typed(), 0, "no typed write in the generic form");
    assert_eq!(a.len(), b.len());
    for (x, y) in a.iter().zip(&b) {
        assert_eq!(x, y);
    }
    for kind in [
        "ObjectLimitExceeded",
        "HeapBytesExceeded",
        "StepBudgetExceeded",
        "KeyWorkLimitExceeded",
        "Ok(",
    ] {
        assert!(
            a.iter().any(|l| l.contains(kind)),
            "the sweep reaches {kind}"
        );
    }
}

/// With the extension tier forced off, the typed write runs through the general dispatch (the same owner): the same
/// outcomes as through the extension entry.
#[test]
fn general_dispatch_form_matches() {
    struct G;
    impl Drop for G {
        fn drop(&mut self) {
            crate::ext::GENERAL_ONLY.with(|g| g.set(false));
        }
    }
    let on = lower(PROG, true);
    let reference = run(&on, &Limits::default());
    let _g = G;
    crate::ext::GENERAL_ONLY.with(|g| g.set(true));
    take_typed();
    assert_eq!(run(&on, &Limits::default()), reference);
    assert!(take_typed() > 0, "the general dispatch ran the typed owner");
    for n in [0u32, 1, 2, 3, 4] {
        let l = Limits {
            max_objects: n,
            ..Limits::default()
        };
        let x = run(&on, &l);
        crate::ext::GENERAL_ONLY.with(|g| g.set(false));
        let y = run(&on, &l);
        crate::ext::GENERAL_ONLY.with(|g| g.set(true));
        assert_eq!(x, y, "objects {n}");
    }
}

const VSRC: &str = "fn main() {
    let m: Map<Int, Int> = [:]
    let l: List<Int> = [1, 2]
    let b: Map<Bool, Int> = [:]
    let x = 2.5
    let t = true
    m[3] = 4
    b[t] = 1
    print(m.len(), l.len(), b.len(), x)
}
";

/// The verifier refuses a malformed typed write for its reason (wrong receiver, wrong key type, wrong value type, a
/// source of another type, a value type that is not an inline scalar, a register outside the frame); the unmutated
/// module verifies.
#[test]
fn the_verifier_refuses_malformed_typed_writes() {
    let good = lower(VSRC, true);
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    assert!(verify(&crate::test_imported(&good, &reg), &reg).is_ok());
    let main = good
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main");
    let code = &good.functions[main].code;
    let at = code
        .iter()
        .position(|i| matches!(i, Instr::MapSetInt { .. }))
        .expect("a typed write");
    assert_eq!(
        code.iter()
            .filter(|i| matches!(i, Instr::MapSetInt { .. }))
            .count(),
        1,
        "only m's write is typed"
    );
    // The registers of `l`, `b`, `x` and `t`: the operands of the other instructions (the generic write on `b` reads `b`
    // and `t`).
    let Instr::IndexSet {
        coll: b_reg,
        key: t_reg,
        ..
    } = *code
        .iter()
        .find(|i| matches!(i, Instr::IndexSet { .. }))
        .expect("b's write")
    else {
        unreachable!()
    };
    let Instr::MapSetInt { map, key, src, .. } = code[at] else {
        unreachable!()
    };
    // `l`: the register read by the second `Len` of the `print` (`m.len()`, `l.len()`, `b.len()`, in order).
    let lens: Vec<Reg> = code
        .iter()
        .filter_map(|i| match i {
            Instr::Len { coll, .. } => Some(*coll),
            _ => None,
        })
        .collect();
    assert_eq!(lens.len(), 3);
    assert_eq!(lens[0], map);
    let l_reg = lens[1];
    // `x`: the register the `Float` constant is loaded into.
    let x_reg = code
        .iter()
        .find_map(|i| match i {
            Instr::LoadConst { dst, k }
                if matches!(good.consts.get(*k), Some(pura_bytecode::Const::Float(_))) =>
            {
                Some(*dst)
            }
            _ => None,
        })
        .expect("the float's register");
    let nregs = good.functions[main].num_registers;
    let mutate = |f: &dyn Fn(&mut Instr)| {
        let mut m = good.clone();
        f(&mut m.functions[main].code[at]);
        verify(&crate::test_imported(&m, &reg), &reg)
            .map(|_| ())
            .map_err(|e| format!("{e:?}"))
    };
    type Case = (&'static str, Box<dyn Fn(&mut Instr)>, &'static str);
    let set = |mm: Option<Reg>, kk: Option<Reg>, ss: Option<Reg>, vv: Option<PrimTy>| {
        move |i: &mut Instr| {
            if let Instr::MapSetInt { map, key, src, val } = i {
                if let Some(r) = mm {
                    *map = r;
                }
                if let Some(r) = kk {
                    *key = r;
                }
                if let Some(r) = ss {
                    *src = r;
                }
                if let Some(v) = vv {
                    *val = v;
                }
            }
        }
    };
    let cases: Vec<Case> = vec![
        (
            "receiver is a list",
            Box::new(set(Some(l_reg), None, None, None)),
            "not a map",
        ),
        (
            "receiver is not a collection",
            Box::new(set(Some(key), None, None, None)),
            "not a collection",
        ),
        (
            "receiver key type is Bool",
            Box::new(set(Some(b_reg), None, None, None)),
            "key type is not Int",
        ),
        (
            "key register is a Bool",
            Box::new(set(None, Some(t_reg), None, None)),
            "key is not an Int",
        ),
        (
            "value type differs",
            Box::new(set(None, None, None, Some(PrimTy::Float))),
            "value type differs from the map's",
        ),
        (
            "source is a Float",
            Box::new(set(None, None, Some(x_reg), None)),
            "value type differs from the map's",
        ),
        (
            "value type not inline",
            Box::new(set(None, None, None, Some(PrimTy::Str))),
            "not an inline scalar",
        ),
        (
            "register outside the frame",
            Box::new(set(None, None, Some(Reg(nregs)), None)),
            "RegisterOutOfFrame",
        ),
    ];
    for (name, f, want) in cases {
        let e = mutate(&*f).expect_err(name);
        assert!(e.contains(want), "{name}: {e}");
    }
    let _ = src;
}

/// The decoder round-trips the typed write and refuses malformed bytes (value type tag, truncation); a module headed
/// with the previous format (11) is refused by version.
#[test]
fn the_decoder_refuses_malformed_typed_write_bytes() {
    let good = lower(VSRC, true);
    let bytes = pura_bytecode::encode(&good).expect("encode");
    let main = good
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main");
    let Some(&Instr::MapSetInt { map, key, src, val }) = good.functions[main]
        .code
        .iter()
        .find(|i| matches!(i, Instr::MapSetInt { .. }))
    else {
        unreachable!()
    };
    // opcode, map, key, src, value type.
    let mut pat = vec![54u8];
    pat.extend_from_slice(&map.0.to_le_bytes());
    pat.extend_from_slice(&key.0.to_le_bytes());
    pat.extend_from_slice(&src.0.to_le_bytes());
    pat.push(val.to_byte());
    let hits: Vec<usize> = (0..=bytes.len() - pat.len())
        .filter(|&i| bytes[i..i + pat.len()] == pat[..])
        .collect();
    assert_eq!(hits.len(), 1, "the instruction's bytes occur once");
    let at = hits[0];
    let back = pura_bytecode::decode(&bytes).expect("decodes");
    assert_eq!(back.functions[main].code, good.functions[main].code);
    let patched = |off: usize, v: &[u8]| {
        let mut x = bytes.clone();
        x[at + off..at + off + v.len()].copy_from_slice(v);
        format!("{:?}", pura_bytecode::decode(&x).expect_err("refused"))
    };
    // `Str` (0x04) and `Error` (0x0A) are primitive tags but not inline scalars; 0xEE is no tag.
    for bad in [PrimTy::Str.to_byte(), 0x0A, 0xEE] {
        assert!(
            patched(13, &[bad]).contains("map index write value type"),
            "value tag {bad:#x}"
        );
    }
    for cut in [1usize, 5, 9, 13] {
        let e = pura_bytecode::decode(&bytes[..at + cut]).expect_err("truncated");
        assert!(
            format!("{e:?}").contains("UnexpectedEof"),
            "cut {cut}: {e:?}"
        );
    }
    let mut v11 = bytes.clone();
    v11[4..6].copy_from_slice(&11u16.to_le_bytes());
    assert_eq!(
        pura_bytecode::decode(&v11).unwrap_err(),
        pura_bytecode::DecodeError::UnsupportedVersion {
            found: 11,
            expected: 13
        }
    );
}

/// Maps of every inline scalar value type, gets with a bound payload, with `_`, absent keys, negative and
/// large keys, a get on a map that grows and shrinks between the gets, and progress printed inside the loop.
const GETS: &str = "fn main() {
    let m: Map<Int, Int> = [:]
    let f: Map<Int, Float> = [:]
    let b: Map<Int, Bool> = [:]
    var i = 0
    while i < 40 {
        m[i * 2] = i
        f[i] = 0.25
        b[-i] = i % 2 == 0
        i = i + 1
    }
    var s = 0
    var t = 0.0
    var c = 0
    i = -3
    while i < 50 {
        match m.get(i) {
            Some(v) => { s = s + v }
            None => { s = s - 1 }
        }
        match f.get(i) {
            Some(x) => { t = t + x }
            None => { }
        }
        match b.get(-i) {
            Some(_) => { c = c + 1 }
            None => { }
        }
        match m.remove(i + 1000) {
            Some(v) => { s = s + v }
            None => { m[i + 1000] = i }
        }
        print(i, s, c)
        i = i + 1
    }
    print(m.len(), t, c)
}
";

/// The map is the only object and the get's `Option` admission is the only admission of the loop (the
/// `print` of an `Int` allocates nothing): under one object the first get refuses before anything is printed.
const GETS_TIGHT: &str = "fn main() {
    let m: Map<Int, Int> = [:]
    var i = 0
    while i < 6 {
        m[i * 2] = i
        i = i + 1
    }
    var s = 0
    i = 0
    while i < 10 {
        match m.get(i) {
            Some(v) => { s = s + v }
            None => { s = s - 1 }
        }
        print(s)
        i = i + 1
    }
}
";

/// The compiled map match's `Int`-key get returning its value by type admits, charges and fails exactly as
/// the generic get (`map_get_fused`, the seam set): the same result (with the pc), output and step total, and the same
/// outcome at every swept limit (the admission of the `Option` that is not built included); the typed path ran
/// (counter) only with the seam clear.
#[test]
fn scalar_get_matches_the_generic_get_at_every_limit() {
    struct Off(bool);
    impl Drop for Off {
        fn drop(&mut self) {
            crate::native::GET_SCALAR_OFF.with(|c| c.set(self.0));
        }
    }
    let m = lower(GETS, true);
    let tight = lower(GETS_TIGHT, true);
    let take = || crate::native::GET_SCALAR.with(|c| c.replace(0));
    take();
    let mut a = fingerprint(&m);
    a.extend(fingerprint(&tight));
    assert!(take() > 0, "the scalar get ran");
    let b = {
        let _g = Off(crate::native::GET_SCALAR_OFF.with(|c| c.replace(true)));
        let mut b = fingerprint(&m);
        b.extend(fingerprint(&tight));
        assert_eq!(take(), 0, "no scalar get with the seam set");
        b
    };
    // Under one object (the map) the first get's admission refuses before any output.
    let one = run(
        &tight,
        &Limits {
            max_objects: 1,
            ..Limits::default()
        },
    );
    assert!(
        one.0.contains("ObjectLimitExceeded") && one.1.is_empty(),
        "the Option admission is the refusal: {one:?}"
    );
    assert_eq!(a.len(), b.len());
    for (x, y) in a.iter().zip(&b) {
        assert_eq!(x, y);
    }
    for kind in [
        "ObjectLimitExceeded",
        "HeapBytesExceeded",
        "StepBudgetExceeded",
        "KeyWorkLimitExceeded",
        "Ok(",
    ] {
        assert!(
            a.iter().any(|l| l.contains(kind)),
            "the sweep reaches {kind}"
        );
    }
}

/// Contained loops with every extension operation the workloads use (typed map write, map match get and
/// removal, set insert and contains, list push, index read and write, length), in the extension stretch.
const STRETCH: &str = "fn main() {
    let m: Map<Int, Int> = [:]
    let st: Set<Int> = Set::of()
    var l: List<Int> = []
    var i = 0
    var s = 0
    while i < 60 {
        m[i % 17] = i
        if st.insert(i % 13) {
            s = s + 1
        }
        l.push(i)
        match m.get(i % 11) {
            Some(v) => { s = s + v }
            None => { s = s - 1 }
        }
        match m.remove(i % 7) {
            Some(v) => { s = s + v }
            None => { m[i % 7] = i }
        }
        if st.contains(i % 5) {
            s = s + l[i / 2]
        }
        l[i / 3] = s % 100
        s = s + l.len() + m.len()
        i = i + 1
    }
    print(s, m.len(), st.len(), l.len())
}
";

/// The extension stretch's window running extension operations itself is observably the stretch leaving
/// and re-entering the window: the same result, output and step total, and the same outcome at every swept limit, with
/// the in-window path reached (counter) only with the seam clear; and the stretch is entered in both (the operations are
/// in a contained loop).
#[test]
fn in_window_extension_operations_match_the_stretch_at_every_limit() {
    struct Off(bool);
    impl Drop for Off {
        fn drop(&mut self) {
            crate::exec::EXT_IN_WINDOW_OFF.with(|c| c.set(self.0));
        }
    }
    let m = lower(STRETCH, true);
    let take = || crate::exec::EXT_IN_WINDOW.with(|c| c.replace(0));
    let stretch = || crate::exec::EXT_STOPS.with(|c| c.replace((0, 0))).1;
    take();
    stretch();
    let a = fingerprint(&m);
    assert!(take() > 0, "operations ran from the window");
    assert!(stretch() > 0, "the stretch was entered");
    let b = {
        let _g = Off(crate::exec::EXT_IN_WINDOW_OFF.with(|c| c.replace(true)));
        let b = fingerprint(&m);
        assert_eq!(take(), 0, "none from the window with the seam set");
        assert!(stretch() > 0, "the stretch was entered");
        b
    };
    assert_eq!(a.len(), b.len());
    for (x, y) in a.iter().zip(&b) {
        assert_eq!(x, y);
    }
    for kind in [
        "ObjectLimitExceeded",
        "HeapBytesExceeded",
        "StepBudgetExceeded",
        "KeyWorkLimitExceeded",
        "Ok(",
    ] {
        assert!(
            a.iter().any(|l| l.contains(kind)),
            "the sweep reaches {kind}"
        );
    }
}

/// The integrity check point before an extension operation run from the window: a fault latched by the
/// previous operation (a typed map write, defect injection) refuses the next one before it runs, exactly as when the
/// window leaves toward the stretch: `HeapIntegrity`, the same output, and no further extension operation entered.
#[test]
fn a_latched_fault_refuses_the_next_in_window_operation() {
    struct Off(bool);
    impl Drop for Off {
        fn drop(&mut self) {
            crate::exec::EXT_IN_WINDOW_OFF.with(|c| c.set(self.0));
            crate::coll_ops::LATCH_AFTER_MAP_SET.with(|c| c.set(false));
        }
    }
    let src = "fn main() {\n    let m: Map<Int, Int> = [:]\n    var i = 0\n    var s = 0\n    while i < 20 {\n        m[i] = i\n        match m.get(i) {\n            Some(v) => { s = s + v }\n            None => { }\n        }\n        i = i + 1\n    }\n    print(s)\n}\n";
    let m = lower(src, true);
    let run_latched = |no_window: bool| {
        let _g = Off(crate::exec::EXT_IN_WINDOW_OFF.with(|c| c.replace(no_window)));
        // The first typed write latches a fault after it completes; the get that follows must not run.
        crate::coll_ops::MAP_SET_INT_RUNS.with(|c| c.set(0));
        crate::exec::test_hooks::MAP_MATCHES.with(|c| c.set(0));
        let host = NativeHost::standard().with_collections();
        let reg = host.registry();
        let __imp2 = crate::test_imported(&m, &reg);
        let v = verify(&__imp2, &reg).expect("verifies");
        let main = m
            .functions
            .iter()
            .position(|f| f.name == "main")
            .expect("main") as u32;
        let mut out: Vec<u8> = Vec::new();
        crate::coll_ops::LATCH_AFTER_MAP_SET.with(|c| c.set(true));
        let res =
            crate::exec::execute_value(&v, &host, FuncIdx(main), &[], &mut out, &Limits::default());
        let gets = crate::exec::test_hooks::MAP_MATCHES.with(std::cell::Cell::get);
        let writes = crate::coll_ops::MAP_SET_INT_RUNS.with(std::cell::Cell::get);
        (
            format!("{res:?}"),
            String::from_utf8(out).expect("utf-8"),
            gets,
            writes,
        )
    };
    let in_window = run_latched(false);
    let stretch = run_latched(true);
    assert_eq!(in_window.0, "Err(HeapIntegrity)");
    assert_eq!(in_window, stretch, "the same refusal as the stretch");
    assert_eq!(
        (in_window.2, in_window.3),
        (0, 1),
        "the get after the latched write did not run"
    );
}

/// The larger direct index: keys spread over about three times the live count (as the map workload's), so growth takes
/// the larger direct index; lookups, overwrites, removals and a second fill.
const LARGER_INDEX_PROG: &str = "fn main() {
    let m: Map<Int, Int> = [:]
    var i = 0
    while i < 400 {
        m[(i * 7919) % 1200] = i
        i = i + 1
    }
    var s = 0
    i = 0
    while i < 600 {
        match m.get((i * 104729) % 1200) {
            Some(v) => { s = s + v }
            None => { s = s - 1 }
        }
        i = i + 1
    }
    i = 0
    while i < 1200 {
        match m.remove(i) {
            Some(v) => { s = s + v }
            None => { }
        }
        i = i + 3
    }
    print(m.len(), s)
}
";

/// The larger direct index changes no outcome except through retained bytes: the same result
/// (with the pc), output and step total, and the same outcome at every object limit, step budget and key-work limit;
/// at the swept heap-byte limits every difference is a byte refusal of the run with the larger index (it retains more index bytes),
/// counted; the larger index was used (counter) only when it is allowed.
#[test]
fn larger_direct_index_changes_only_byte_outcomes() {
    struct Off(bool);
    impl Drop for Off {
        fn drop(&mut self) {
            crate::collections::table::LARGER_INDEX_OFF.with(|c| c.set(self.0));
        }
    }
    let m = lower(LARGER_INDEX_PROG, true);
    let take = || crate::collections::table::LARGER_INDEX_GROWTHS.with(|c| c.replace(0));
    let split = |fp: Vec<String>| -> (Vec<String>, Vec<String>) {
        fp.into_iter().partition(|l| !l.starts_with("bytes "))
    };
    take();
    let (a, ab) = split(fingerprint(&m));
    assert!(take() > 0, "the larger index was used");
    let (b, bb) = {
        let _g = Off(crate::collections::table::LARGER_INDEX_OFF.with(|c| c.replace(true)));
        let r = split(fingerprint(&m));
        assert_eq!(take(), 0, "not with the larger index off");
        r
    };
    assert_eq!(a, b, "objects, steps, key work: identical");
    assert_eq!(ab.len(), bb.len());
    let mut differ = 0;
    for (x, y) in ab.iter().zip(&bb) {
        if x != y {
            differ += 1;
            assert!(
                x.contains("HeapBytesExceeded"),
                "a difference is a byte refusal: {x} vs {y}"
            );
        }
    }
    println!(
        "larger index: byte limits that differ: {differ} of {}",
        ab.len()
    );
}
