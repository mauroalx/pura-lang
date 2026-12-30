//! Collection paths at program level: every specialized collection path (direct and flattened `Int`-key paths, the
//! in-place commit, the compiled map match and key operations, the extension tier) against its generic reference.
//!
//! Every comparison runs the **same verified module** under different runtime seams (or the same source under
//! different compiler seams), and reads the collection a run returns through the result inspector, before teardown:
//! its entries in order, its generation, its live count, the heap's bytes and objects, `Table::check` and the heap's
//! exact accounting.

#![allow(clippy::too_many_lines)]

use std::cell::Cell;
use std::fmt::Write as _;
use std::thread::LocalKey;

use pura_bytecode::{verify, BytecodeModule, FuncIdx, Instr, Reg};
use pura_compile::{
    evaluate_consts, lower_module, set_coll_key_for_tests, set_map_match_for_tests,
    set_map_set_int_for_tests,
};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::collections::table::{self, MapEntry};
use crate::value::Value;
use crate::{Limits, NativeHost, StepBudget, StepPolicy};

// ---- seams -----------------------------------------------------------------------------------------------------

type Flag = &'static LocalKey<Cell<bool>>;

/// Every runtime seam that sends a specialized collection path (or the extension tier) to its generic reference.
/// `true` = generic. (`LARGER_INDEX_OFF` and `OPT_MATCH_OFF` are separate axes: they may change retained heap
/// bytes and, near a limit, admission; see KL-A5-07.)
fn runtime_seams() -> Vec<(&'static str, Flag)> {
    vec![
        ("DIRECT_FAST_PATHS_OFF", &table::DIRECT_FAST_PATHS_OFF),
        ("SET_KEY_INT_OFF", &table::SET_KEY_INT_OFF),
        ("SET_KEY_INT_DIRECT_OFF", &table::SET_KEY_INT_DIRECT_OFF),
        ("DENSE_REBUILD_OFF", &table::DENSE_REBUILD_OFF),
        ("DIRECT_INDEX_OFF", &table::DIRECT_INDEX_OFF),
        ("GET_FLAT_OFF", &table::GET_FLAT_OFF),
        ("MAP_FLAT_OFF", &table::MAP_FLAT_OFF),
        ("DIRECT_COMPACT_OFF", &table::DIRECT_COMPACT_OFF),
        ("SET_INSERT_FLAT_OFF", &table::SET_INSERT_FLAT_OFF),
        ("IN_PLACE_COMMIT_OFF", &table::IN_PLACE_COMMIT_OFF),
        ("GET_SCALAR_OFF", &crate::native::GET_SCALAR_OFF),
        ("GENERAL_ONLY", &crate::ext::GENERAL_ONLY),
        ("EXT_IN_WINDOW_OFF", &crate::exec::EXT_IN_WINDOW_OFF),
    ]
}

/// Sets flags for its lifetime and restores every previous value when dropped.
struct Seams(Vec<(Flag, bool)>);
impl Seams {
    fn set(flags: &[(Flag, bool)]) -> Seams {
        Seams(
            flags
                .iter()
                .map(|(f, v)| (*f, f.with(|c| c.replace(*v))))
                .collect(),
        )
    }
}
impl Drop for Seams {
    fn drop(&mut self) {
        for (f, v) in self.0.iter().rev() {
            f.with(|c| c.set(*v));
        }
    }
}

/// A runtime configuration: every runtime seam generic or not, the larger index on or off, the `Option` match
/// fusion on or off, plus individual overrides.
#[derive(Clone, Debug)]
struct Rt {
    generic: bool,
    larger_index: bool,
    opt_fused: bool,
    only: Option<&'static str>,
    extra: Vec<(Flag, bool)>,
}
impl Rt {
    fn on() -> Rt {
        Rt {
            generic: false,
            larger_index: false,
            opt_fused: true,
            only: None,
            extra: vec![],
        }
    }
    fn off() -> Rt {
        Rt {
            generic: true,
            ..Rt::on()
        }
    }
    fn apply(&self) -> Seams {
        let mut v: Vec<(Flag, bool)> = runtime_seams()
            .into_iter()
            .map(|(n, f)| (f, self.generic || self.only == Some(n)))
            .collect();
        v.push((&table::LARGER_INDEX_OFF, !self.larger_index));
        v.push((&crate::compact::OPT_MATCH_OFF, !self.opt_fused));
        v.extend(self.extra.iter().copied());
        Seams::set(&v)
    }
}

// ---- compile and run -------------------------------------------------------------------------------------------

/// Compiler seams: (typed map write, compiled map match, collection key op).
#[derive(Clone, Copy, Debug)]
struct Cc(bool, bool, bool);
const CC_ON: Cc = Cc(true, true, true);
const CC_OFF: Cc = Cc(false, false, false);

fn lower(src: &str, cc: Cc) -> BytecodeModule {
    struct Restore;
    impl Drop for Restore {
        fn drop(&mut self) {
            set_map_set_int_for_tests(true);
            set_map_match_for_tests(true);
            set_coll_key_for_tests(true);
        }
    }
    let _r = Restore;
    set_map_set_int_for_tests(cc.0);
    set_map_match_for_tests(cc.1);
    set_coll_key_for_tests(cc.2);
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

/// What a returned collection looks like before teardown.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Snap {
    kind: char,
    entries: Vec<(i64, i64)>,
    gen: u64,
    bytes: u64,
    objects: u32,
    check: Result<(), String>,
    accounting: bool,
}

/// The index mode of a returned table: (direct, overflow keys, index exponent, capacity, holes).
type Mode = (bool, u64, u8, u64, u64);

#[derive(Clone, Debug, PartialEq, Eq)]
struct Obs {
    res: String,
    out: String,
    /// Metered runs only.
    steps: Option<u64>,
    /// (error, steps (metered only), func, pc, live) of every raised error.
    raised: Vec<(String, Option<u64>, u32, usize, u32)>,
    live_after: Option<u32>,
    snap: Option<Snap>,
    mode: Option<Mode>,
}

impl Obs {
    /// Everything but the index mode.
    fn key(&self) -> Obs {
        Obs {
            mode: None,
            ..self.clone()
        }
    }
    /// Everything but the index mode and the heap bytes (the larger-index axis: KL-A5-07).
    fn key_no_bytes(&self) -> Obs {
        let mut o = self.key();
        if let Some(s) = &mut o.snap {
            s.bytes = 0;
        }
        o
    }
    /// The observables a different instruction stream keeps: output, error class, live counts, the collection.
    fn key_cross_compiler(&self) -> String {
        let class = self.res.split(['{', '(']).next().unwrap_or("").to_string();
        format!(
            "{class} | {} | {:?} | {:?}",
            self.out, self.live_after, self.snap
        )
    }
}

fn snapshot(v: &Value, st: &mut crate::frame::ExecState) -> (Option<Snap>, Option<Mode>, u64) {
    let steps = st.steps;
    let Value::Obj(h) = v else {
        return (None, None, steps);
    };
    let heap = &st.heap;
    let int = |v: &Value| match v {
        Value::Int(i) => *i,
        Value::Unit => 0,
        Value::Bool(b) => i64::from(*b),
        _ => -999_999,
    };
    if let Ok(t) = table::body::<MapEntry>(heap, h) {
        let mut entries = Vec::new();
        let mut p = 0;
        while let Some(q) = t.next_live(p) {
            let e = t.entry(q).expect("live entry");
            entries.push((int(&e.key), int(&e.value)));
            p = q + 1;
        }
        let s = Snap {
            kind: 'M',
            entries,
            gen: t.generation(),
            bytes: heap.bytes(),
            objects: heap.live(),
            check: t.check(heap),
            accounting: heap.accounting_holds(),
        };
        let m = (
            t.direct(),
            t.overflow_len(),
            t.index_bits(),
            t.cap(),
            t.holes(),
        );
        return (Some(s), Some(m), steps);
    }
    if let Ok(t) = table::body::<Value>(heap, h) {
        let mut entries = Vec::new();
        let mut p = 0;
        while let Some(q) = t.next_live(p) {
            entries.push((int(t.entry(q).expect("live entry")), 0));
            p = q + 1;
        }
        let s = Snap {
            kind: 'S',
            entries,
            gen: t.generation(),
            bytes: heap.bytes(),
            objects: heap.live(),
            check: t.check(heap),
            accounting: heap.accounting_holds(),
        };
        let m = (
            t.direct(),
            t.overflow_len(),
            t.index_bits(),
            t.cap(),
            t.holes(),
        );
        return (Some(s), Some(m), steps);
    }
    let heap = &mut st.heap;
    let n = crate::collections::list::len(heap, h).expect("a collection result");
    let mut entries = Vec::new();
    for i in 0..n {
        let x = crate::collections::list::get(heap, h, i).expect("element");
        entries.push((int(&x), 0));
        x.release(heap);
    }
    let gen = crate::collections::list::generation(heap, h).expect("generation");
    let s = Snap {
        kind: 'L',
        entries,
        gen,
        bytes: heap.bytes(),
        objects: heap.live(),
        check: Ok(()),
        accounting: heap.accounting_holds(),
    };
    (Some(s), None, steps)
}

fn finite(n: u64) -> StepPolicy {
    StepPolicy::Finite(StepBudget::new(n).expect("budget"))
}

fn metered() -> Limits {
    Limits {
        steps: finite(1 << 40),
        ..Limits::default()
    }
}

fn entry_of(m: &BytecodeModule, name: &str) -> u32 {
    m.functions
        .iter()
        .position(|f| f.name == name)
        .unwrap_or_else(|| panic!("function {name}")) as u32
}

/// One run of `entry(args)` under `rt` with `limits`.
fn run(m: &BytecodeModule, entry: &str, args: &[Value], rt: &Rt, limits: &Limits) -> Obs {
    let _s = rt.apply();
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(m, &reg).unwrap_or_else(|e| panic!("verifies: {e:?}"));
    let e = entry_of(m, entry);
    let metered = matches!(limits.steps, StepPolicy::Finite(_));
    let mut out: Vec<u8> = Vec::new();
    crate::exec::test_hooks::take_raised();
    crate::exec::test_hooks::LAST_LIVE.with(|l| l.set(None));
    let r = crate::exec::test_hooks::capture(
        || crate::exec::execute_value(&v, &host, FuncIdx(e), args, &mut out, limits),
        snapshot,
    );
    let raised = crate::exec::test_hooks::take_raised()
        .into_iter()
        .map(|x| (x.error, metered.then_some(x.steps), x.func, x.pc, x.live))
        .collect();
    let live_after = crate::exec::test_hooks::LAST_LIVE.with(Cell::get);
    let (res, snap, mode, steps) = match r {
        Ok((s, m, st)) => ("Ok".to_string(), s, m, metered.then_some(st)),
        Err(e) => (format!("{e:?}"), None, None, None),
    };
    Obs {
        res,
        out: String::from_utf8(out).expect("utf-8"),
        steps,
        raised,
        live_after,
        snap,
        mode,
    }
}

// ---- key classes -----------------------------------------------------------------------------------------------

const HASH_MUL: u64 = 0x9E37_79B9_7F4A_7C15;

fn inv_odd(a: u64) -> u64 {
    let mut x = a;
    for _ in 0..6 {
        x = x.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(x)));
    }
    assert_eq!(a.wrapping_mul(x), 1);
    x
}

/// `n` `Int` keys whose hashes share their top 32 bits (the same home at every index exponent, the same stored high
/// half): beyond the window they can only go to the overflow tree.
fn colliders(n: usize, c: u64) -> Vec<i64> {
    let inv = inv_odd(HASH_MUL);
    let mut out = Vec::new();
    let mut i = 1u64;
    while out.len() < n {
        let h = (c << 33) | i;
        let k = h.wrapping_mul(inv) as i64;
        assert_eq!(table::hash_int(k), h, "constructed collider");
        if k != i64::MIN && !(0..=64).contains(&k) {
            out.push(k);
        }
        i += 1;
    }
    out
}

fn lit(k: i64) -> String {
    if k < 0 {
        format!("(0 - {})", k.unsigned_abs())
    } else {
        format!("{k}")
    }
}

fn diff(a: &Obs, b: &Obs) -> String {
    format!("\n  A: {a:?}\n  B: {b:?}")
}

fn path_counters() -> Vec<(&'static str, u64)> {
    let t = |c: &'static LocalKey<Cell<u64>>| c.with(|c| c.replace(0));
    vec![
        ("MAP_SET_INT_RUNS", t(&crate::coll_ops::MAP_SET_INT_RUNS)),
        ("MAP_SET_FLAT", t(&table::MAP_SET_FLAT)),
        ("MAP_REMOVE_FLAT", t(&table::MAP_REMOVE_FLAT)),
        ("MAP_REMOVE_TREE", t(&table::MAP_REMOVE_TREE)),
        ("DIRECT_REMOVES", t(&table::DIRECT_REMOVES)),
        ("DIRECT_SETS", t(&table::DIRECT_SETS)),
        ("DIRECT_SETS_NEW", t(&table::DIRECT_SETS_NEW)),
        ("SET_INSERT_INT", t(&table::SET_INSERT_INT)),
        ("SET_INSERT_INT_DIRECT", t(&table::SET_INSERT_INT_DIRECT)),
        (
            "SET_CONTAINS_INT_DIRECT",
            t(&table::SET_CONTAINS_INT_DIRECT),
        ),
        ("IN_PLACE_COMMITS", t(&table::IN_PLACE_COMMITS)),
        ("INSTALL_COMMITS", t(&table::INSTALL_COMMITS)),
        ("DENSE_REBUILDS", t(&table::DENSE_REBUILDS)),
        ("DIRECT_COMPACTIONS", t(&table::DIRECT_COMPACTIONS)),
        ("COMPACTIONS", t(&table::COMPACTIONS)),
        ("TO_DIRECT_INDEX", t(&table::TO_DIRECT_INDEX)),
        ("TO_HASH_INDEX", t(&table::TO_HASH_INDEX)),
        ("LARGER_INDEX_GROWTHS", t(&table::LARGER_INDEX_GROWTHS)),
        ("LIST_PUSH_KEYS", t(&crate::exec::LIST_PUSH_KEYS)),
        ("MAP_MATCHES", t(&crate::exec::test_hooks::MAP_MATCHES)),
        ("OPT_MATCHES", t(&crate::exec::test_hooks::OPT_MATCHES)),
        ("GET_FLAT", t(&table::GET_FLAT)),
    ]
}
// ---- structural changes through every specialized path during an iteration ---------------------------------------

/// The prefill of a `Map<Int, Int>` (`'M'`) or `Set<Int>` (`'S'`) named `c` in index mode `mode`: 0 direct (keys
/// 0..40), 1 hash (plus key −5), 2 overflow (40 constructed colliders, then keys 0..10).
fn prefill(kind: char, mode: u8) -> String {
    let put = |k: &str| match kind {
        'M' => format!("    c[{k}] = 1\n"),
        _ => format!("    if c.insert({k}) {{ }}\n"),
    };
    let mut s = String::new();
    let ty = if kind == 'M' {
        "Map<Int, Int> = [:]"
    } else {
        "Set<Int> = Set::of()"
    };
    let _ = writeln!(s, "    let c: {ty}");
    if mode == 2 {
        for k in colliders(40, 0x1_2345_6789) {
            s.push_str(&put(&lit(k)));
        }
    }
    let n = if mode == 2 { 10 } else { 40 };
    let _ = writeln!(s, "    var i = 0\n    while i < {n} {{");
    s.push_str(&put("i").replace("    ", "        "));
    s.push_str("        i = i + 1\n    }\n");
    if mode == 1 {
        s.push_str(&put("(0 - 5)"));
    }
    s
}

/// (program, whether the operation is structural, label).
fn iteration_programs() -> Vec<(String, bool, String)> {
    let coll = colliders(48, 0x1_2345_6789);
    let mut v = Vec::new();
    let helper = "fn put(c: Map<Int, Int>, k: Int) {\n    c[k] = 9\n}\nfn sput(c: Set<Int>, k: Int) {\n    if c.insert(k) { }\n}\n";
    for mode in 0..3u8 {
        let keys: Vec<(i64, bool)> = match mode {
            0 => vec![(5, true), (41, false), (100_000, false), (-3, false)],
            1 => vec![(5, true), (-5, true), (41, false), (-7, false)],
            _ => vec![
                (coll[3], true),
                (coll[39], true),
                (5, true),
                (coll[45], false),
                (41, false),
            ],
        };
        for &(k, present) in &keys {
            let kl = lit(k);
            let map_ops: Vec<(String, bool, &str)> = vec![
                (format!("c[{kl}] = 2"), !present, "index write"),
                (
                    format!("match c.remove({kl}) {{\n            Some(x) => {{ print(x) }}\n            None => {{ }}\n        }}"),
                    present,
                    "map match remove",
                ),
                (
                    format!("match c.insert({kl}, 3) {{\n            Some(x) => {{ print(x) }}\n            None => {{ }}\n        }}"),
                    !present,
                    "insert",
                ),
                (
                    format!("match c.remove({kl}) {{\n            Some(x) => {{ print(x) }}\n            None => {{ }}\n        }}\n        c[{kl}] = 4"),
                    true,
                    "remove then reinsert",
                ),
                (format!("put(c, {kl})"), !present, "lent write"),
                (
                    format!("match c.get({kl}) {{\n            Some(x) => {{ print(x) }}\n            None => {{ }}\n        }}"),
                    false,
                    "get",
                ),
            ];
            for (op, structural, what) in map_ops {
                let src = format!(
                    "{helper}fn main() {{\n{}    for q in c.keys() {{\n        print(q)\n        {op}\n    }}\n    print(c.len())\n}}\n",
                    prefill('M', mode)
                );
                v.push((src, structural, format!("map mode {mode} key {k} {what}")));
            }
            let set_ops: Vec<(String, bool, &str)> = vec![
                (format!("if c.insert({kl}) {{ print(1) }}"), !present, "set insert"),
                (format!("if c.remove({kl}) {{ print(2) }}"), present, "set remove"),
                (format!("sput(c, {kl})"), !present, "lent set insert"),
                (format!("if c.contains({kl}) {{ print(3) }}"), false, "contains"),
                (
                    format!("if c.remove({kl}) {{ print(2) }}\n        if c.insert({kl}) {{ print(5) }}"),
                    true,
                    "set remove then reinsert",
                ),
            ];
            for (op, structural, what) in set_ops {
                let src = format!(
                    "{helper}fn main() {{\n{}    for q in c {{\n        print(q)\n        {op}\n    }}\n    print(c.len())\n}}\n",
                    prefill('S', mode)
                );
                v.push((src, structural, format!("set mode {mode} key {k} {what}")));
            }
        }
        // `clear` of a non-empty collection.
        for (kind, iter) in [('M', "c.keys()"), ('S', "c")] {
            let src = format!(
                "{helper}fn main() {{\n{}    for q in {iter} {{\n        print(q)\n        c.clear()\n    }}\n    print(c.len())\n}}\n",
                prefill(kind, mode)
            );
            v.push((src, true, format!("{kind} mode {mode} clear")));
        }
    }
    // Lists: push through the list push key, replacement, removal.
    for (op, structural, what) in [
        ("xs.push(q)", true, "push"),
        ("xs[0] = q", false, "replace"),
        ("if xs.len() > 3 { print(xs.remove(1)) }", true, "remove"),
    ] {
        let src = format!(
            "fn main() {{\n    let xs: List<Int> = [1, 2, 3, 4, 5]\n    for q in xs {{\n        print(q)\n        {op}\n    }}\n    print(xs.len())\n}}\n"
        );
        v.push((src, structural, format!("list {what}")));
    }
    v
}

/// A structural change made through any specialized path during a `for` raises `CollectionModifiedDuringIteration` at
/// the loop's next step iff it is structural (a new key, a removal of a present key, a remove-then-reinsert, a
/// non-empty `clear`, a push or a list removal); replacement, absent removal, present insertion and reads do not. Same
/// module across all runtime seams on, all off, each seam alone, the larger index and the `Option` match fusion off;
/// the generic bytecode on and off; plain and metered.
#[test]
fn a_structural_change_through_any_specialized_path_fails_the_iteration() {
    let progs = iteration_programs();
    path_counters();
    let mut runs = 0u64;
    let names: Vec<&'static str> = runtime_seams().into_iter().map(|(n, _)| n).collect();
    for (src, structural, what) in &progs {
        let on = lower(src, CC_ON);
        let off = lower(src, CC_OFF);
        for limits in [Limits::default(), metered()] {
            let a = run(&on, "main", &[], &Rt::on(), &limits);
            let raised = a.res.contains("CollectionModifiedDuringIteration");
            assert_eq!(
                raised, *structural,
                "{what}: an error iff structural {a:?}\n{src}"
            );
            if !raised {
                assert!(a.res == "Ok", "{what}: {a:?}");
            }
            assert_eq!(a.live_after, Some(0), "{what}");
            let mut cfgs: Vec<(String, Rt)> = vec![
                ("off".into(), Rt::off()),
                (
                    "larger_index".into(),
                    Rt {
                        larger_index: true,
                        ..Rt::on()
                    },
                ),
                (
                    "unfused".into(),
                    Rt {
                        opt_fused: false,
                        ..Rt::on()
                    },
                ),
            ];
            for n in &names {
                cfgs.push((
                    (*n).into(),
                    Rt {
                        only: Some(n),
                        ..Rt::on()
                    },
                ));
            }
            for (name, rt) in cfgs {
                let b = run(&on, "main", &[], &rt, &limits);
                assert_eq!(a.key(), b.key(), "{what}: on vs {name}{}", diff(&a, &b));
                runs += 1;
            }
            let k = run(&off, "main", &[], &Rt::on(), &limits);
            let kb = run(&off, "main", &[], &Rt::off(), &limits);
            assert_eq!(
                k.key(),
                kb.key(),
                "{what}: generic bytecode on vs off{}",
                diff(&k, &kb)
            );
            assert_eq!(
                a.key_cross_compiler(),
                k.key_cross_compiler(),
                "{what}: compiler axis"
            );
            runs += 3;
        }
    }
    let c = path_counters();
    assert!(runs > 0);
    for name in [
        "MAP_SET_INT_RUNS",
        "DIRECT_SETS_NEW",
        "DIRECT_REMOVES",
        "MAP_REMOVE_FLAT",
        "MAP_REMOVE_TREE",
        "SET_INSERT_INT",
        "SET_INSERT_INT_DIRECT",
        "IN_PLACE_COMMITS",
        "INSTALL_COMMITS",
        "LIST_PUSH_KEYS",
        "MAP_MATCHES",
        "TO_HASH_INDEX",
    ] {
        let v = c.iter().find(|(n, _)| *n == name).map(|x| x.1).unwrap_or(0);
        assert!(v > 0, "path {name} reached: {c:?}");
    }
}

// ---- operand aliases the verifier admits -------------------------------------------------------------------------

const ALIAS_SRC: &str = "fn mk() -> Map<Int, Int> {
    let m: Map<Int, Int> = [:]
    var i = 0
    while i < 6 {
        m[i] = i * 10
        i = i + 1
    }
    return m
}
fn main() {
    let m = mk()
    let xs: List<Int> = [7, 8, 9]
    var s = 0
    match m.remove(3) {
        Some(v) => { s = s + v }
        None => { s = s - 1 }
    }
    match m.get(4) {
        Some(v) => { s = s + v }
        None => { s = s - 1 }
    }
    let k = 2
    m[k] = k
    print(xs[1], m.get(2), s)
    for a, b in m.entries() {
        print(a, b)
    }
    print(m)
}
";

const MAP_INDEX_SRC: &str = "fn main() {
    let m: Map<Int, String> = [1: \"a\", 2: \"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\"]
    let k = 2
    let s = m[k]
    print(s)
}
";

fn main_code(m: &mut BytecodeModule) -> &mut Vec<Instr> {
    &mut m
        .functions
        .iter_mut()
        .find(|f| f.name == "main")
        .expect("main")
        .code
}

/// Rewrites one shape; returns the number of rewritten sites.
fn rewrite(m: &mut BytecodeModule, form: &str) -> usize {
    let code = main_code(m);
    let mut n = 0;
    for j in 0..code.len() {
        match (form, code[j].clone()) {
            (
                "indexget dst==coll",
                Instr::IndexGet {
                    dst: d, coll: to, ..
                },
            )
            | (
                "indexget dst==key",
                Instr::IndexGet {
                    dst: d, key: to, ..
                },
            ) => {
                if let Instr::IndexGet { dst, .. } = &mut code[j] {
                    *dst = to;
                }
                match &mut code[j + 1] {
                    Instr::Move { src, .. } if *src == d => *src = to,
                    other => panic!("the value is moved: {other:?}"),
                }
                n += 1;
            }
            (
                "callnativet dst==arg1",
                Instr::CallNativeT {
                    base,
                    argc: 2,
                    dst: d,
                    ..
                },
            ) if d == base => {
                let a1 = Reg(base.0 + 1);
                if let Instr::CallNativeT { dst, .. } = &mut code[j] {
                    *dst = a1;
                }
                match &mut code[j + 1] {
                    Instr::Move { src, .. } if *src == d => *src = a1,
                    other => panic!("the result is moved: {other:?}"),
                }
                n += 1;
            }
            _ => {}
        }
    }
    n
}

/// Operand aliases the verifier admits but the compiler does not emit: an `IndexGet` writing its value over its
/// collection (the only reference to it) or over its key, on a list and on a map; a `CallNativeT` writing its result
/// into its second argument register. Each runs with the output of the unaliased program in every tier and seam
/// configuration, plain and metered, with every object released, and the same observables across tiers.
#[test]
fn admitted_operand_aliases_run_as_the_unaliased_program() {
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let cases: &[(&str, &str)] = &[
        (ALIAS_SRC, "indexget dst==coll"),
        (ALIAS_SRC, "indexget dst==key"),
        (MAP_INDEX_SRC, "indexget dst==coll"),
        (MAP_INDEX_SRC, "indexget dst==key"),
        (ALIAS_SRC, "callnativet dst==arg1"),
    ];
    for (src, form) in cases {
        let base = lower(src, CC_ON);
        let mut m = base.clone();
        let n = rewrite(&mut m, form);
        assert!(n > 0, "{form}: a site");
        assert_ne!(
            format!("{:?}", m.functions),
            format!("{:?}", base.functions),
            "{form}: rewritten"
        );
        verify(&m, &reg).unwrap_or_else(|e| panic!("{form}: admitted by the verifier: {e:?}"));
        for limits in [Limits::default(), metered()] {
            let reference = run(&base, "main", &[], &Rt::on(), &limits);
            assert_eq!(reference.res, "Ok", "{form}: the unaliased program");
            for (name, rt) in [
                ("on", Rt::on()),
                ("off", Rt::off()),
                (
                    "general",
                    Rt {
                        only: Some("GENERAL_ONLY"),
                        ..Rt::on()
                    },
                ),
                (
                    "unfused",
                    Rt {
                        opt_fused: false,
                        ..Rt::on()
                    },
                ),
            ] {
                let a = run(&m, "main", &[], &rt, &limits);
                assert_eq!(
                    a.live_after,
                    Some(0),
                    "{form} {name}: every object released {a:?}"
                );
                assert_eq!(a.res, "Ok", "{form} {name}: {a:?}");
                assert_eq!(
                    a.out, reference.out,
                    "{form} {name}: same output as unaliased"
                );
            }
            let x = run(&m, "main", &[], &Rt::on(), &limits);
            let y = run(&m, "main", &[], &Rt::off(), &limits);
            assert_eq!(x.key(), y.key(), "{form}: tiers{}", diff(&x, &y));
        }
    }
}

// ---- index mode transitions under constructed colliding keys, every prefix --------------------------------------

fn transitions_program() -> (String, usize) {
    let coll = colliders(40, 0x3_0303_0303);
    let mut ops: Vec<String> = Vec::new();
    for i in 0..40 {
        ops.push(format!("c[{i}] = {i}"));
    }
    ops.push("c[0 - 5] = 5".into());
    for k in &coll {
        ops.push(format!("c[{}] = 1", lit(*k)));
    }
    let rm = |k: String| {
        format!("match c.remove({k}) {{\n        Some(x) => {{ acc = acc + x }}\n        None => {{ acc = acc - 1 }}\n    }}")
    };
    for k in coll.iter().rev() {
        ops.push(rm(lit(*k)));
    }
    ops.push(rm("(0 - 5)".into()));
    for i in 0..36 {
        ops.push(rm(format!("{i}")));
    }
    for i in 0..24 {
        ops.push(format!("c[{i}] = {}", i + 100));
    }
    ops.push("c[1099511627776] = 7".into());
    for k in coll.iter().take(36) {
        ops.push(format!("c[{}] = 2", lit(*k)));
    }
    for i in 0..24 {
        ops.push(rm(format!("{i}")));
    }
    let mut s = String::from(
        "fn build(n: Int) -> Map<Int, Int> {\n    var c: Map<Int, Int> = [:]\n    var acc = 0\n",
    );
    for (i, op) in ops.iter().enumerate() {
        let _ = writeln!(
            s,
            "    {op}\n    if n == {i} {{\n        print(acc)\n        return c\n    }}"
        );
    }
    s.push_str("    return c\n}\nfn main() { }\n");
    (s, ops.len())
}

/// Index mode transitions: direct → (key −5) hash in place → colliders beyond the window (overflow tree) → removals
/// (shrink) → dense re-entry → a huge key → colliders again → removals. Every prefix: `check`, exact accounting, never
/// direct with a non-empty overflow tree, and identical observables with every seam on, all off, the conversion forced
/// not to fit (retained bytes aside), and the hash mode only.
#[test]
fn index_mode_transitions_agree_at_every_prefix() {
    let (src, n) = transitions_program();
    let m = lower(&src, CC_ON);
    let mut modes = Vec::new();
    let mut nofit_tree = 0u64;
    for i in 0..n as i64 {
        let args = [Value::Int(i)];
        let a = run(&m, "build", &args, &Rt::on(), &metered());
        let s = a.snap.as_ref().expect("map");
        assert_eq!(s.check, Ok(()), "prefix {i}");
        assert!(s.accounting, "prefix {i}");
        let md = a.mode.expect("mode");
        assert!(
            !(md.0 && md.1 > 0),
            "prefix {i}: direct mode with a non-empty tree {md:?}"
        );
        modes.push(md);
        for (name, rt) in [
            ("off", Rt::off()),
            (
                "nofit",
                Rt {
                    extra: vec![(&table::FORCE_DIRECT_NOFIT, true)],
                    ..Rt::on()
                },
            ),
            (
                "hash only",
                Rt {
                    only: Some("DIRECT_INDEX_OFF"),
                    ..Rt::on()
                },
            ),
        ] {
            let b = run(&m, "build", &args, &rt, &metered());
            if name == "nofit" {
                // A failed conversion is not retried until the next re-layout: a later shrink keeps the direct index at
                // the exponent the key range needs, so the retained bytes may differ.
                assert_eq!(
                    a.key_no_bytes(),
                    b.key_no_bytes(),
                    "prefix {i}: on vs {name}{}",
                    diff(&a, &b)
                );
            } else {
                assert_eq!(a.key(), b.key(), "prefix {i}: on vs {name}{}", diff(&a, &b));
            }
            if let Some(mb) = b.mode {
                // A failed in-place conversion keeps the direct index and links out-of-range keys in the tree by
                // design; the fast paths then decline (they require an empty tree).
                if mb.0 && mb.1 > 0 {
                    assert_eq!(
                        name, "nofit",
                        "prefix {i}: direct with a tree only after a failed conversion {mb:?}"
                    );
                    nofit_tree += 1;
                }
            }
            assert_eq!(
                b.snap.as_ref().map(|s| s.check.clone()),
                Some(Ok(())),
                "prefix {i} {name}"
            );
        }
    }
    let tree_max = modes.iter().map(|m| m.1).max().unwrap_or(0);
    let first_hash = modes.iter().position(|m| !m.0).unwrap_or(usize::MAX);
    assert!(
        modes[39].0 && !modes[40].0 && modes[40].2 > 0,
        "direct at 40 dense keys, hash at the negative key: {:?}",
        &modes[38..42]
    );
    assert!(tree_max > 0, "colliders reached the overflow tree");
    assert!(
        modes.iter().skip(first_hash).any(|m| m.0),
        "the dense keys re-entered direct mode after the hash mode"
    );
    assert!(
        nofit_tree > 0,
        "the failed-conversion state (direct index, non-empty tree) was compared"
    );
}
