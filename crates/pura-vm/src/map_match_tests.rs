//! Format 11 — the compiled map match (`Instr::MapMatch`, opcode 53): `match m.get(k)` / `match m.remove(k)` with
//! a `Some(v)` arm and a `None` arm, selected by static shape at lowering, verified, and run without the `Option` value.
//!
//! Each program is lowered with the compiled form enabled and disabled (the generic `CallNativeT` + tag test, which the
//! VM fuses at load time) and run in the same binary. Required: identical output and outcome class at every object
//! and heap-byte limit (the admission of the `Option` the member would allocate is still checked); counters prove which
//! path ran (the extension entry, or the general dispatch). The verifier and the decoder refuse malformed operands,
//! types and targets.

use pura_bytecode::{verify, BytecodeModule, FuncIdx, Instr, MapMatchOp, PrimTy, Reg};
use pura_compile::{evaluate_consts, lower_module, set_map_match_for_tests};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::{Limits, NativeHost};

/// Restores the compiler switch when dropped.
struct Mm;
impl Drop for Mm {
    fn drop(&mut self) {
        set_map_match_for_tests(true);
    }
}

fn lower(src: &str, mm: bool) -> BytecodeModule {
    let _g = Mm;
    set_map_match_for_tests(mm);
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

/// The outcome class: `Ok` or the error variant's name (its pc differs between the two forms).
fn class(r: &(String, String)) -> String {
    match r.0.strip_prefix("Err(") {
        None => "Ok".to_string(),
        Some(inner) => {
            let cut = inner.find(['{', '(', ' ', ')']).unwrap_or(inner.len());
            format!("Err {}", &inner[..cut])
        }
    }
}

fn map_matches(m: &BytecodeModule) -> Vec<(MapMatchOp, bool, PrimTy)> {
    m.functions
        .iter()
        .flat_map(|f| f.code.iter())
        .filter_map(|i| match i {
            Instr::MapMatch { op, dst, val, .. } => Some((*op, dst.is_some(), *val)),
            _ => None,
        })
        .collect()
}

fn counters() -> (u64, u64, u64) {
    (
        crate::exec::test_hooks::MAP_MATCHES.with(std::cell::Cell::get),
        crate::ext::MAP_MATCH_EXT.with(std::cell::Cell::get),
        crate::exec::test_hooks::OPT_MATCHES.with(std::cell::Cell::get),
    )
}

fn reset_counters() {
    crate::exec::test_hooks::MAP_MATCHES.with(|c| c.set(0));
    crate::ext::MAP_MATCH_EXT.with(|c| c.set(0));
    crate::exec::test_hooks::OPT_MATCHES.with(|c| c.set(0));
}

/// One verifier case: a name, the mutation of the map match, the expected error text.
type Case = (&'static str, Box<dyn Fn(&mut Instr)>, &'static str);

fn main_of(body: &str) -> String {
    format!("fn mk() -> Map<Int, Int> {{\n    return [:]\n}}\n\nfn f(x: Int) -> Int {{\n    return x + 1\n}}\n\nfn main() {{\n{body}\n}}\n")
}

const FILL: &str = "    let m: Map<Int, Int> = [:]\n    var i = 0\n    while i < 8 {\n        m[i] = i * 3\n        i = i + 1\n    }\n    var s = 0\n";

/// The selection is by static shape only: the receiver a local `Map<K, V>` with an inline scalar `V`, a call-free key
/// without a heap temporary, and exactly a `Some(binding | _)` arm and a `None` (or trailing `_`) arm, in either order.
/// Every other shape keeps the generic call.
#[test]
fn selection_is_by_static_shape_only() {
    let selected = [
        // Some first, bound.
        ("    match m.get(3) {\n        Some(v) => { s = s + v }\n        None => { }\n    }", (MapMatchOp::Get, true, PrimTy::Int)),
        // None first.
        ("    match m.get(i % 5) {\n        None => { s = s - 1 }\n        Some(v) => { s = s + v }\n    }", (MapMatchOp::Get, true, PrimTy::Int)),
        // A trailing wildcard and an unbound payload; remove.
        ("    match m.remove(2) {\n        Some(_) => { s = s + 1 }\n        _ => { }\n    }", (MapMatchOp::Remove, false, PrimTy::Int)),
        // An expression match (arms with values).
        ("    let y = match m.get(1) {\n        Some(v) => v + 1\n        None => 0\n    }\n    s = s + y", (MapMatchOp::Get, true, PrimTy::Int)),
    ];
    for (body, want) in selected {
        let src = main_of(&format!("{FILL}{body}\n    print(s)"));
        let on = lower(&src, true);
        assert_eq!(map_matches(&on), vec![want], "{body}");
        let off = lower(&src, false);
        assert!(map_matches(&off).is_empty(), "{body}: the switch");
        assert_eq!(
            run(&on, &Limits::default()),
            run(&off, &Limits::default()),
            "{body}"
        );
    }
    // Float and Bool values.
    let src = main_of("    let a: Map<Int, Float> = [:]\n    a[1] = 0.5\n    let b: Map<Int, Bool> = [:]\n    b[1] = true\n    var g = 0.0\n    match a.get(1) {\n        Some(x) => { g = g + x }\n        None => { }\n    }\n    match b.remove(1) {\n        Some(t) => { print(t) }\n        None => { }\n    }\n    print(g)");
    let on = lower(&src, true);
    assert_eq!(
        map_matches(&on),
        vec![
            (MapMatchOp::Get, true, PrimTy::Float),
            (MapMatchOp::Remove, true, PrimTy::Bool)
        ]
    );
    assert_eq!(
        run(&on, &Limits::default()),
        run(&lower(&src, false), &Limits::default())
    );
    let generic = [
        // A heap value type.
        "    let w: Map<Int, String> = [:]\n    w[1] = \"a\"\n    match w.get(1) {\n        Some(v) => { print(v) }\n        None => { }\n    }",
        // A receiver that is not a local.
        "    match mk().get(1) {\n        Some(v) => { s = s + v }\n        None => { }\n    }",
        // A key that calls.
        "    match m.get(f(1)) {\n        Some(v) => { s = s + v }\n        None => { }\n    }",
        // A literal sub-pattern.
        "    match m.get(1) {\n        Some(3) => { s = s + 1 }\n        _ => { }\n    }",
    ];
    for body in generic {
        let src = main_of(&format!("{FILL}{body}\n    print(s)"));
        let on = lower(&src, true);
        assert!(
            map_matches(&on).is_empty(),
            "{body}: keeps the generic call"
        );
        assert!(
            on.functions
                .iter()
                .flat_map(|f| f.code.iter())
                .any(|i| matches!(i, Instr::CallNativeT { .. })),
            "{body}"
        );
    }
    // A string key read in place is selected.
    let src = main_of(&format!("{FILL}    let w: Map<String, Int> = [:]\n    let p = \"a\"\n    w[p] = 4\n    match w.get(p) {{\n        Some(v) => {{ s = s + v }}\n        None => {{ }}\n    }}\n    print(s)"));
    assert_eq!(map_matches(&lower(&src, true)).len(), 1);
    assert_eq!(
        run(&lower(&src, true), &Limits::default()),
        run(&lower(&src, false), &Limits::default())
    );
}

/// The program of the admission sweep: gets and removes (hits and misses) between allocations, with the progress
/// printed every iteration, so the output locates the refusal.
const SWEEP: &str = "fn main() {\n    let m: Map<Int, Int> = [:]\n    var i = 0\n    while i < 12 {\n        m[i] = i\n        i = i + 1\n    }\n    var s = 0\n    var t: List<Int> = []\n    i = 0\n    while i < 16 {\n        match m.get(i) {\n            Some(v) => {\n                s = s + v\n                t = [s, v, i]\n            }\n            None => { t = [i] }\n        }\n        match m.remove(i % 5) {\n            Some(v) => { s = s + v }\n            None => { m[i % 5] = i }\n        }\n        print(i, s, t.len())\n        i = i + 1\n    }\n}\n";

/// The tight sweep program: the map is the only object, so the admission of the `Option` a map match would allocate is
/// the first refusal under a tight object or byte limit (the mutant that skips it completes where this refuses).
const SWEEP_TIGHT: &str = "fn main() {\n    let m: Map<Int, Int> = [:]\n    var i = 0\n    while i < 12 {\n        m[i] = i\n        i = i + 1\n    }\n    var s = 0\n    i = 0\n    while i < 16 {\n        match m.get(i) {\n            Some(v) => { s = s + v }\n            None => { s = s - 1 }\n        }\n        match m.remove(i % 7) {\n            Some(v) => { s = s + v }\n            None => { s = s + 100 }\n        }\n        print(i, s)\n        i = i + 1\n    }\n}\n";

/// Every object limit 0..=48 and every heap-byte limit 0..=8192 (step 8): the outcome class and the output (the
/// progress up to the refusal) of the compiled form, for the sweep program.
pub(crate) fn admission_fingerprint(m: &BytecodeModule) -> Vec<String> {
    admission_fingerprint_of(m, "")
}

/// [`admission_fingerprint`] with every line prefixed by `tag`.
pub(crate) fn admission_fingerprint_of(m: &BytecodeModule, tag: &str) -> Vec<String> {
    let mut out = Vec::new();
    for n in 0..=48u32 {
        let r = run(
            m,
            &Limits {
                max_objects: n,
                ..Limits::default()
            },
        );
        out.push(format!(
            "{tag}objects {n}: {} | {}",
            class(&r),
            r.1.replace('\n', "/")
        ));
    }
    for b in (0..=8192u64).step_by(8) {
        let r = run(
            m,
            &Limits {
                max_heap_bytes: b,
                ..Limits::default()
            },
        );
        out.push(format!(
            "{tag}bytes {b}: {} | {}",
            class(&r),
            r.1.replace('\n', "/")
        ));
    }
    out
}

/// The compiled form admits exactly as the load-time fused form (the R2V1 path, which this binary still runs for the
/// generic lowering): at every object and heap-byte limit, the same outcome class and the same output. The sweep
/// reaches refusals of both kinds and completions. With `R2B_ADMISSION_DUMP` set, the fingerprint is also written to
/// that file (compared outside the test with the same sweep run by the R2V1 tree).
#[test]
fn admission_matches_the_fused_form_at_every_limit() {
    let on = lower(SWEEP, true);
    let off = lower(SWEEP, false);
    let on_t = lower(SWEEP_TIGHT, true);
    let off_t = lower(SWEEP_TIGHT, false);
    assert_eq!(map_matches(&on).len(), 2);
    assert_eq!(map_matches(&on_t).len(), 2);
    reset_counters();
    let mut a = admission_fingerprint(&on);
    a.extend(admission_fingerprint_of(&on_t, "tight "));
    let (mm, ext, opt) = counters();
    assert!(
        mm > 0 && ext > 0 && opt == 0,
        "the compiled path ran: {mm} {ext} {opt}"
    );
    reset_counters();
    let mut b = admission_fingerprint(&off);
    b.extend(admission_fingerprint_of(&off_t, "tight "));
    let (mm, _, opt) = counters();
    assert!(mm == 0 && opt > 0, "the fused path ran: {mm} {opt}");
    for (x, y) in a.iter().zip(&b) {
        assert_eq!(x, y, "admission differs");
    }
    assert_eq!(a.len(), b.len());
    // The tight program refuses at its first map match under one object (the map alone fits): the admission of the
    // `Option` that is never built is what refuses.
    assert!(
        a.contains(&"tight objects 1: Err ObjectLimitExceeded | ".to_string()),
        "the Option admission is the first refusal"
    );
    for kind in ["Err ObjectLimitExceeded", "Err HeapBytesExceeded", "Ok"] {
        assert!(
            a.iter().any(|l| l.contains(kind)),
            "the sweep reaches {kind}: {:?}",
            &a[..4]
        );
    }
}

/// With the extension tier forced off, the compiled map match runs through the general dispatch (the same
/// implementation): same outcomes, and the counters show the general path (no extension entry).
#[test]
fn the_general_dispatch_form_matches() {
    struct G;
    impl Drop for G {
        fn drop(&mut self) {
            crate::ext::GENERAL_ONLY.with(|g| g.set(false));
        }
    }
    let on = lower(SWEEP, true);
    let reference = run(&on, &Limits::default());
    let _g = G;
    crate::ext::GENERAL_ONLY.with(|g| g.set(true));
    reset_counters();
    let general = run(&on, &Limits::default());
    let (mm, ext, _) = counters();
    assert!(mm > 0 && ext == 0, "general path: {mm} {ext}");
    assert_eq!(general, reference);
    for n in [0u32, 1, 2, 3, 5, 8] {
        let lim = Limits {
            max_objects: n,
            ..Limits::default()
        };
        let x = run(&on, &lim);
        crate::ext::GENERAL_ONLY.with(|g| g.set(false));
        let y = run(&on, &lim);
        crate::ext::GENERAL_ONLY.with(|g| g.set(true));
        assert_eq!((class(&x), x.1), (class(&y), y.1), "objects {n}");
    }
}

/// The verifier refuses a malformed map match: each mutation of the one `MapMatch` of a valid module is refused for
/// its reason, and the unmutated module verifies.
#[test]
fn the_verifier_refuses_malformed_map_matches() {
    let src = main_of(&format!("{FILL}    match m.get(3) {{\n        Some(v) => {{ s = s + v }}\n        None => {{ }}\n    }}\n    print(s)"));
    let good = lower(&src, true);
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    assert!(verify(&crate::test_imported(&good, &reg), &reg).is_ok());
    let main = good
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main");
    let at = good.functions[main]
        .code
        .iter()
        .position(|i| matches!(i, Instr::MapMatch { .. }))
        .expect("a map match");
    let Instr::MapMatch {
        map,
        key,
        dst,
        none,
        ..
    } = good.functions[main].code[at]
    else {
        unreachable!()
    };
    let dst = dst.expect("bound");
    let nregs = good.functions[main].num_registers;
    let code_len = good.functions[main].code.len() as u32;
    // The first `None`-edge instruction must not read `dst`; the `Some` arm's first instruction does.
    let some_first = at as u32 + 1;
    let mutate = |f: &dyn Fn(&mut Instr)| {
        let mut m = good.clone();
        f(&mut m.functions[main].code[at]);
        verify(&crate::test_imported(&m, &reg), &reg)
            .map(|_| ())
            .map_err(|e| format!("{e:?}"))
    };
    let cases: Vec<Case> = vec![
        (
            "value type",
            Box::new(|i| {
                if let Instr::MapMatch { val, .. } = i {
                    *val = PrimTy::Float
                }
            }),
            "map match value type differs",
        ),
        (
            "key type",
            Box::new(move |i| {
                if let Instr::MapMatch { key, .. } = i {
                    *key = map
                }
            }),
            "key type differs",
        ),
        (
            "not a map",
            Box::new(move |i| {
                if let Instr::MapMatch { map: mr, .. } = i {
                    *mr = key
                }
            }),
            "not a collection",
        ),
        (
            "dst overlaps",
            Box::new(move |i| {
                if let Instr::MapMatch { dst: d, .. } = i {
                    *d = Some(map)
                }
            }),
            "destination overlaps",
        ),
        (
            "target",
            Box::new(move |i| {
                if let Instr::MapMatch { none: n, .. } = i {
                    *n = pura_bytecode::CodeOffset(code_len)
                }
            }),
            "JumpTargetOutOfRange",
        ),
        (
            "register",
            Box::new(move |i| {
                if let Instr::MapMatch { map: mr, .. } = i {
                    *mr = Reg(nregs)
                }
            }),
            "RegisterOutOfFrame",
        ),
        (
            "inline scalar",
            Box::new(|i| {
                if let Instr::MapMatch { val, .. } = i {
                    *val = PrimTy::Str
                }
            }),
            "not an inline scalar",
        ),
    ];
    for (name, f, want) in cases {
        let e = mutate(&*f).expect_err(name);
        assert!(e.contains(want), "{name}: {e}");
    }
    // The destination is defined on the `Some` edge only: with a fresh destination register (written by nothing
    // else; the `Some` arm's read renamed to it), the module verifies; with the `none` target moved to that read, the
    // read is reached on the `None` edge and is refused as uninitialized.
    let fresh = |none_to_read: bool| {
        let mut m = good.clone();
        let f = &mut m.functions[main];
        let r = Reg(f.num_registers);
        f.num_registers += 1;
        if let Instr::MapMatch {
            dst: d, none: n, ..
        } = &mut f.code[at]
        {
            *d = Some(r);
            if none_to_read {
                *n = pura_bytecode::CodeOffset(some_first);
            }
        }
        match &mut f.code[some_first as usize] {
            Instr::IntArith { a, b, .. } => {
                for x in [a, b] {
                    if *x == dst {
                        *x = r;
                    }
                }
            }
            other => panic!("the Some arm starts with the addition: {other:?}"),
        }
        verify(&crate::test_imported(&m, &reg), &reg)
            .map(|_| ())
            .map_err(|e| format!("{e:?}"))
    };
    assert_eq!(fresh(false), Ok(()), "defined on the Some edge");
    let e = fresh(true).expect_err("read on the None edge");
    assert!(e.contains("UseOfUninitializedRegister"), "{e}");
    let _ = (dst, none);
}

/// The decoder refuses malformed map match bytes (operation, destination flag, value type, target, truncation), and a
/// module headed with the previous format (10) is refused by version.
#[test]
fn the_decoder_refuses_malformed_map_match_bytes() {
    let src = main_of(&format!("{FILL}    match m.get(3) {{\n        Some(v) => {{ s = s + v }}\n        None => {{ }}\n    }}\n    print(s)"));
    let good = lower(&src, true);
    let bytes = pura_bytecode::encode(&good).expect("encode");
    let main = good
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main");
    let Some(&Instr::MapMatch {
        map,
        key,
        dst,
        none,
        ..
    }) = good.functions[main]
        .code
        .iter()
        .find(|i| matches!(i, Instr::MapMatch { .. }))
    else {
        unreachable!()
    };
    // opcode, op, map, key, dst flag, dst, value type, target.
    let mut pat = vec![53u8, 0];
    pat.extend_from_slice(&map.0.to_le_bytes());
    pat.extend_from_slice(&key.0.to_le_bytes());
    pat.push(1);
    pat.extend_from_slice(&dst.expect("bound").0.to_le_bytes());
    pat.push(PrimTy::Int.to_byte());
    pat.extend_from_slice(&none.0.to_le_bytes());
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
    assert!(patched(1, &[2]).contains("map match operation"));
    assert!(patched(10, &[2]).contains("map match destination flag"));
    assert!(patched(15, &[4]).contains("map match value type"));
    assert!(patched(15, &[0x0A]).contains("map match value type"));
    assert!(patched(16, &u32::MAX.to_le_bytes()).contains("map match target"));
    let e = pura_bytecode::decode(&bytes[..at + 12]).expect_err("truncated");
    assert!(format!("{e:?}").contains("UnexpectedEof"), "{e:?}");
    let mut v10 = bytes.clone();
    v10[4..6].copy_from_slice(&10u16.to_le_bytes());
    assert_eq!(
        pura_bytecode::decode(&v10).unwrap_err(),
        pura_bytecode::DecodeError::UnsupportedVersion {
            found: 10,
            expected: 13
        }
    );
}

/// Every slot reserved outside the member range, with its owner. The list is checked at build time
/// (`ext::check_reserved_slots`: pairwise distinct, outside the member range); this test pins the assignment, the
/// member range and the ownership classification of all 256 slots (the self-call slot has no table row, so the
/// ownership test of the table counts it as unowned).
#[test]
fn reserved_extension_slots_and_their_owners() {
    let want: [(u8, &str); 10] = [
        (0, "IndexGet"),
        (1, "IndexSet"),
        (2, "Len"),
        (u8::MAX - 6, "CollKey set"),
        (u8::MAX - 5, "MapSetInt"),
        (u8::MAX - 4, "MapMatch"),
        (u8::MAX - 3, "self call"),
        (u8::MAX - 2, "CollKey"),
        (u8::MAX - 1, "GetUpval"),
        (u8::MAX, "SetUpval"),
    ];
    assert_eq!(crate::ext::RESERVED_SLOTS, want);
    assert_eq!(crate::ext::SLOT_SELF_CALL, u8::MAX - 3);
    assert_eq!(crate::ext::SLOT_GET_UPVAL, u8::MAX - 1);
    let first = crate::ext::SLOT_MEMBER_FOR_TEST;
    let members = first..first + crate::native::CollMember::COUNT;
    assert_eq!(members, 3..11, "the member range");
    let (mut member, mut reserved, mut free, mut unowned) = (0, 0, 0, 0);
    for slot in 0..=u8::MAX {
        let owners: Vec<&str> = want
            .iter()
            .filter(|(s, _)| *s == slot)
            .map(|(_, o)| *o)
            .collect();
        let in_members = members.contains(&slot);
        assert!(
            owners.len() + usize::from(in_members) <= 1,
            "slot {slot} has more than one owner: {owners:?} member={in_members}"
        );
        match (owners.first(), in_members) {
            (Some(_), _) => reserved += 1,
            (None, true) => member += 1,
            (None, false) => free += 1,
        }
        let table_owned = in_members || owners.first().is_some_and(|o| *o != "self call");
        assert_eq!(
            crate::ext::slot_is_assigned(slot),
            table_owned,
            "slot {slot}: ownership"
        );
        if !table_owned {
            unowned += 1;
        }
    }
    assert_eq!((member, reserved, free, unowned), (8, 10, 238, 239));
    // `u8::MAX - 7` (the integer bit operation's former slot: the operation has its own simple-loop arm) is unowned,
    // and no other slot moved.
    assert!(!crate::ext::slot_is_assigned(u8::MAX - 7));
}

/// Each slot handler dispatches on its own slot only. For every slot and both labels (the collection family
/// and the self-call family), the map match's target query answers only for the map match slot, and the self-call
/// dispatch only for the self-call slot with the self-call label. (An entry of any unowned slot reaching the table is an
/// integrity fault: `v8_tests::an_entry_with_a_slot_no_operation_owns_is_an_integrity_error`, which includes the
/// self-call slot.)
#[test]
fn each_slot_handler_dispatches_only_on_its_own_slot() {
    use crate::compact::{CInstr, ExtLabel};
    let slot_of = |owner: &str| {
        crate::ext::RESERVED_SLOTS
            .iter()
            .find(|(_, o)| *o == owner)
            .expect("owner")
            .0
    };
    let (mm, sc) = (slot_of("MapMatch"), slot_of("self call"));
    assert_ne!(mm, sc);
    let mut hits = (0, 0);
    for fam in [crate::ext::FAM_COLL, crate::ext::FAM_SELF] {
        for op in 0..=u8::MAX {
            let e = CInstr::Ext {
                label: ExtLabel::new(fam).expect("label"),
                op,
                x: 0,
                a: Reg(1),
                b: Reg(2),
                c: Reg(7),
            };
            let target = crate::ext::map_match_target(&e);
            assert_eq!(
                target.is_some(),
                op == mm,
                "map match target: family {fam} slot {op}"
            );
            let self_call = crate::exec::is_self_call_entry_for_test(&e);
            assert_eq!(
                self_call,
                op == sc && fam == crate::ext::FAM_SELF,
                "self call: family {fam} slot {op}"
            );
            hits.0 += usize::from(target.is_some());
            hits.1 += usize::from(self_call);
        }
    }
    assert_eq!(hits, (2, 1));
}

/// A self-recursive function holding a compiled map match runs both new extension entries (the self call
/// switched into the switch window, the map match from the extension tier) with the output derived by hand
/// (`n` = 20..1, `m[n % 8]` present for 1..=4 with value 10 * key: 3 × (10 + 20 + 30 + 40) = 300), in plain and metered
/// runs, in the extension tier and in the general dispatch, and equal to the generic (fused) lowering. Counters: 20 map
/// matches per run; in the tier all 20 through the extension entry and at least one self-call entry; none fused.
#[test]
fn a_self_recursive_function_with_a_compiled_map_match_runs_both_entries() {
    struct G;
    impl Drop for G {
        fn drop(&mut self) {
            crate::ext::GENERAL_ONLY.with(|g| g.set(false));
        }
    }
    let _g = G;
    let src = "fn f(m: Map<Int, Int>, n: Int) -> Int {\n    if n == 0 {\n        return 0\n    }\n    let r = match m.get(n % 8) {\n        Some(v) => v\n        None => 0\n    }\n    return r + f(m, n - 1)\n}\n\nfn main() {\n    let m: Map<Int, Int> = [:]\n    var j = 1\n    while j < 5 {\n        m[j] = j * 10\n        j = j + 1\n    }\n    print(f(m, 20))\n}\n";
    let on = lower(src, true);
    let off = lower(src, false);
    assert_eq!(map_matches(&on), vec![(MapMatchOp::Get, true, PrimTy::Int)]);
    assert!(map_matches(&off).is_empty());
    let metered = Limits {
        steps: crate::StepPolicy::Finite(crate::StepBudget::new(1 << 30).expect("budget")),
        ..Limits::default()
    };
    for general in [false, true] {
        crate::ext::GENERAL_ONLY.with(|g| g.set(general));
        for lim in [Limits::default(), metered] {
            reset_counters();
            crate::exec::SELF_CALL_ENTRIES.with(|c| c.set(0));
            let r = run(&on, &lim);
            let (mmc, ext, opt) = counters();
            let selfc = crate::exec::SELF_CALL_ENTRIES.with(std::cell::Cell::get);
            assert_eq!(
                r,
                ("Ok(Unit)".to_string(), "300\n".to_string()),
                "general={general}"
            );
            assert_eq!((mmc, opt), (20, 0), "general={general}: map matches, fused");
            if general {
                assert_eq!(ext, 0, "general dispatch: no extension entry");
            } else {
                assert_eq!(ext, 20, "tier: every map match through the extension entry");
                assert!(selfc > 0, "tier: the self call is switched ({selfc})");
            }
            reset_counters();
            let r_off = run(&off, &lim);
            assert_eq!(r_off, r, "general={general}: the generic lowering");
            assert_eq!(counters().0, 0, "generic lowering: no compiled map match");
        }
    }
}
