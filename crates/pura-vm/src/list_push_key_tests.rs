//! `List.push` of an inline scalar element (`Int`, `Float`, `Bool`) with a call-free value on a closed
//! `List<T>` lowers to `CollKey` `ListPush`: the receiver is read from its register (a local in place, a temporary in
//! the window base) and the value is placed in the window's second register exactly as the generic form places it.
//!
//! Each program is lowered with `CollKey` enabled and disabled (generic `CallNativeT`) and run in the same binary.
//! Required: identical output and outcome class at every swept object and heap-byte limit; the exact step difference
//! equals the removed protocol work and nothing else (per converted push: the receiver window copy, the 2 argument
//! steps and the return-type resolution step of the generic call's open `Unit` result); the path is reached in both
//! tiers.

use pura_bytecode::{verify, BytecodeModule, FuncIdx, Instr, KeyOp};
use pura_compile::{evaluate_consts, lower_module, set_coll_key_for_tests, LowerResult};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::{Limits, NativeHost, StepBudget, StepPolicy};

/// Restores the switch when dropped.
struct Ck;
impl Drop for Ck {
    fn drop(&mut self) {
        set_coll_key_for_tests(true);
    }
}

fn lower(src: &str, ck: bool) -> LowerResult {
    let _g = Ck;
    set_coll_key_for_tests(ck);
    let (_, parsed) = parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
    let a = analyze(&parsed.program);
    assert!(!a.diagnostics.has_errors(), "analysis: {src}");
    let model = a.model.expect("valid model");
    let consts = evaluate_consts(&parsed.program, &model);
    assert!(!consts.diagnostics.has_errors(), "const-eval: {src}");
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    assert!(!r.diagnostics.has_errors(), "lower: {src}");
    r
}

fn run(m: &BytecodeModule, limits: &Limits) -> (String, String) {
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(m, &reg).unwrap_or_else(|e| panic!("verifies: {e:?}"));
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

fn finite(n: u64) -> Limits {
    Limits {
        steps: StepPolicy::Finite(StepBudget::new(n).expect("budget")),
        ..Limits::default()
    }
}

/// The exact step total of a completing program: the least budget that completes with `reference`; one less fails.
fn steps(m: &BytecodeModule, reference: &(String, String)) -> u64 {
    let ok = |n: u64| &run(m, &finite(n)) == reference;
    let mut hi = 1u64 << 16;
    while !ok(hi) {
        assert!(hi < 1 << 32, "completes within 2^32 steps");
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
    assert!(!ok(lo - 1), "one step less fails");
    lo
}

fn list_pushes(m: &BytecodeModule) -> usize {
    m.functions
        .iter()
        .flat_map(|f| f.code.iter())
        .filter(|i| {
            matches!(
                i,
                Instr::CollKey {
                    op: KeyOp::ListPush,
                    ..
                }
            )
        })
        .count()
}

fn code_len(m: &BytecodeModule) -> usize {
    m.functions.iter().map(|f| f.code.len()).sum()
}

fn open_result_calls(m: &BytecodeModule) -> usize {
    m.functions
        .iter()
        .flat_map(|f| f.code.iter())
        .filter(|i| {
            matches!(
                i,
                Instr::CallNativeT {
                    ret: pura_bytecode::TypeRef::Open(_),
                    ..
                }
            )
        })
        .count()
}

/// Selection is by static shape only: an inline scalar element type, a closed list type, a call-free value. Every
/// other push keeps the generic `CallNativeT`; both forms give the same result.
#[test]
fn list_push_selection_is_by_static_shape_only() {
    let selected = [
        (
            "fn main() {\n    let xs: List<Int> = []\n    var i = 2\n    xs.push(i)\n    xs.push(i * 5 - 1)\n    print(xs.len(), xs[1])\n}\n",
            2,
        ),
        (
            "fn main() {\n    let bs: List<Bool> = []\n    bs.push(true)\n    bs.push(1 < 2)\n    print(bs.len(), bs[1])\n}\n",
            2,
        ),
        (
            "fn main() {\n    let fs: List<Float> = []\n    let h = 1.5\n    fs.push(h)\n    print(fs.len(), fs[0])\n}\n",
            1,
        ),
        (
            "fn main() {\n    let m: Map<Int, List<Int>> = [:]\n    m[1] = [7]\n    m[1].push(8)\n    print(m[1].len(), m[1][1])\n}\n",
            1,
        ),
    ];
    for (src, n) in selected {
        let on = lower(src, true);
        assert_eq!(list_pushes(&on.module), n, "selected:\n{src}");
        let off = lower(src, false);
        assert_eq!(list_pushes(&off.module), 0);
        let (a, b) = (
            run(&on.module, &Limits::default()),
            run(&off.module, &Limits::default()),
        );
        assert!(a.0.starts_with("Ok"), "{a:?}");
        assert_eq!(a, b, "{src}");
    }
    let generic = [
        "fn main() {\n    let xs: List<String> = []\n    xs.push(\"a\")\n    print(xs.len())\n}\n",
        "fn main() {\n    let ys: List<Int> = [1]\n    let xs: List<List<Int>> = []\n    xs.push(ys)\n    print(xs.len())\n}\n",
        "fn k(x: Int) -> Int {\n    return x + 1\n}\nfn main() {\n    let xs: List<Int> = []\n    xs.push(k(1))\n    print(xs.len())\n}\n",
        "fn main() {\n    let fs: List<Float> = []\n    fs.push(0.5)\n    print(fs.len())\n}\n",
    ];
    for src in generic {
        let on = lower(src, true);
        assert_eq!(list_pushes(&on.module), 0, "not selected:\n{src}");
        assert_eq!(
            run(&on.module, &Limits::default()),
            run(&lower(src, false).module, &Limits::default()),
            "{src}"
        );
    }
}

const PROGRAM: &str = "fn main() {\n    let xs: List<Int> = []\n    let fs: List<Float> = []\n    let h = 0.5\n    var i = 0\n    var s = 0\n    while i < 40 {\n        xs.push(i * 3 % 7)\n        fs.push(h)\n        if i % 8 == 0 { print(xs.len()) }\n        i = i + 1\n    }\n    i = 0\n    while i < 40 {\n        s = s + xs[i]\n        i = i + 1\n    }\n    print(s, xs.len(), fs.len())\n}\n";

/// The path is reached (80 `ListPush` operations in each tier), the result equals the generic form's, the step total
/// is the generic total minus exactly 4 per push, and every swept object and heap-byte limit gives the same outcome
/// class and output in both forms (admission unchanged).
#[test]
fn list_push_key_path_is_reached_and_matches_the_generic_form_at_every_limit() {
    let on = lower(PROGRAM, true).module;
    let off = lower(PROGRAM, false).module;
    assert_eq!(list_pushes(&on), 2);
    // Per site: the receiver copy is gone (code size), and one open-result generic call is gone.
    assert_eq!(
        code_len(&off) - code_len(&on),
        2,
        "one receiver copy per site"
    );
    assert_eq!(open_result_calls(&off) - open_result_calls(&on), 2);

    let expect = "1\n9\n17\n25\n33\n121 40 40\n";
    crate::exec::LIST_PUSH_KEYS.with(|c| c.set(0));
    crate::ext::EXECUTED.with(|c| c.set([0; crate::ext::FAMILIES]));
    let r_on = run(&on, &Limits::default());
    assert_eq!(r_on.1, expect);
    assert!(r_on.0.starts_with("Ok"), "{r_on:?}");
    assert_eq!(crate::exec::LIST_PUSH_KEYS.with(std::cell::Cell::get), 80);
    let ran = crate::ext::EXECUTED.with(std::cell::Cell::get);
    assert!(
        ran[usize::from(crate::ext::FAM_COLL)] >= 80,
        "extension path: {ran:?}"
    );
    crate::exec::LIST_PUSH_KEYS.with(|c| c.set(0));
    let r_off = run(&off, &Limits::default());
    assert_eq!(r_off, r_on);
    assert_eq!(crate::exec::LIST_PUSH_KEYS.with(std::cell::Cell::get), 0);

    // General dispatch: the same operation through `coll_ops`.
    crate::ext::GENERAL_ONLY.with(|g| g.set(true));
    crate::exec::LIST_PUSH_KEYS.with(|c| c.set(0));
    let r_gen = run(&on, &Limits::default());
    let reached = crate::exec::LIST_PUSH_KEYS.with(std::cell::Cell::get);
    crate::ext::GENERAL_ONLY.with(|g| g.set(false));
    assert_eq!(r_gen, r_on);
    assert_eq!(reached, 80, "general-dispatch path");

    // Steps: 4 per push (receiver copy 1, argument steps 2, return-type resolution 1).
    let (s_on, s_off) = (steps(&on, &r_on), steps(&off, &r_off));
    assert_eq!(s_off - s_on, 80 * 4, "steps {s_off} -> {s_on}");

    // Admission: every object and heap-byte limit, same outcome class and output.
    let mut refused = 0;
    for n in 0..=12u32 {
        let l = Limits {
            max_objects: n,
            ..Limits::default()
        };
        let (a, b) = (run(&on, &l), run(&off, &l));
        assert_eq!((class(&a), &a.1), (class(&b), &b.1), "objects {n}");
        refused += usize::from(a.0.starts_with("Err"));
    }
    for bytes in (0..=4096u64).step_by(16) {
        let l = Limits {
            max_heap_bytes: bytes,
            ..Limits::default()
        };
        let (a, b) = (run(&on, &l), run(&off, &l));
        assert_eq!((class(&a), &a.1), (class(&b), &b.1), "bytes {bytes}");
        refused += usize::from(a.0.starts_with("Err"));
    }
    assert!(refused > 0, "the sweep reaches refusals");
}

/// The flattened `Int`-key set insertion (`table::set_insert_int`) and the in-place commit of a new key
/// that needs no maintenance and no new hash index are reached, and every combination of the two (on/off through test
/// seams) gives the generic insertion through `Heap::install`'s result: the same output, the same exact step total
/// (neither changes a charge), and the same outcome class and output at every swept object and heap-byte limit. The
/// install path is still reached (growth, compaction, index installation).
#[test]
fn set_insert_flat_and_in_place_commit_match_the_install_path_at_every_limit() {
    use crate::collections::table::{
        INSTALL_COMMITS, IN_PLACE_COMMITS, IN_PLACE_COMMIT_OFF, SET_INSERT_FLAT,
        SET_INSERT_FLAT_OFF,
    };
    let programs = [
        // A sliding window (insert `i`, remove `i - 24`): the table fills with holes, so insertions alternate between
        // in-place commits, compactions and growth.
        "fn main() {\n    let st: Set<Int> = Set::of()\n    var i = 0\n    var c = 0\n    while i < 400 {\n        if st.insert(i) { c = c + 1 }\n        if i >= 24 { if st.remove(i - 24) { c = c + 2 } }\n        if i % 50 == 0 { print(c, st.len()) }\n        i = i + 1\n    }\n    print(c, st.len())\n}\n",
        "fn main() {\n    let st: Set<Int> = Set::of()\n    var i = 0\n    var c = 0\n    while i < 200 {\n        if st.insert(i * 7 % 150) { c = c + 1 }\n        if i % 3 == 0 { if st.remove(i % 50) { c = c + 2 } }\n        if i % 25 == 0 { print(c, st.len()) }\n        i = i + 1\n    }\n    print(c, st.len())\n}\n",
        "fn main() {\n    let m: Map<Int, Int> = [:]\n    let names: Set<String> = Set::of()\n    let w: List<String> = [\"a\", \"bb\", \"ccc\", \"dddd\", \"e\"]\n    var i = 0\n    var s = 0\n    while i < 120 {\n        m[i % 70] = i\n        if names.insert(w[i % 5]) { s = s + 1 }\n        if i % 4 == 0 {\n            match m.remove(i % 33) {\n                Some(v) => { s = s + v }\n                None => { }\n            }\n        }\n        if i % 20 == 0 { print(s, m.len()) }\n        i = i + 1\n    }\n    print(s, m.len(), names.len())\n}\n",
    ];
    let set_seams = |flat_off: bool, in_place_off: bool| {
        SET_INSERT_FLAT_OFF.with(|c| c.set(flat_off));
        IN_PLACE_COMMIT_OFF.with(|c| c.set(in_place_off));
    };
    for (pi, src) in programs.iter().enumerate() {
        let m = lower(src, true).module;
        set_seams(true, true);
        let reference = run(&m, &Limits::default());
        assert!(reference.0.starts_with("Ok"), "{reference:?}");
        let ref_steps = steps(&m, &reference);
        let mut ref_objects = Vec::new();
        for n in 0..=16u32 {
            ref_objects.push(run(
                &m,
                &Limits {
                    max_objects: n,
                    ..Limits::default()
                },
            ));
        }
        let mut ref_bytes = Vec::new();
        for b in (0..=131_072u64).step_by(64) {
            ref_bytes.push(run(
                &m,
                &Limits {
                    max_heap_bytes: b,
                    ..Limits::default()
                },
            ));
        }
        for (flat_off, in_place_off) in [(false, false), (true, false), (false, true)] {
            set_seams(flat_off, in_place_off);
            for c in [&SET_INSERT_FLAT, &IN_PLACE_COMMITS, &INSTALL_COMMITS] {
                c.with(|x| x.set(0));
            }
            let r = run(&m, &Limits::default());
            let (flat, in_place, install) = (
                SET_INSERT_FLAT.with(std::cell::Cell::get),
                IN_PLACE_COMMITS.with(std::cell::Cell::get),
                INSTALL_COMMITS.with(std::cell::Cell::get),
            );
            let tag = format!("program {pi} flat_off {flat_off} in_place_off {in_place_off}");
            assert_eq!(r, reference, "{tag}");
            assert!(install > 0, "install path reached: {tag}");
            assert_eq!(
                in_place > 0,
                !in_place_off,
                "in-place commits {in_place}: {tag}"
            );
            if pi < 2 {
                assert_eq!(
                    flat > 0,
                    !flat_off,
                    "flattened set insertions {flat}: {tag}"
                );
            }
            assert_eq!(steps(&m, &r), ref_steps, "exact steps: {tag}");
            for (n, want) in ref_objects.iter().enumerate() {
                let got = run(
                    &m,
                    &Limits {
                        max_objects: n as u32,
                        ..Limits::default()
                    },
                );
                assert_eq!(
                    (class(&got), &got.1),
                    (class(want), &want.1),
                    "objects {n}: {tag}"
                );
            }
            for (i, want) in ref_bytes.iter().enumerate() {
                let b = 64 * i as u64;
                let got = run(
                    &m,
                    &Limits {
                        max_heap_bytes: b,
                        ..Limits::default()
                    },
                );
                assert_eq!(
                    (class(&got), &got.1),
                    (class(want), &want.1),
                    "bytes {b}: {tag}"
                );
            }
            assert!(
                ref_bytes.iter().any(|x| x.0.starts_with("Err"))
                    && ref_bytes.iter().any(|x| x.0.starts_with("Ok")),
                "the byte sweep spans refusals and completions"
            );
        }
        set_seams(false, false);
    }
}
