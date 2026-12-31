//! Register-operand collection key operations (`CollKey`, format 10, opcode 52): `contains_key`
//! on a closed `Map<Int, _>` and `contains`/`insert`/`remove` on a closed `Set<Int>` with a call-free `Int` key read
//! their operands from registers instead of a native call window.
//!
//! Each program is lowered with `CollKey` enabled and disabled (generic `CallNativeT`) and run in the same binary.
//! Required: identical output and outcome class; the exact step difference equals the removed work and nothing else
//! (per converted operation: the window copies the generic form emitted, plus its per-argument steps (2), plus its
//! return-type resolution step (0 for a closed `Bool` result)); every member step and every key-work and table-work
//! charge is kept, so a limit fails identically in both forms.

use pura_bytecode::{verify, BytecodeModule, FuncIdx, Instr, KeyOp};
use pura_compile::{evaluate_consts, lower_module, set_coll_key_for_tests, LowerResult};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::{Limits, NativeHost, StepBudget, StepPolicy};

/// Scoped generic lowering for tests whose subject is the generic collection member path (the native call window and
/// the member family): while it lives, the proven key operations keep their generic `CallNativeT` (the lowering of the
/// tree before `CollKey`), so those tests keep exercising the path every unproven case still uses. Restores on drop.
pub(crate) struct GenericLowering;
impl GenericLowering {
    pub(crate) fn on() -> GenericLowering {
        set_coll_key_for_tests(false);
        GenericLowering
    }
}
impl Drop for GenericLowering {
    fn drop(&mut self) {
        set_coll_key_for_tests(true);
    }
}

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
    r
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

/// The outcome class: `Ok` or the error variant's name (its pc and function differ between the two forms).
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
    let mut hi = 1u64 << 20;
    while !ok(hi) {
        assert!(hi < 1 << 40, "completes within 2^40 steps");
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

fn key_ops(m: &BytecodeModule) -> Vec<KeyOp> {
    m.functions
        .iter()
        .flat_map(|f| f.code.iter())
        .filter_map(|i| match i {
            Instr::CollKey { op, .. } => Some(*op),
            _ => None,
        })
        .collect()
}

fn native_calls(m: &BytecodeModule) -> usize {
    m.functions
        .iter()
        .flat_map(|f| f.code.iter())
        .filter(|i| matches!(i, Instr::CallNativeT { .. }))
        .count()
}

/// The generic calls' return-type resolution steps per execution of all of them: one per `CallNativeT` whose result
/// type is an open (per-activation resolved) reference.
fn open_results(m: &BytecodeModule) -> u64 {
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
        .count() as u64
}

fn total_code(m: &BytecodeModule) -> usize {
    m.functions.iter().map(|f| f.code.len()).sum()
}

/// One operation of each kind in a loop of `n` trips: lowered to `CollKey` exactly at the four sites; same output;
/// the step difference is exactly `trips × Σ(removed per site)`, where the removed instructions per site are the
/// window copies the generic form emitted (measured from the two modules' code sizes: each site's `CallNativeT`
/// becomes one `CollKey`, so the size difference is the copies) and the 2 per-argument steps of the generic call.
#[test]
fn every_kind_lowers_and_the_step_difference_is_exactly_the_removed_work() {
    let src = "fn main() {\n    let m: Map<Int, Int> = [1: 10, 2: 20]\n    let st: Set<Int> = Set::of(3)\n    var i = 0\n    var c = 0\n    while i < 40 {\n        if m.contains_key(i % 4) { c = c + 1 }\n        if st.insert(i % 7) { c = c + 10 }\n        if st.contains(i + 1) { c = c + 100 }\n        if st.remove(i % 5) { c = c + 1000 }\n        i = i + 1\n    }\n    print(c, st.len())\n}\n";
    let on = lower(src, true);
    let off = lower(src, false);
    let mut ops = key_ops(&on.module);
    ops.sort_by_key(|o| o.to_byte());
    assert_eq!(
        ops,
        vec![
            KeyOp::MapContainsKey,
            KeyOp::SetContains,
            KeyOp::SetInsert,
            KeyOp::SetRemove
        ]
    );
    assert!(key_ops(&off.module).is_empty());
    assert_eq!(native_calls(&off.module) - native_calls(&on.module), 4);
    let ron = run(&on.module, &Limits::default());
    let roff = run(&off.module, &Limits::default());
    assert_eq!(ron, roff, "same result and output");
    assert!(ron.0.starts_with("Ok"), "{ron:?}");
    // Receiver-copy elision: the receiver copy is removed at the four sites (local receivers); every key is placed as the
    // generic form places it.
    let copies = (total_code(&off.module) - total_code(&on.module)) as u64;
    assert_eq!(copies, 4, "the receiver copy of each site");
    let (son, soff) = (steps(&on.module, &ron), steps(&off.module, &roff));
    let resolve = open_results(&off.module);
    assert_eq!(
        soff - son,
        40 * (copies + 4 * 2 + resolve),
        "per trip: the window copies, 4 × 2 argument steps and the generic calls' return-type resolution steps"
    );
    println!("every_kind: copies {copies} resolve {resolve} steps {soff} -> {son}");
}

/// The generic path stays for every unproven case: a `String` key, a key that calls a function (it could reassign
/// the receiver through an upvalue), a receiver of an open generic type, a push of a heap element (only inline
/// scalar elements are proven), and members outside the five.
#[test]
fn unproven_cases_keep_the_generic_call() {
    let cases = [
        "fn main() {\n    let st: Set<Bool> = Set::of(true)\n    print(st.contains(false), st.insert(false))\n}\n",
        "fn k(x: Int) -> Int {\n    return x + 1\n}\nfn main() {\n    let st: Set<Int> = Set::of(2)\n    print(st.contains(k(1)))\n}\n",
        "fn has<T: Hashable>(st: Set<T>, x: T) -> Bool {\n    return st.contains(x)\n}\nfn main() {\n    let st: Set<Int> = Set::of(2)\n    print(has::<Int>(st, 2))\n}\n",
        "fn main() {\n    let xs: List<String> = []\n    xs.push(\"a\")\n    print(xs.is_empty())\n}\n",
        "fn k(x: Int) -> Int {\n    return x + 1\n}\nfn main() {\n    let xs: List<Int> = []\n    xs.push(k(1))\n    print(xs.len())\n}\n",
    ];
    for src in cases {
        let on = lower(src, true);
        assert!(key_ops(&on.module).is_empty(), "no CollKey:\n{src}");
        let off = lower(src, false);
        assert_eq!(
            run(&on.module, &Limits::default()),
            run(&off.module, &Limits::default())
        );
    }
}

/// A key that reassigns the receiver while it is evaluated is excluded (only call-free keys qualify); with the
/// generic form the operation sees the receiver as it was before the key ran. Both forms agree on this program.
#[test]
fn a_key_that_reassigns_the_receiver_keeps_the_window_semantics() {
    let src = "fn main() {\n    var st: Set<Int> = Set::of(1)\n    let g = fn() -> Int {\n        st = Set::of(5)\n        return 5\n    }\n    print(st.contains(g()), st.contains(5))\n}\n";
    let on = lower(src, true);
    let off = lower(src, false);
    let ron = run(&on.module, &Limits::default());
    assert_eq!(ron, run(&off.module, &Limits::default()));
    assert_eq!(ron.1, "false true\n", "{ron:?}");
}

/// Accounting is kept: under every step budget both forms fail or complete identically up to the removed work, and the
/// key-work and object/byte limits fail with the same error class.
#[test]
fn limits_fail_identically_in_both_forms() {
    let src = "fn main() {\n    let st: Set<Int> = Set::of()\n    var i = 0\n    while i < 3000 {\n        st.insert(i * 7919 % 10007)\n        if st.contains(i) { st.remove(i) }\n        i = i + 1\n    }\n    print(st.len())\n}\n";
    let on = lower(src, true);
    let off = lower(src, false);
    assert!(!key_ops(&on.module).is_empty());
    let base = run(&on.module, &Limits::default());
    assert_eq!(base, run(&off.module, &Limits::default()));
    for lim in [
        Limits {
            max_key_work: 0,
            ..Limits::default()
        },
        Limits {
            max_objects: 3,
            ..Limits::default()
        },
        Limits {
            max_heap_bytes: 4096,
            ..Limits::default()
        },
    ] {
        let (a, b) = (run(&on.module, &lim), run(&off.module, &lim));
        assert_eq!(class(&a), class(&b), "{a:?} vs {b:?}");
        assert_eq!(a.1, b.1, "same output before the failure");
        if lim.max_objects == u32::MAX {
            assert!(a.0.starts_with("Err"), "the limit is reached: {a:?}");
        }
    }
}

/// Destruction and weak references: the register form takes no reference to the collection, the window form's copy is
/// released by the result write; in both, the set dies at its reassignment.
#[test]
fn the_collection_dies_at_its_reassignment_in_both_forms() {
    let src = "fn alive(w: Weak<Set<Int>>) -> Bool {\n    return match w.upgrade() {\n        Some(s) => true\n        None => false\n    }\n}\nfn main() {\n    var st: Set<Int> = Set::of(1, 2)\n    let w = weak(st)\n    let a = st.contains(2)\n    let b = st.insert(3)\n    st = Set::of()\n    print(a, b, alive(w), st.len())\n}\n";
    let on = lower(src, true);
    let off = lower(src, false);
    assert_eq!(key_ops(&on.module).len(), 2);
    let ron = run(&on.module, &Limits::default());
    assert_eq!(ron, run(&off.module, &Limits::default()));
    assert_eq!(ron.1, "true true false 0\n", "{ron:?}");
}

/// Release point of a temporary receiver (a field read duplicates the reference into a temporary): the generic form
/// releases its window copy at the result write; the register form writes its result over the temporary receiver, so
/// the record's set dies at the field's reassignment in both forms, observed through a weak reference.
#[test]
fn a_temporary_receiver_is_released_at_the_result_write() {
    let src = "record Box {\n    s: Set<Int>\n}\nfn alive(w: Weak<Set<Int>>) -> Bool {\n    return match w.upgrade() {\n        Some(s) => true\n        None => false\n    }\n}\nfn main() {\n    var b = Box { s: Set::of(1, 2) }\n    let w = weak(b.s)\n    let a = b.s.contains(2)\n    b = Box { s: Set::of() }\n    print(a, alive(w))\n}\n";
    let on = lower(src, true);
    let off = lower(src, false);
    assert_eq!(
        key_ops(&on.module).len(),
        1,
        "the field receiver is lowered to CollKey"
    );
    let ron = run(&on.module, &Limits::default());
    assert_eq!(ron, run(&off.module, &Limits::default()));
    assert_eq!(ron.1, "true false\n", "{ron:?}");
}

/// Discriminating version of the release-point check: the receiver is a field of a captured `var` (a temporary
/// copy), and the reassignment happens inside the same statement, in a closure called after the key operation. The
/// generic form releases its window copy at the result write, so the closure's reassignment frees the set (the weak
/// reference no longer upgrades); a lowering that left the copy in a live temporary would keep it alive across the
/// call (`true`).
#[test]
fn a_temporary_receiver_dies_before_a_later_call_in_the_same_statement() {
    let src = "record Box {\n    s: Set<Int>\n}\nfn alive(w: Weak<Set<Int>>) -> Bool {\n    return match w.upgrade() {\n        Some(s) => true\n        None => false\n    }\n}\nfn main() {\n    var b = Box { s: Set::of(1, 2) }\n    let w = weak(b.s)\n    let g = fn() -> Bool {\n        b = Box { s: Set::of() }\n        return alive(w)\n    }\n    print(b.s.contains(2), g())\n}\n";
    let on = lower(src, true);
    let off = lower(src, false);
    assert_eq!(
        key_ops(&on.module).len(),
        1,
        "the field receiver is lowered to CollKey"
    );
    let roff = run(&off.module, &Limits::default());
    assert_eq!(roff.1, "true false\n", "generic form: {roff:?}");
    assert_eq!(run(&on.module, &Limits::default()), roff);
}

/// Discriminating release-point check by the live-object limit: the receiver is a fresh set whose only reference is
/// a temporary (`Set::of(1, 2).contains(2)`), followed in the same expression by an allocation. The generic form
/// releases the window copy at the result write, so the set is gone before `[7]` is allocated; the program completes
/// at an exact live-object limit `k` (one less fails). `CollKey` must complete at the same `k` (its result overwrites
/// the temporary receiver); a lowering that kept the receiver in a live temporary would hold one more object at the
/// allocation and fail with `ObjectLimitExceeded` at `k`.
#[test]
fn a_temporary_receiver_is_released_before_the_next_allocation() {
    let src = "fn main() {\n    print(Set::of(1, 2).contains(2), [7].len())\n}\n";
    let on = lower(src, true);
    let off = lower(src, false);
    assert_eq!(
        key_ops(&on.module).len(),
        1,
        "the temporary receiver is lowered to CollKey"
    );
    let with = |n: u32| Limits {
        max_objects: n,
        ..Limits::default()
    };
    let k = (1..64u32)
        .find(|&n| run(&off.module, &with(n)).0.starts_with("Ok"))
        .expect("completes within 64 live objects");
    let roff = run(&off.module, &with(k));
    assert_eq!(roff.1, "true 1\n", "{roff:?}");
    assert!(
        run(&off.module, &with(k - 1)).0.contains("ObjectLimit"),
        "the limit is exact"
    );
    let ron = run(&on.module, &with(k));
    assert_eq!(
        ron, roff,
        "CollKey completes at the generic form's exact live-object limit"
    );
}

/// Release point, condition context: the key operation's result is consumed directly by the branch (no `Move` into a
/// destination slot that would overwrite the receiver's temporary), and the block allocates while that temporary
/// register is still unwritten. Generic form and `CollKey` both release the fresh set at the result write, so both
/// complete at the same exact live-object limit; a lowering that kept the receiver alive in its temporary holds one
/// more object when `[7]` is allocated.
#[test]
fn a_temporary_receiver_is_released_before_a_branch_body_allocates() {
    let src = "fn main() {\n    if Set::of(1, 2).contains(2) {\n        let xs: List<Int> = [7]\n        print(xs.len())\n    }\n}\n";
    let on = lower(src, true);
    let off = lower(src, false);
    assert_eq!(
        key_ops(&on.module).len(),
        1,
        "the temporary receiver is lowered to CollKey"
    );
    let with = |n: u32| Limits {
        max_objects: n,
        ..Limits::default()
    };
    let k = (1..64u32)
        .find(|&n| run(&off.module, &with(n)).0.starts_with("Ok"))
        .expect("completes within 64 live objects");
    let roff = run(&off.module, &with(k));
    assert_eq!(roff.1, "1\n", "{roff:?}");
    assert!(
        run(&off.module, &with(k - 1)).0.contains("ObjectLimit"),
        "the limit is exact"
    );
    assert_eq!(
        run(&on.module, &with(k)),
        roff,
        "CollKey completes at the generic form's exact limit"
    );
}

/// Verifier: a `CollKey` whose key type differs from the collection's, or whose operation does not match the
/// collection kind, is rejected; the well-typed module verifies. Encoding round-trips; an unknown operation byte is
/// rejected at decode.
#[test]
fn the_verifier_and_the_codec_check_coll_key() {
    let src = "fn main() {\n    let m: Map<Int, Int> = [1: 10]\n    let st: Set<Int> = Set::of(3)\n    let k = 1\n    print(m.contains_key(k), st.contains(k))\n}\n";
    let on = lower(src, true);
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    assert!(verify(&crate::test_imported(&on.module, &reg), &reg).is_ok());
    let bytes = pura_bytecode::encode(&on.module).expect("encode");
    let back = pura_bytecode::decode(&bytes).expect("decode");
    assert_eq!(key_ops(&back), key_ops(&on.module), "round trip");
    // Swap the two operations' kinds: a map operation on the set and a set operation on the map.
    let mut bad = on.module.clone();
    for f in &mut bad.functions {
        for i in &mut f.code {
            if let Instr::CollKey { op, .. } = i {
                *op = if op.on_map() {
                    KeyOp::SetContains
                } else {
                    KeyOp::MapContainsKey
                };
            }
        }
    }
    assert!(
        verify(&crate::test_imported(&bad, &reg), &reg).is_err(),
        "wrong collection kind"
    );
    // A key register of the wrong type: the map itself as the key.
    let mut bad = on.module.clone();
    for f in &mut bad.functions {
        for i in &mut f.code {
            if let Instr::CollKey { coll, key, .. } = i {
                *key = *coll;
            }
        }
    }
    assert!(
        verify(&crate::test_imported(&bad, &reg), &reg).is_err(),
        "key type differs"
    );
    // Wire values: 0..=3 round-trip, anything else has no operation (the decoder's `BadTag`).
    for b in 0..=u8::MAX {
        match KeyOp::from_byte(b) {
            Some(op) => assert_eq!(op.to_byte(), b),
            None => assert!(b > 3),
        }
    }
}

/// Probe (release timing of a stale window temporary, not of the receiver): `weak(Set::of(7, 8))` leaves the
/// fresh set's original temporary one register above the call window, which is also the second register of the next
/// statement's generic call window. The generic `st.contains(k)` overwrites that register with its key copy and so
/// releases the fresh set before `alive(w)`; a register-operand form that does not write it keeps the set alive.
/// Records both outcomes and the bytecode of both forms (`CKDUMP` lines with `--nocapture`).
#[test]
fn probe_stale_window_temporary() {
    let src = "fn alive(w: Weak<Set<Int>>) -> Bool {\n    return match w.upgrade() {\n        Some(s) => true\n        None => false\n    }\n}\nfn main() {\n    let st: Set<Int> = Set::of(1)\n    let k = 1\n    let w = weak(Set::of(7, 8))\n    let a = st.contains(k)\n    print(a, alive(w))\n}\n";
    let on = lower(src, true);
    let off = lower(src, false);
    for (name, m) in [("rule", &on.module), ("generic", &off.module)] {
        for f in &m.functions {
            println!("CKDUMP {name} == {} regs={:?}", f.name, f.num_registers);
            for (i, ins) in f.code.iter().enumerate() {
                println!("CKDUMP {name} {i:4} {ins:?}");
            }
        }
    }
    let ron = run(&on.module, &Limits::default());
    let roff = run(&off.module, &Limits::default());
    println!("CKPROBE rule={ron:?} generic={roff:?}");
    assert_eq!(
        key_ops(&on.module).len(),
        1,
        "the call is lowered to CollKey"
    );
}

const ALIVE_PROG: &str = "fn alive(w: Weak<Set<Int>>) -> Bool {\n    return match w.upgrade() {\n        Some(s) => true\n        None => false\n    }\n}\nfn first3(a: Int, b: Int, s: Set<Int>) -> Set<Int> {\n    return s\n}\nfn mk() -> Set<Int> {\n    return Set::of(7, 8, 9, 10, 11, 12)\n}\n";

/// Release-point programs: (name, main body). Each is run in the `CollKey` and generic forms, unlimited and
/// under every `max_objects` in 1..=48 and a sweep of `max_heap_bytes`; every divergence is printed (`CKDIV`).
fn release_programs() -> Vec<(&'static str, String)> {
    let p = |body: &str| format!("{ALIVE_PROG}fn main() {{\n{body}}}\n");
    vec![
        // P1: a stale reference in the second window register (generic: key copy overwrites it before the call).
        ("p1_stale_window_second", p("    let st: Set<Int> = Set::of(1)\n    let k = 1\n    let w = weak(first3(0, 0, Set::of(7, 8)))\n    let a = st.contains(k)\n    print(a, alive(w))\n")),
        // P2: an insertion that grows the receiver while a stale reference sits in the first window register.
        ("p2_insert_growth_stale_first", p("    let st: Set<Int> = Set::of(1, 2, 3, 4, 5, 6, 7)\n    let k = 9\n    let w = weak(first3(0, Set::of(7, 8, 9).len(), Set::of(7, 8)))\n    let a = st.insert(k)\n    print(a, alive(w), st.len())\n")),
        // P3: a temporary receiver (an expression result) of a membership test.
        ("p3_temp_receiver", p("    let k = 2\n    let a = first3(0, 0, Set::of(1, 2)).contains(k)\n    let b = first3(0, 0, Set::of(1, 2)).insert(k)\n    print(a, b)\n")),
        // P4: map membership with a local receiver inside a loop (steady state).
        ("p4_map_loop", p("    let m: Map<Int, Int> = [1: 10, 2: 20]\n    var i = 0\n    var n = 0\n    while i < 20 {\n        if m.contains_key(i % 4) {\n            n = n + 1\n        }\n        i = i + 1\n    }\n    print(n)\n")),
        // P5: a single stale strong reference exactly in the register that is the statement's first temporary, then a
        // growing insertion with a local receiver as an expression statement (generic: the window Move releases it
        // before the insertion; CollKey: the release of its destination's previous content, before the insertion).
        ("p5_stale_at_dst_growth", p("    let st: Set<Int> = Set::of(1, 2, 3, 4, 5, 6, 7)\n    let k = 9\n    let w = weak(mk())\n    st.insert(k)\n    print(alive(w), st.len())\n")),
        // P6: a temporary receiver that is the only strong owner of a set observed through a weak reference.
        // P7: a temporary receiver produced by a call, then an allocation in the next statement (generic: the call
        // result's temporary may keep the receiver alive; CollKey consumes its temporary at the result write).
        ("p7_temp_receiver_then_alloc", p("    let k = 8\n    let w = weak(mk())\n    let a = mk().contains(k)\n    let b: Set<Int> = Set::of(1, 2, 3, 4, 5, 6, 7, 8, 9)\n    print(a, b.len(), alive(w))\n")),
        // P8: a stale reference left one register above the statement's first temporary, then a growing insertion.
        ("p8a_stale_second_growth_stmt", p("    let st: Set<Int> = Set::of(1, 2, 3, 4, 5, 6, 7)\n    let k = 9\n    let w = weak(first3(0, 0, mk()))\n    st.insert(k)\n    print(alive(w), st.len())\n")),
        ("p8b_stale_second_growth_let", p("    let st: Set<Int> = Set::of(1, 2, 3, 4, 5, 6, 7)\n    let k = 9\n    let w = weak(first3(0, 0, mk()))\n    let a = st.insert(k)\n    print(a, alive(w), st.len())\n")),
        ("p8c_stale_second_growth_lit", p("    let st: Set<Int> = Set::of(1, 2, 3, 4, 5, 6, 7)\n    let w = weak(first3(0, 0, mk()))\n    st.insert(9)\n    print(alive(w), st.len())\n")),
        // P9: a stale strong reference in the register one above the statement's first temporary: the generic
        // `ys.push(s1)` puts its lent window back, so its argument register keeps a copy of `s1`'s set; after the
        // reassignment and `ys.clear()` that copy is the set's only owner. The generic `st.insert(k)` overwrites that
        // register with its key copy before the growth; a form that does not write it keeps the set alive.
        ("p9_stale_dst_plus_one_growth", p("    let st: Set<Int> = Set::of(1, 2, 3, 4, 5, 6, 7)\n    let k = 9\n    let ys: List<Set<Int>> = []\n    var s1 = mk()\n    let w = weak(s1)\n    ys.push(s1)\n    s1 = Set::of()\n    ys.clear()\n    st.insert(k)\n    print(alive(w), st.len())\n")),
        // P10: the set's only owner is a stale copy in the statement's first temporary (the lent window of `ys.push(s1)`
        // put the argument back one register above that statement's base; `let big` then moves the next statement's
        // base onto it), a cleanup observes it through `w`, and the key's evaluation panics (`big + big` overflows; no
        // literal operand, whose load would overwrite that register first): the generic
        // receiver copy released the set before the panic; a form that releases it only at the operation lets the
        // cleanup see it alive.
        ("p10_panicking_key_cleanup", p("    let st: Set<Int> = Set::of(1, 2, 3, 4, 5, 6, 7)\n    let ys: List<Set<Int>> = []\n    var s1 = mk()\n    let w = weak(s1)\n    defer { print(alive(w)) }\n    ys.push(s1)\n    s1 = Set::of()\n    ys.clear()\n    let big = 9223372036854775807\n    st.insert(big + big)\n    print(st.len())\n")),
        // P11: as P10 with a key that cannot panic (`k % 30`).
        ("p11_safe_key_growth_cleanup", p("    let st: Set<Int> = Set::of(1, 2, 3, 4, 5, 6, 7)\n    let ys: List<Set<Int>> = []\n    var s1 = mk()\n    let w = weak(s1)\n    defer { print(alive(w)) }\n    ys.push(s1)\n    s1 = Set::of()\n    ys.clear()\n    let k = 9\n    st.insert(k % 30)\n    print(st.len())\n")),
        // P12: as P10 with a key that divides by zero (`k % z`, `z` = 0 declared first so the statement's base is the
        // same register: a non-literal divisor, refused).
        ("p12_div_zero_key_cleanup", p("    let st: Set<Int> = Set::of(1, 2, 3, 4, 5, 6, 7)\n    let z = 0\n    let ys: List<Set<Int>> = []\n    var s1 = mk()\n    let w = weak(s1)\n    defer { print(alive(w)) }\n    ys.push(s1)\n    s1 = Set::of()\n    ys.clear()\n    let k = 9\n    st.insert(k % z)\n    print(st.len())\n")),
        // P13: as P12 with a literal zero divisor (`k % 0`; refused by the literal check).
        ("p13_literal_zero_key_cleanup", p("    let st: Set<Int> = Set::of(1, 2, 3, 4, 5, 6, 7)\n    let ys: List<Set<Int>> = []\n    var s1 = mk()\n    let w = weak(s1)\n    defer { print(alive(w)) }\n    ys.push(s1)\n    s1 = Set::of()\n    ys.clear()\n    let k = 9\n    st.insert(k % 0)\n    print(st.len())\n")),
        // P14 (positive control for cleanup observation): the set's only owner is a stale lent-window copy one register
        // above the statement's base (`k` declared first shifts the layout); the statement completes and the function
        // returns normally, so `main`'s cleanup runs while its registers are live. The generic key copy into that
        // register released the set; a form that does not write it leaves it alive for the cleanup.
        ("p14_stale_dst_plus_one_normal_exit_cleanup", p("    let st: Set<Int> = Set::of(1, 2, 3, 4, 5, 6, 7)\n    let k = 9\n    let ys: List<Set<Int>> = []\n    var s1 = mk()\n    let w = weak(s1)\n    defer { print(alive(w)) }\n    ys.push(s1)\n    s1 = Set::of()\n    ys.clear()\n    st.insert(k)\n")),
        // P15: P14's layout with a key that panics (`big + big`): the unwinding pops `main`'s frame (releasing every
        // register) before running its cleanups (`exec::drive_unwind`), so no variant's register state is observable.
        ("p15_stale_dst_plus_one_panic_cleanup", p("    let st: Set<Int> = Set::of(1, 2, 3, 4, 5, 6, 7)\n    let big = 9223372036854775807\n    let ys: List<Set<Int>> = []\n    var s1 = mk()\n    let w = weak(s1)\n    defer { print(alive(w)) }\n    ys.push(s1)\n    s1 = Set::of()\n    ys.clear()\n    st.insert(big + big)\n")),
        // P16 (a first version was not discriminating: creating the closure after the push
        // overwrote the stale register): the key CALLS a closure (created first) that observes, through `w`, the set
        // whose only owner is a stale lent-window copy moved under the statement's base by `let k0`: (a) in its body
        // before a normal return, (b) in a `defer` run at its normal return. The generic form's receiver copy released the set
        // before the key's evaluation. No CollKey form admits a call in its key (`coll_key_op`: `call_free`), so every
        // real variant keeps the generic call here; a form that admitted the call and read the receiver in place would
        // let the closure see the set alive. The trailing `st.contains(1)` is the probe's CollKey site.
        ("p16a_key_call_observes_base", p("    let st: Set<Int> = Set::of(1, 2, 3, 4, 5, 6, 7)\n    var s1 = mk()\n    let w = weak(s1)\n    let f = fn() -> Int {\n        print(alive(w))\n        return 9\n    }\n    let ys: List<Set<Int>> = []\n    ys.push(s1)\n    s1 = Set::of()\n    ys.clear()\n    let k0 = 7\n    st.insert(f())\n    print(st.contains(1), k0)\n")),
        ("p16b_key_call_defer_observes_base", p("    let st: Set<Int> = Set::of(1, 2, 3, 4, 5, 6, 7)\n    var s1 = mk()\n    let w = weak(s1)\n    let f = fn() -> Int {\n        defer { print(alive(w)) }\n        return 9\n    }\n    let ys: List<Set<Int>> = []\n    ys.push(s1)\n    s1 = Set::of()\n    ys.clear()\n    let k0 = 7\n    st.insert(f())\n    print(st.contains(1), k0)\n")),
        // P17: a temporary receiver whose only owner is the temporary (`take()` empties the captured `c`), then an
        // `Upgrade` evaluated in place (no call, whose entry would release the callee region): the generic form's
        // result write released the receiver; a form that read the temporary in place leaves it alive.
        ("p17_temp_receiver_then_inline_upgrade", p("    var c: Set<Int> = Set::of(7)\n    let w = weak(c)\n    let take = fn() -> Set<Int> {\n        let s = c\n        c = Set::of()\n        return s\n    }\n    let k = 1\n    let a = take().contains(k)\n    let now = match w.upgrade() {\n        Some(s) => true\n        None => false\n    }\n    print(a, now)\n")),
        ("p6_temp_receiver_weak", p("    var c: Set<Int> = Set::of(7)\n    let w = weak(c)\n    let take = fn() -> Set<Int> {\n        let s = c\n        c = Set::of()\n        return s\n    }\n    let a = [1: take()].contains_key(1)\n    let b = alive(w)\n    print(a, b)\n")),
        // P18: a temporary receiver produced by a field read (lowering writes it directly into the window base), then
        // the record that owned the set replaced by a single `Move` (`b = b2`, no temporaries) and an in-place `Upgrade`:
        // the generic form's result write released the field copy; a form that read the field copy in place in its own
        // temporary leaves it alive. (P17 is not discriminating: a call result's temporary is left behind by the generic
        // form too.)
        (
            "p18_field_receiver_then_inline_upgrade",
            format!("record Box {{\n    s: Set<Int>\n}}\n{ALIVE_PROG}fn main() {{\n    var b = Box {{ s: Set::of(1, 2) }}\n    let b2 = Box {{ s: Set::of() }}\n    let w = weak(b.s)\n    let k = 2\n    let a = b.s.contains(k)\n    b = b2\n    let now = match w.upgrade() {{\n        Some(s) => true\n        None => false\n    }}\n    print(a, now)\n}}\n"),
        ),
    ]
}

#[test]
fn release_point_sweep() {
    let mut divs = 0usize;
    for (name, src) in release_programs() {
        let on = lower(&src, true);
        let off = lower(&src, false);
        assert!(
            !key_ops(&on.module).is_empty(),
            "{name}: lowered to CollKey"
        );
        for (form, m) in [("rule", &on.module), ("generic", &off.module)] {
            if let Some(f) = m.functions.iter().find(|f| f.name == "main") {
                for (i, ins) in f.code.iter().enumerate() {
                    println!("CKDUMP {name} {form} {i:4} {ins:?}");
                }
            }
        }
        let base = (
            run(&on.module, &Limits::default()),
            run(&off.module, &Limits::default()),
        );
        println!(
            "CKPROBE {name} unlimited rule={:?} generic={:?}",
            base.0, base.1
        );
        if class(&base.0) != class(&base.1) || base.0 .1 != base.1 .1 {
            divs += 1;
            println!("CKDIV {name} unlimited");
        }
        for n in 1..=48u32 {
            let l = Limits {
                max_objects: n,
                ..Limits::default()
            };
            let (a, b) = (run(&on.module, &l), run(&off.module, &l));
            if class(&a) != class(&b) || a.1 != b.1 {
                divs += 1;
                println!("CKDIV {name} max_objects={n} rule={a:?} generic={b:?}");
            }
        }
        for bytes in (0..=1024u64).map(|i| i * 8) {
            let l = Limits {
                max_heap_bytes: bytes,
                ..Limits::default()
            };
            let (a, b) = (run(&on.module, &l), run(&off.module, &l));
            if class(&a) != class(&b) || a.1 != b.1 {
                divs += 1;
                println!("CKDIV {name} max_heap_bytes={bytes} rule={a:?} generic={b:?}");
            }
        }
    }
    println!("CKSWEEP divergences={divs}");
    // The elision's release contract: never later than the generic form on any probe, under every object and byte
    // limit swept.
    assert_eq!(divs, 0, "release-point divergences from the generic form");
}

/// Receiver-copy elision, metered mode (language reference §15.5: "no cleanup runs after a resource-limit termination (a
/// finite step budget, …)"): for the cleanup probes P10–P13, under every step budget from 1 to 4000, the output of a
/// run that ends in a step-budget fault is a prefix of the generic form's unlimited output in both forms (a cleanup
/// that observed a reference the generic form had released would print a different line), and every run that does not
/// end in a step fault has the generic form's class and output (the variant's steps are fewer, so it completes at a
/// lower budget).
#[test]
fn cleanup_probes_metered_step_sweep() {
    for (name, src) in release_programs() {
        if !name.contains("cleanup") {
            continue;
        }
        let on = lower(&src, true);
        let off = lower(&src, false);
        let base_on = run(&on.module, &Limits::default());
        let base_off = run(&off.module, &Limits::default());
        // Class and output (an error's `pc` differs when instructions before the faulting one were removed).
        assert_eq!(
            (class(&base_on), &base_on.1),
            (class(&base_off), &base_off.1),
            "{name}: unlimited"
        );
        let top = 4000u64;
        let (mut faults, mut done) = (0u32, 0u32);
        for n in 1..=top {
            for (form, m) in [("rule", &on.module), ("generic", &off.module)] {
                let r = run(m, &finite(n));
                if r.0.contains("StepBudgetExceeded") {
                    faults += 1;
                    // Whatever was printed before the fault (a cleanup that ran on a normal exit before the budget ran
                    // out included) is a prefix of the generic unlimited output: no cleanup observed a different state.
                    assert!(
                        base_off.1.starts_with(&r.1),
                        "{name} {form} budget {n}: output {:?} is not a prefix of {:?}",
                        r.1,
                        base_off.1
                    );
                } else {
                    done += 1;
                    assert_eq!(
                        (class(&r), &r.1),
                        (class(&base_off), &base_off.1),
                        "{name} {form} budget {n}"
                    );
                }
            }
        }
        println!("CKMETER {name} step_faults={faults} completed={done}");
        assert!(
            faults > 0 && done > 0,
            "{name}: the sweep crosses the step total"
        );
    }
}

/// Receiver-copy elision, evaluation order of an in-place receiver read: a key that could write the receiver local (here a
/// call that reassigns the captured receiver) is not `call_free`, so the site keeps the generic call (the receiver is
/// copied before the key is evaluated); the output is the generic one.
#[test]
fn a_key_that_writes_the_receiver_keeps_the_generic_call() {
    let src = "fn main() {\n    var st: Set<Int> = Set::of(1)\n    let f = fn() -> Int {\n        st = Set::of(2)\n        return 1\n    }\n    let a = st.contains(f())\n    print(a, st.contains(2))\n}\n";
    let on = lower(src, true);
    let off = lower(src, false);
    assert_eq!(
        key_ops(&on.module).len(),
        1,
        "only `st.contains(2)` is lowered to CollKey"
    );
    let r = run(&on.module, &Limits::default());
    assert_eq!(r, run(&off.module, &Limits::default()));
    assert_eq!(
        r.1, "true true\n",
        "the receiver was read before the key reassigned it"
    );
}

/// Combined tree: the two release-point mechanisms (CK C′ for a set key operation, A-C′ for a fused map
/// `Option` match) in one program, under object-limit and byte-limit sweeps, against the fully generic program (no
/// `CollKey` lowering, no `Option`-match fusion). Admission must be at least the generic program's: wherever the
/// generic program completes, the optimized one completes with the same output; where both fail, with the same error
/// class; the only allowed difference is the optimized program completing where the generic one is refused (the
/// documented dead-`Option` window of the fused match). The counts are printed.
#[test]
fn combined_release_points_admit_at_least_the_generic_program() {
    let src = "fn main() {\n    let m: Map<Int, Int> = [1: 10, 2: 20]\n    let st: Set<Int> = Set::of(1, 2, 3)\n    let ys: List<Set<Int>> = []\n    var s1: Set<Int> = Set::of(7, 8, 9)\n    let w = weak(s1)\n    ys.push(s1)\n    s1 = Set::of()\n    ys.clear()\n    var r = 0\n    if st.contains(2) {\n        r = r + 1\n    }\n    match m.get(1) {\n        Some(v) => { r = r + v }\n        None => { }\n    }\n    let now = match w.upgrade() {\n        Some(s) => true\n        None => false\n    }\n    let t: List<Int> = [r]\n    print(r, now, t.len())\n}\n";
    let opt = lower(src, true).module;
    let gen = lower(src, false).module;
    assert!(!key_ops(&opt).is_empty(), "the set operation is a CollKey");
    assert!(key_ops(&gen).is_empty(), "the generic program has none");
    let run_gen = |l: &Limits| {
        crate::compact::OPT_MATCH_OFF.with(|c| c.set(true));
        let r = run(&gen, l);
        crate::compact::OPT_MATCH_OFF.with(|c| c.set(false));
        r
    };
    let mut limits: Vec<Limits> = (1..=48u32)
        .map(|n| Limits {
            max_objects: n,
            ..Limits::default()
        })
        .collect();
    limits.extend((0..=320u64).map(|i| Limits {
        max_heap_bytes: i * 16,
        ..Limits::default()
    }));
    let (mut same, mut more) = (0, 0);
    for l in &limits {
        let a = run(&opt, l);
        let g = run_gen(l);
        let ok = |r: &(String, String)| r.0.starts_with("Ok");
        match (ok(&a), ok(&g)) {
            (true, true) => {
                assert_eq!(a.1, g.1, "output, limits {} / {}", l.max_objects, l.max_heap_bytes);
                same += 1;
            }
            (false, false) => {
                assert_eq!(class(&a), class(&g), "error class, limits {} / {}", l.max_objects, l.max_heap_bytes);
                same += 1;
            }
            (true, false) => more += 1,
            (false, true) => panic!(
                "the optimized program is refused where the generic one completes: limits {} / {}: {a:?} vs {g:?}",
                l.max_objects, l.max_heap_bytes
            ),
        }
    }
    println!(
        "C17COMBINED limits {} same {same} optimized-admits-more {more}",
        limits.len()
    );
    assert!(same > 0);
}

/// Format 12 (v11 plus the typed map index write; v11 added the map match instruction), self-contained (runs in
/// every test run, unlike the corpus check above): a module with a `CollKey` is written with version 12 and read back;
/// the same bytes under the previous formats' headers (9, 10, 11) and an unknown one (13) are refused with exactly
/// `UnsupportedVersion`; a module without `CollKey` is also written as 12 and its older-headed forms refused — a
/// format-12 decoder accepts only format 12.
#[test]
fn format_versions_are_separate_in_every_run() {
    let src = "fn main() {\n    let st: Set<Int> = Set::of(1, 2)\n    print(st.contains(2))\n}\n";
    let with_key = lower(src, true).module;
    let without = lower(src, false).module;
    assert!(!key_ops(&with_key).is_empty(), "the CollKey form");
    assert!(key_ops(&without).is_empty(), "the generic form");
    for (name, m) in [("with CollKey", &with_key), ("without CollKey", &without)] {
        let bytes = pura_bytecode::encode(m).expect("encode");
        assert_eq!(&bytes[..4], &pura_bytecode::MAGIC[..], "{name}");
        assert_eq!(
            u16::from_le_bytes([bytes[4], bytes[5]]),
            13,
            "{name}: header"
        );
        let back = pura_bytecode::decode(&bytes).expect("decode");
        assert_eq!(back.format_version, 13, "{name}");
        for v in [9u16, 10, 11, 12, 14] {
            let mut x = bytes.clone();
            x[4..6].copy_from_slice(&v.to_le_bytes());
            assert_eq!(
                pura_bytecode::decode(&x).unwrap_err(),
                pura_bytecode::DecodeError::UnsupportedVersion {
                    found: v,
                    expected: 13
                },
                "{name}: version {v}"
            );
        }
    }
}

#[path = "coll_key_alias_tests.rs"]
mod alias;
