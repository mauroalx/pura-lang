//! `CollKey` destination aliasing and the destination after a failed operation.
//!
//! The compiler emits two shapes: a temporary receiver placed in the result register (`dst == coll`) and a local
//! receiver read in place with the result in the statement's first temporary (`dst` distinct from both operands); the
//! key always occupies the register above `dst`. A destination that is also the key register (`dst == key`) is never
//! emitted by the compiler but is admitted by the verifier, so it is a hand-built shape: the key must be read before
//! the result write replaces it, and `dst`'s previous content (the key itself) must not be released before the member
//! operation reads it.

use pura_bytecode::{verify, BytecodeModule, FuncIdx, Instr, Reg};

use super::{class, key_ops, lower, run, ALIVE_PROG};
use crate::{Limits, NativeHost};

/// Rewrites every `CollKey` of `main` so that its destination is also its key register: the instruction that placed
/// the key (a `Move` from a local into the key register) is retargeted to the destination, and the `CollKey` reads its
/// key from there. Returns the number of rewritten sites.
fn alias_dst_to_key(m: &mut BytecodeModule) -> usize {
    let f = m
        .functions
        .iter_mut()
        .find(|f| f.name == "main")
        .expect("main");
    let sites: Vec<(usize, Reg, Reg)> = f
        .code
        .iter()
        .enumerate()
        .filter_map(|(j, i)| match *i {
            Instr::CollKey { dst, key, .. } => Some((j, dst, key)),
            _ => None,
        })
        .collect();
    let mut n = 0;
    for (j, dst, key) in sites {
        assert!(j > 0 && dst != key, "the compiler never emits dst == key");
        match &mut f.code[j - 1] {
            Instr::Move { dst: d, .. } if *d == key => *d = dst,
            other => panic!("the key is placed by a Move into the key register: {other:?}"),
        }
        if let Instr::CollKey { key: k, .. } = &mut f.code[j] {
            *k = dst;
        }
        n += 1;
    }
    n
}

/// One run with the general tier forced or not, and with the set fast paths disabled or not: the outcome, the output,
/// the objects alive after teardown and the extension tier's executions of the two `CollKey` slots (set, other).
fn run_tier(
    m: &BytecodeModule,
    general: bool,
    set_fast_off: bool,
) -> (String, String, Option<u32>, (u64, u64)) {
    struct Restore;
    impl Drop for Restore {
        fn drop(&mut self) {
            crate::ext::GENERAL_ONLY.with(|g| g.set(false));
            crate::collections::table::SET_KEY_INT_OFF.with(|g| g.set(false));
        }
    }
    let _r = Restore;
    crate::ext::GENERAL_ONLY.with(|g| g.set(general));
    crate::collections::table::SET_KEY_INT_OFF.with(|g| g.set(set_fast_off));
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(m, &reg).unwrap_or_else(|e| panic!("verifies: {e:?}"));
    let main = m
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main") as u32;
    let mut out: Vec<u8> = Vec::new();
    crate::exec::test_hooks::LAST_LIVE.with(|l| l.set(None));
    crate::ext::SLOT_EXECUTED.with(|c| c.set([0; 256]));
    let res =
        crate::exec::execute_value(&v, &host, FuncIdx(main), &[], &mut out, &Limits::default());
    let s = crate::ext::SLOT_EXECUTED.with(std::cell::Cell::get);
    (
        format!("{res:?}"),
        String::from_utf8(out).expect("utf-8"),
        crate::exec::test_hooks::LAST_LIVE.with(std::cell::Cell::get),
        (
            s[usize::from(crate::ext::SLOT_SET_KEY_FOR_TEST)],
            s[usize::from(crate::ext::SLOT_COLL_KEY_FOR_TEST)],
        ),
    )
}

/// `dst == key` (hand-built; verifier-admitted): a set insertion, a set membership test and a map membership test whose
/// destination is their key register give the compiled program's results in the extension tier and in the general
/// tier, with the set fast paths on and off (both set entries, `exec::coll_key` and `exec::set_coll_key`, are reached).
/// A form that released or overwrote `dst` before the member operation when `dst == key` would read a `Bool` key:
/// `st.contains(i + 1)` would never find it and the sum would differ.
#[test]
fn a_destination_that_is_the_key_register_is_written_after_the_operation() {
    let src = "fn main() {\n    let st: Set<Int> = Set::of(1, 2)\n    let m: Map<Int, Int> = [1: 10]\n    var i = 0\n    var s = 0\n    while i < 3 {\n        let a = i + 2\n        if st.insert(a) { s = s + 1 }\n        let b = i + 1\n        if st.contains(b) { s = s + 10 }\n        let c = i\n        if m.contains_key(c) { s = s + 100 }\n        i = i + 1\n    }\n    print(s, st.len())\n}\n";
    let compiled = lower(src, true).module;
    assert_eq!(key_ops(&compiled).len(), 3, "three CollKey sites");
    let mut aliased = compiled.clone();
    assert_eq!(alias_dst_to_key(&mut aliased), 3, "every site rewritten");
    let expected = "132 4\n";
    for set_fast_off in [false, true] {
        let reference = run_tier(&compiled, false, set_fast_off);
        assert_eq!(
            (reference.0.as_str(), reference.1.as_str()),
            ("Ok(Unit)", expected),
            "compiled program (set fast paths off: {set_fast_off})"
        );
        for general in [false, true] {
            let r = run_tier(&aliased, general, set_fast_off);
            assert_eq!(
                (r.0.as_str(), r.1.as_str(), r.2),
                ("Ok(Unit)", expected, Some(0)),
                "dst == key, general tier {general}, set fast paths off {set_fast_off}"
            );
            let slots = if general { (0, 0) } else { (6, 3) };
            assert_eq!(
                r.3, slots,
                "the tier that ran (set slot, CollKey slot), general {general}"
            );
        }
    }
}

/// A failed `CollKey` with `dst` distinct from its operands: a key-work refusal (a controlled panic, so cleanups run)
/// of a membership test with a local receiver, in the layout of the cleanup probes of `release_programs` (the only
/// strong reference to a set that a `defer` observes through a weak reference is a stale copy in the statement's first
/// temporary). `CollKey` releases its destination's previous content before the member operation, and the unwinding
/// pops the frame (releasing every register) before running the cleanup, so whatever the destination holds after the
/// refusal is never observed: the cleanup prints what the generic form prints, under every key-work limit swept. The
/// sweep reaches the refusal at the `CollKey` itself, with the cleanup's line printed.
#[test]
fn a_failed_key_operation_leaves_no_observable_destination() {
    let src = format!(
        "{ALIVE_PROG}fn main() {{\n    let st: Set<Int> = Set::of(1, 2, 3, 4, 5, 6, 7)\n    let ys: List<Set<Int>> = []\n    var s1 = mk()\n    let w = weak(s1)\n    defer {{ print(alive(w)) }}\n    ys.push(s1)\n    s1 = Set::of()\n    ys.clear()\n    let k = 1\n    st.contains(k % 30)\n    print(st.len())\n}}\n"
    );
    let on = lower(&src, true);
    let off = lower(&src, false);
    assert_eq!(
        key_ops(&on.module).len(),
        1,
        "the membership test is a CollKey"
    );
    let main = on
        .module
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main");
    let pc = on.module.functions[main]
        .code
        .iter()
        .position(|i| matches!(i, Instr::CollKey { .. }))
        .expect("the CollKey site");
    let at_site = format!("KeyWorkLimitExceeded {{ func: {main}, pc: {pc},");
    let unlimited = run(&on.module, &Limits::default());
    assert_eq!(unlimited, run(&off.module, &Limits::default()));
    assert_eq!(unlimited.1, "7\nfalse\n", "{unlimited:?}");
    let mut refused_at_site = 0;
    for kw in 0..=16u64 {
        let l = Limits {
            max_key_work: kw,
            ..Limits::default()
        };
        let (a, b) = (run(&on.module, &l), run(&off.module, &l));
        assert_eq!(
            (class(&a), &a.1),
            (class(&b), &b.1),
            "max_key_work {kw}: {a:?} vs {b:?}"
        );
        if a.0.contains(&at_site) {
            assert_eq!(a.1, "false\n", "max_key_work {kw}: the cleanup ran: {a:?}");
            refused_at_site += 1;
        }
    }
    assert!(
        refused_at_site > 0,
        "the sweep reaches a refusal at the CollKey site ({at_site})"
    );
}
