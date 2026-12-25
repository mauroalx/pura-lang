//! Structural checks of the extension tier: the capacity of its label and slot namespaces, the count of transitions
//! from the simple loop to the general dispatch, and the attribution of every executed extension operation to its own
//! table slot. The counters they read are test-only (`#[cfg(test)]`): the distribution executable does not contain
//! them.

use pura_bytecode::{verify, BytecodeModule, FuncIdx};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::compact::ExtLabel;
use crate::{Limits, NativeHost};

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
    lower_module(&parsed.program, &model, &consts, "t.pr").module
}

struct Counts {
    output: String,
    general: u64,
    slots: [u64; 256],
}

fn run(src: &str, general_only: bool) -> Counts {
    struct Restore;
    impl Drop for Restore {
        fn drop(&mut self) {
            crate::ext::GENERAL_ONLY.with(|g| g.set(false));
        }
    }
    let _r = Restore;
    crate::ext::GENERAL_ONLY.with(|g| g.set(general_only));
    let m = compile(src);
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(&m, &reg).expect("verifies");
    let main = m
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main") as u32;
    let mut out = Vec::new();
    crate::exec::GENERAL_ENTRIES.with(|c| c.set(0));
    crate::ext::SLOT_EXECUTED.with(|c| c.set([0; 256]));
    let r = crate::exec::execute_value(&v, &host, FuncIdx(main), &[], &mut out, &Limits::default());
    assert!(r.is_ok(), "{r:?}\n{src}");
    Counts {
        output: String::from_utf8(out).expect("utf-8"),
        general: crate::exec::GENERAL_ENTRIES.with(std::cell::Cell::get),
        slots: crate::ext::SLOT_EXECUTED.with(std::cell::Cell::get),
    }
}

/// The family label namespace is exactly 0..=127 (7 bits beside the contained-loop mark): every id in range
/// round-trips unmarked, the first invalid id is 128 and every id from 128 to 255 is refused; distinct ids give
/// distinct labels (no aliasing, no wraparound). 256 table slots are NOT 256 families.
#[test]
fn family_label_namespace_is_exactly_128_ids() {
    let mut seen = std::collections::HashSet::new();
    for id in 0..=u8::MAX {
        match ExtLabel::new(id) {
            Some(l) => {
                assert!(id < 128, "id {id} accepted");
                assert_eq!((l.family(), l.in_contained_loop()), (id, false), "id {id}");
                assert!(
                    seen.insert(format!("{l:?}")),
                    "id {id}: label aliases another id"
                );
            }
            None => assert!(id >= 128, "id {id} refused"),
        }
    }
    assert_eq!(seen.len(), 128);
    assert!(
        ExtLabel::new(127).is_some() && ExtLabel::new(128).is_none(),
        "first invalid id is 128"
    );
    // FAMILIES <= 128 is a compile-time assertion in ext.rs.
}

/// The operation slot space is the 256 values of a `u8`; member codes map to `SLOT_MEMBER + code` without
/// wrapping: the last code that fits is `255 - SLOT_MEMBER`, every larger code has no slot, and no member slot
/// collides with a collection-instruction slot or with another member's.
#[test]
fn member_slots_never_wrap_or_alias() {
    use crate::ext::{member_slot_for_test as slot, SLOT_MEMBER_FOR_TEST as FIRST};
    let mut taken = std::collections::HashSet::new();
    for code in 0..=u8::MAX {
        match slot(code) {
            Some(s) => {
                assert_eq!(
                    u16::from(s),
                    u16::from(FIRST) + u16::from(code),
                    "code {code}"
                );
                assert!(
                    s >= FIRST,
                    "code {code}: member slot below the member range"
                );
                assert!(taken.insert(s), "code {code}: slot {s} aliased");
            }
            None => assert!(
                u16::from(FIRST) + u16::from(code) > 255,
                "code {code} refused although it fits"
            ),
        }
    }
    assert_eq!(taken.len(), 256 - usize::from(FIRST));
    assert_eq!(slot(255 - FIRST), Some(255));
    assert_eq!(
        slot(255 - FIRST + 1),
        None,
        "first member code without a slot"
    );
}

fn loop_src(body: &str, n: u32, pre: &str) -> String {
    format!("fn f(x: Int) -> Int {{\n    return x + 1\n}}\n\nfn main() {{\n{pre}    var s = 0\n    var j = 0\n    while j < {n} {{\n{body}        j = j + 1\n    }}\n    print(s)\n}}\n")
}

/// The per-iteration general-dispatch transitions of each loop body (the bodies and the declared values: the
/// per-iteration value, and the absolute count of a 10-iteration run). The values are fixed in advance, from a
/// measurement with the same counter on an earlier build of the interpreter, so a body whose operations fall back to
/// the general dispatch exceeds them.
const GENERAL_TRANSITION_CASES: &[(&str, &str, &str, u64, u64)] = &[
    ("arith", "        s = (s + j * 3) % 1000003\n", "", 0, 2),
    (
        "coll_index_len",
        "        s = (s + xs[j % 3] + xs.len()) % 1000003\n",
        "    let xs: List<Int> = [1, 2, 3]\n",
        0,
        6,
    ),
    (
        "coll_index_set",
        "        xs[j % 3] = j\n        s = (s + xs[1]) % 1000003\n",
        "    var xs: List<Int> = [1, 2, 3]\n",
        0,
        6,
    ),
    (
        "member",
        "        if !xs.is_empty() {\n            s = s + 1\n        }\n",
        "    let xs: List<Int> = [1, 2, 3]\n",
        0,
        6,
    ),
    ("pura_call", "        s = (s + f(j)) % 1000003\n", "", 0, 2),
];

/// The general-dispatch transitions of a loop do not grow with its iteration count for the bodies the simple
/// loop and the extension tier handle (declared per-iteration value, exact). Measured as G(1000) - G(10) over 990.
#[test]
fn general_dispatch_transitions_per_iteration_match_the_declared_budget() {
    for &(name, body, pre, per_iter, at10) in GENERAL_TRANSITION_CASES {
        let a = run(&loop_src(body, 10, pre), false);
        assert_eq!(
            a.general, at10,
            "{name}: absolute transitions of the 10-iteration run (recorded expectation)"
        );
        let b = run(&loop_src(body, 1000, pre), false);
        assert_eq!(
            b.general - a.general,
            per_iter * 990,
            "{name}: transitions {} (10 it.) vs {} (1000 it.)",
            a.general,
            b.general
        );
    }
}

/// Negative control: with nothing lowered (every collection operation in the general dispatch) the counter
/// grows with the iteration count — the gate above detects an operation that regresses to the general dispatch.
#[test]
fn counter_detects_operations_falling_back_to_the_general_dispatch() {
    let (_, body, pre, _, _) = GENERAL_TRANSITION_CASES[1];
    let a = run(&loop_src(body, 10, pre), true);
    let b = run(&loop_src(body, 1000, pre), true);
    assert!(
        b.general - a.general >= 990,
        "general-only: {} vs {}",
        a.general,
        b.general
    );
}

/// Every extension operation executed is attributed to its own table slot, exactly: n iterations of a body
/// with one index read, one `len`, one index write and one `is_empty` give n entries on each of those four slots and
/// none on any other slot; the general-only tier attributes none.
#[test]
fn extension_operations_are_attributed_exactly_per_slot() {
    let body = "        xs[j % 3] = j\n        s = (s + xs[1] + xs.len()) % 1000003\n        if xs.is_empty() {\n            s = 0\n        }\n";
    let pre = "    var xs: List<Int> = [1, 2, 3]\n";
    for n in [1u32, 7, 100] {
        let c = run(&loop_src(body, n, pre), false);
        let g = run(&loop_src(body, n, pre), true);
        assert_eq!(c.output, g.output, "n {n}: both tiers print the same");
        let used: Vec<(usize, u64)> = c
            .slots
            .iter()
            .enumerate()
            .filter(|(_, &k)| k > 0)
            .map(|(i, &k)| (i, k))
            .collect();
        assert_eq!(used.len(), 4, "n {n}: four operations attributed: {used:?}");
        assert!(
            used.iter().all(|&(_, k)| k == u64::from(n)),
            "n {n}: each operation exactly once per iteration: {used:?}"
        );
        assert!(
            g.slots.iter().all(|&k| k == 0),
            "n {n}: general-only tier attributes nothing"
        );
    }
}

/// A `NewRecord` whose record type is named directly runs without entering the general dispatch: the number of
/// general entries of a record-building loop does not grow with its iteration count, and its output is unchanged.
#[test]
fn direct_new_record_stays_out_of_the_general_dispatch() {
    let prog = |n: u32| {
        format!(
            "record Pair<T> {{ value: T, label: String }}\nfn main() {{\n    var i = 0\n    while i < {n} {{\n        let p = Pair {{ value: i, label: \"x\" }}\n        i = p.value + 1\n    }}\n    print(i)\n}}\n"
        )
    };
    let a = run(&prog(100), false);
    let b = run(&prog(1000), false);
    assert_eq!(a.output.trim(), "100");
    assert_eq!(b.output.trim(), "1000");
    assert_eq!(
        a.general, b.general,
        "general entries must not scale with the record loop ({} at 100, {} at 1000)",
        a.general, b.general
    );
}
