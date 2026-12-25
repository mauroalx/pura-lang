//! Differential tests between the two tiers that can run a collection operation: the extension tier (the instruction is
//! lowered at load time) and the general dispatch (it is not). Both call the same owner function; these tests run the
//! **same verified program in the same binary** through each tier and require every observable to be equal: result,
//! error (with its function and pc), output, live objects at teardown, and the exact boundary of every resource limit
//! (steps, key work, heap bytes, objects) together with the outcome one unit below it. Each run also proves which tier
//! it used (the extension tier's entry counters).

use crate::compact::Marking;
use pura_bytecode::{verify, BytecodeModule, FuncIdx};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::{Limits, NativeHost, StepBudget, StepPolicy, VmError};

fn finite(n: u64) -> StepPolicy {
    StepPolicy::Finite(StepBudget::new(n).expect("within the supported budget"))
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Tier {
    Extension,
    General,
}

/// Everything observable of one run. `entered` and `completed` are the extension tier's per-family counters.
#[derive(Debug, PartialEq, Eq, Clone)]
struct Outcome {
    result: String,
    output: String,
    live: Option<u32>,
}

struct Run {
    outcome: Outcome,
    entered: [u64; crate::ext::FAMILIES],
    completed: [u64; crate::ext::FAMILIES],
}

/// Restores the tier switch when dropped (also when a test assertion unwinds).
struct ForceGeneral;
impl ForceGeneral {
    fn set(on: bool) -> ForceGeneral {
        crate::ext::GENERAL_ONLY.with(|g| g.set(on));
        ForceGeneral
    }
}
impl Drop for ForceGeneral {
    fn drop(&mut self) {
        crate::ext::GENERAL_ONLY.with(|g| g.set(false));
    }
}

fn run_in(tier: Tier, m: &BytecodeModule, limits: &Limits, before: impl FnOnce()) -> Run {
    let _guard = ForceGeneral::set(tier == Tier::General);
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
    crate::ext::EXECUTED.with(|c| c.set([0; crate::ext::FAMILIES]));
    crate::ext::COMPLETED.with(|c| c.set([0; crate::ext::FAMILIES]));
    before();
    let res = crate::exec::execute_value(&v, &host, FuncIdx(main), &[], &mut out, limits);
    Run {
        outcome: Outcome {
            result: format!("{res:?}"),
            output: String::from_utf8(out).expect("utf-8"),
            live: crate::exec::test_hooks::LAST_LIVE.with(std::cell::Cell::get),
        },
        entered: crate::ext::EXECUTED.with(std::cell::Cell::get),
        completed: crate::ext::COMPLETED.with(std::cell::Cell::get),
    }
}

/// Both tiers under `limits`: equal outcomes, every object released, and each run in the tier it claims.
/// Restores the production marking rule when dropped (also when a test assertion unwinds).
struct ForceMarking;
impl ForceMarking {
    fn set(m: Marking) -> ForceMarking {
        crate::compact::MARKING.with(|c| c.set(m));
        ForceMarking
    }
}
impl Drop for ForceMarking {
    fn drop(&mut self) {
        crate::compact::MARKING.with(|c| c.set(Marking::Loops));
    }
}

/// The extension tier's run with every extension operation continued the given way.
fn run_marked(marking: Marking, m: &BytecodeModule, limits: &Limits) -> Run {
    let _guard = ForceMarking::set(marking);
    run_in(Tier::Extension, m, limits, || ())
}

/// One program under one set of limits: the extension tier under the production marking, with every operation run
/// alone and with every operation continued in the stretch, and the general tier, all with the same outcome.
fn both(m: &BytecodeModule, limits: &Limits, what: &str) -> (Outcome, [u64; crate::ext::FAMILIES]) {
    let e = run_in(Tier::Extension, m, limits, || ());
    for marking in [Marking::Never, Marking::Always] {
        let x = run_marked(marking, m, limits);
        assert_eq!(
            x.outcome, e.outcome,
            "{what}: the outcome depends on how extension operations continue ({marking:?})"
        );
        assert_eq!(
            x.entered, e.entered,
            "{what}: the operations entered depend on how they continue ({marking:?})"
        );
        assert_eq!(
            x.completed, e.completed,
            "{what}: the operations completed depend on how they continue ({marking:?})"
        );
    }
    let g = run_in(Tier::General, m, limits, || ());
    assert_eq!(
        g.entered,
        [0; crate::ext::FAMILIES],
        "{what}: the general run entered the extension tier"
    );
    assert_eq!(e.outcome, g.outcome, "{what}: the tiers differ");
    assert_eq!(e.outcome.live, Some(0), "{what}: objects left at teardown");
    (e.outcome, e.entered)
}

/// The smallest value of one limit under which the program gives `reference` in `tier`, by binary search.
fn boundary(
    tier: Tier,
    m: &BytecodeModule,
    reference: &Outcome,
    hi: u64,
    set: &dyn Fn(&mut Limits, u64),
) -> u64 {
    let same = |x: u64| {
        let mut l = Limits::default();
        set(&mut l, x);
        run_in(tier, m, &l, || ()).outcome == *reference
    };
    assert!(same(hi), "the reference outcome at the upper bound");
    let (mut lo, mut hi) = (0u64, hi);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if same(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

type Setter = (&'static str, u64, fn(&mut Limits, u64));

const LIMITS: [Setter; 4] = [
    ("steps", 1 << 24, |l, x| l.steps = finite(x)),
    ("key work", 1 << 24, |l, x| l.max_key_work = x),
    ("heap bytes", 1 << 26, |l, x| l.max_heap_bytes = x),
    ("objects", 1 << 16, |l, x| l.max_objects = x as u32),
];

/// The full comparison of one program: reference outcome, then for each limit the exact boundary in each tier, the
/// outcome at the boundary, one below and two below. Returns the extension tier's entry counts of the reference run.
fn equivalent(name: &str, src: &str) -> [u64; crate::ext::FAMILIES] {
    let m = compile(src);
    let (reference, entered) = both(&m, &Limits::default(), name);
    for (limit, hi, set) in LIMITS {
        let be = boundary(Tier::Extension, &m, &reference, hi, &set);
        let bg = boundary(Tier::General, &m, &reference, hi, &set);
        assert_eq!(
            be, bg,
            "{name}: the {limit} boundary differs between the tiers"
        );
        for below in 0..=2u64 {
            let Some(x) = be.checked_sub(below) else {
                continue;
            };
            let mut l = Limits::default();
            set(&mut l, x);
            both(
                &m,
                &l,
                &format!("{name}: {limit} = boundary - {below} ({x})"),
            );
        }
    }
    entered
}

/// Every step budget from 0 to the boundary: the whole sequence of outcomes (refusal point, output so far, the error
/// reached, cleanup that ran or was cut short) is equal in the two tiers.
fn every_step_budget(name: &str, src: &str) {
    let m = compile(src);
    let (reference, _) = both(&m, &Limits::default(), name);
    let set: fn(&mut Limits, u64) = |l, x| l.steps = finite(x);
    let b = boundary(Tier::Extension, &m, &reference, 1 << 20, &set);
    assert!(
        b > 0 && b < 20_000,
        "{name}: boundary {b} is not small enough to enumerate"
    );
    for x in 0..=b + 1 {
        let l = Limits {
            steps: finite(x),
            ..Limits::default()
        };
        both(&m, &l, &format!("{name}: step budget {x}"));
    }
}

const COLL: usize = crate::ext::FAM_COLL as usize;
const MEMBER: usize = crate::ext::FAM_MEMBER as usize;

/// Indexing and `len` (collection family) over lists and maps, with scalar and heap elements.
#[test]
fn indexing_and_len_are_equal_in_both_tiers_at_every_limit_boundary() {
    let n = equivalent(
        "index/len",
        "fn main() {\n    let xs: List<Int> = [3, 1, 4, 1, 5]\n    let m: Map<Int, Int> = [:]\n    var i = 0\n    var s = 0\n    while i < 40 {\n        m[i % 7] = i\n        xs[i % 5] = xs[(i + 1) % 5] + m[i % 7]\n        s = s + xs[i % 5] + xs.len() + m.len()\n        i = i + 1\n    }\n    print(s, xs, m.len())\n}\n",
    );
    assert!(n[COLL] >= 40 * 6, "collection family entered: {n:?}");
    let n = equivalent(
        "index/len of heap elements",
        "fn main() {\n    let xs: List<String> = [\"a\", \"bb\", \"ccc\"]\n    let m: Map<String, List<Int>> = [:]\n    var i = 0\n    while i < 12 {\n        m[xs[i % 3]] = [i, i + 1]\n        xs[i % 3] = xs[(i + 1) % 3]\n        i = i + 1\n    }\n    print(xs, m.len(), m[xs[0]], m[xs[0]].len())\n}\n",
    );
    assert!(n[COLL] >= 12 * 4, "collection family entered: {n:?}");
}

/// The eight members with inline results (member family), each reached, with scalar and heap keys.
#[test]
fn the_inline_result_members_are_equal_in_both_tiers_at_every_limit_boundary() {
    let n = equivalent(
        "members",
        "fn main() {\n    let xs: List<Int> = []\n    let m: Map<Int, Int> = [:]\n    let s: Set<Int> = Set::of()\n    var i = 0\n    var c = 0\n    if xs.is_empty() { c = c + 1 }\n    if m.is_empty() { c = c + 2 }\n    if s.is_empty() { c = c + 4 }\n    while i < 60 {\n        xs.push(i)\n        m[i % 11] = i\n        if s.insert(i % 13) { c = c + 1 }\n        if m.contains_key(i % 17) { c = c + 2 }\n        if s.contains(i % 7) { c = c + 3 }\n        if s.remove(i % 5) { c = c + 5 }\n        if xs.is_empty() { c = c + 7 }\n        if m.is_empty() { c = c + 11 }\n        if s.is_empty() { c = c + 13 }\n        i = i + 1\n    }\n    print(c, xs.len(), m.len(), s.len())\n}\n",
    );
    assert!(n[MEMBER] >= 60 * 7 + 3, "member family entered: {n:?}");
    let n = equivalent(
        "members with heap keys and elements",
        "fn main() {\n    let names: List<String> = [\"ann\", \"bob\", \"cy\", \"dee\"]\n    let seen: Set<String> = Set::of()\n    let by: Map<String, Int> = [:]\n    let all: List<List<String>> = []\n    var i = 0\n    var c = 0\n    while i < 16 {\n        if seen.insert(names[i % 4]) { c = c + 1 }\n        by[names[i % 4]] = i\n        if by.contains_key(names[(i + 1) % 4]) { c = c + 2 }\n        if seen.contains(names[(i + 2) % 4]) { c = c + 3 }\n        if i % 5 == 0 { if seen.remove(names[i % 4]) { c = c + 5 } }\n        all.push(names)\n        i = i + 1\n    }\n    print(c, seen.len(), by.len(), all.len(), all[3])\n}\n",
    );
    assert!(n[MEMBER] >= 16 * 4, "member family entered: {n:?}");
}

/// Runtime errors raised by a lowered operation: the same error, function and pc, the same output before it, and the
/// same cleanup (a `defer` that observes the collections after the failure), at every step budget.
#[test]
fn errors_cleanup_and_unwinding_are_equal_in_both_tiers_at_every_step_budget() {
    every_step_budget(
        "index out of bounds, with cleanup",
        "fn main() {\n    let xs: List<Int> = [1, 2]\n    let s: Set<Int> = Set::of()\n    defer {\n        print(\"cleanup\", xs, xs.len(), s.len(), s.contains(1))\n    }\n    if s.insert(1) { print(xs[1]) }\n    xs.push(9)\n    print(xs[7])\n    print(\"unreachable\")\n}\n",
    );
    every_step_budget(
        "missing key, with cleanup",
        "fn main() {\n    let m: Map<Int, Int> = [:]\n    defer {\n        print(\"cleanup\", m.len(), m.contains_key(2), m.is_empty())\n    }\n    m[1] = 10\n    m[2] = 20\n    print(m[1] + m[2])\n    print(m[3])\n    print(\"unreachable\")\n}\n",
    );
    every_step_budget(
        "index write out of bounds inside a callee",
        "fn put(xs: List<Int>, i: Int) -> Int {\n    defer {\n        print(\"inner\", xs.len())\n    }\n    xs[i] = 5\n    return xs.len()\n}\nfn main() {\n    let xs: List<Int> = [0]\n    defer {\n        print(\"outer\", xs, xs.is_empty())\n    }\n    print(put(xs, 0))\n    print(put(xs, 3))\n}\n",
    );
    let n = equivalent(
        "errors at every limit boundary",
        "fn main() {\n    let m: Map<Int, List<Int>> = [:]\n    let s: Set<Int> = Set::of()\n    defer {\n        print(\"cleanup\", m.len(), s.len())\n    }\n    var i = 0\n    while i < 20 {\n        m[i] = [i]\n        if s.insert(i % 6) { m[i].push(i) }\n        i = i + 1\n    }\n    print(m[19].len(), m[40].len())\n}\n",
    );
    assert!(n[COLL] > 0 && n[MEMBER] > 0, "both families entered: {n:?}");
}

/// A reference count defect injected at a member call of a source program (the window registers hold copies there, so
/// the object is still live at the call and the defect surfaces later): both tiers report the same outcome at every
/// step budget. The stale-reference refusal itself is tested at bytecode level, where a window register can hold the
/// only reference (`v8_tests::a_stale_member_argument_is_refused_before_the_members_step_in_both_tiers`).
#[test]
fn an_injected_stale_argument_is_refused_identically_in_both_tiers() {
    let m = compile(
        "fn main() {\n    let inner: List<Int> = [1]\n    let all: List<List<Int>> = []\n    all.push(inner)\n    print(all.len())\n}\n",
    );
    let (reference, entered) = both(&m, &Limits::default(), "push of a heap value");
    assert_eq!(reference.output, "1\n");
    assert_eq!(entered[MEMBER], 1, "the push runs in the member family");
    let set: fn(&mut Limits, u64) = |l, x| l.steps = finite(x);
    let b = boundary(Tier::Extension, &m, &reference, 1 << 16, &set);
    for j in 0..2u32 {
        for x in 0..=b + 1 {
            let l = Limits {
                steps: finite(x),
                ..Limits::default()
            };
            let inject = || crate::exec::test_hooks::stale_arg_at_next_native(j);
            let e = run_in(Tier::Extension, &m, &l, inject);
            let g = run_in(Tier::General, &m, &l, inject);
            assert_eq!(
                (&e.outcome.result, &e.outcome.output),
                (&g.outcome.result, &g.outcome.output),
                "stale argument {j} at step budget {x}"
            );
            assert_eq!(g.entered, [0; crate::ext::FAMILIES]);
        }
    }
}

/// A heap fault latched while a member runs stops execution with `HeapIntegrity` in both tiers, with the same output.
#[test]
fn a_fault_latched_during_a_member_stops_both_tiers_identically() {
    let m = compile(
        "fn main() {\n    let s: Set<Int> = Set::of()\n    if s.insert(1) { print(\"inserted\") }\n    print(\"after\", s.len())\n}\n",
    );
    let inject = || crate::exec::test_hooks::latch_after_first_native();
    let e = run_in(Tier::Extension, &m, &Limits::default(), inject);
    let g = run_in(Tier::General, &m, &Limits::default(), inject);
    assert_eq!(
        e.outcome.result,
        format!("{:?}", Err::<(), _>(VmError::HeapIntegrity))
    );
    assert_eq!(
        (&e.outcome.result, &e.outcome.output),
        (&g.outcome.result, &g.outcome.output)
    );
    assert_eq!(e.outcome.output, "", "nothing runs after the fault");
    assert_eq!(e.entered[MEMBER], 1);
}

/// The counters: entries are counted once per operation for every family, completions only for operations that
/// returned; a failed operation is entered and not completed, in either family.
#[test]
fn entry_and_completion_counters_mean_the_same_for_every_family() {
    let m = compile(
        "fn main() {\n    let xs: List<Int> = [1]\n    let s: Set<Int> = Set::of()\n    if s.insert(2) { print(xs.len()) }\n    print(xs[5])\n}\n",
    );
    let e = run_in(Tier::Extension, &m, &Limits::default(), || ());
    assert!(
        e.outcome.result.contains("IndexOutOfBounds"),
        "{}",
        e.outcome.result
    );
    assert_eq!((e.entered[MEMBER], e.completed[MEMBER]), (1, 1));
    assert_eq!(
        (e.entered[COLL], e.completed[COLL]),
        (2, 1),
        "len completed; the index read failed"
    );
}

/// The collection members of the host: every member is registered exactly once, under its own name, and its tag is the
/// member whose implementation the registered function runs (there is no way to build an entry otherwise:
/// `NativeHost::push_member`). The declared signature has the member's arity and result.
#[test]
fn every_collection_member_is_registered_once_under_its_own_name() {
    use crate::native::CollMember;
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let mut seen = [0u32; CollMember::COUNT as usize];
    for i in 0..host.len() {
        let Some(m) = host.member_of(i as u32) else {
            continue;
        };
        seen[m as usize] += 1;
        assert_eq!(host.name(i), Some(m.name()), "native {i}");
        let sig = reg
            .param_sig(i)
            .unwrap_or_else(|| panic!("member {} has a parametric signature", m.name()));
        assert_eq!(sig.params.len(), usize::from(m.arity()), "{}", m.name());
        assert_eq!(
            sig.ret,
            pura_bytecode::NTy::Leaf(m.result()),
            "{}",
            m.name()
        );
    }
    assert_eq!(seen, [1; CollMember::COUNT as usize], "each member once");
    for c in 0..CollMember::COUNT {
        assert_eq!(CollMember::from_code(c).map(|m| m as u8), Some(c));
    }
    assert_eq!(CollMember::from_code(CollMember::COUNT), None);
}

/// A member is the implementation of exactly its own native: the native of member `m` is bound to `m` in every
/// host that has the collection natives, at the catalog's index, and nowhere else.
#[test]
fn every_member_is_bound_to_its_own_native_at_the_catalogs_index() {
    use crate::native::CollMember;
    for host in [
        NativeHost::standard().with_collections(),
        NativeHost::conformance().with_collections(),
        NativeHost::new().with_collections(),
    ] {
        for c in 0..CollMember::COUNT {
            let m = CollMember::from_code(c).unwrap();
            let idx = host.catalog().index_of(m.native()).unwrap();
            assert_eq!(host.member_of(idx), Some(m));
            assert_eq!(host.name(idx as usize), Some(m.native().name()));
        }
        let tagged = (0..host.len())
            .filter(|i| host.member_of(*i as u32).is_some())
            .count();
        assert_eq!(tagged, usize::from(CollMember::COUNT));
    }
    // Without the collection natives no entry is a member.
    let plain = NativeHost::conformance();
    assert!((0..plain.len()).all(|i| plain.member_of(i as u32).is_none()));
}

/// Adding the collection natives to a host that has them changes nothing (each member stays registered once).
#[test]
fn adding_the_collection_natives_twice_changes_nothing() {
    let once = NativeHost::standard().with_collections();
    let twice = NativeHost::standard().with_collections().with_collections();
    assert_eq!(once.len(), 26);
    assert_eq!(twice.len(), 26);
    assert_eq!(once.registry(), twice.registry());
}

/// The two continuations of an extension operation are selected by the loop it is in, and each is exercised: in a
/// loop of simple instructions and extension operations only, every operation continues in the stretch, entered once
/// per stop of the simple loop; in a loop that also calls a function, every operation runs alone. The counters are
/// those of the entry function, so a run that took the other continuation fails here with the correct output.
#[test]
fn the_loop_an_extension_operation_is_in_selects_how_it_continues() {
    fn stops(src: &str, marking: Marking) -> (String, (u64, u64)) {
        let m = compile(src);
        crate::exec::EXT_STOPS.with(|c| c.set((0, 0)));
        let r = run_marked(marking, &m, &Limits::default());
        assert!(r.outcome.result.starts_with("Ok"), "{:?}", r.outcome);
        (
            r.outcome.output,
            crate::exec::EXT_STOPS.with(std::cell::Cell::get),
        )
    }
    // A contained loop: 40 iterations, two operations each (`xs[i]`, `xs.len()`).
    let contained =
        "fn main() {\n    let xs: List<Int> = [3, 5, 7, 9]\n    var s = 0\n    var i = 0\n    \
while i < 40 {\n        s = s + xs[i % 4] + xs.len()\n        i = i + 1\n    }\n    print(s)\n}\n";
    let (out, (alone, stretch)) = stops(contained, Marking::Loops);
    assert_eq!(out, "400\n");
    assert_eq!(alone, 0, "no operation of a contained loop runs alone");
    assert!(
        (1..=2).contains(&stretch),
        "the whole loop runs in at most two stretches, not one per operation: {stretch}"
    );
    // The same loop with a call in its body: 40 iterations, two operations each, every one alone.
    let calling = "fn id(x: Int) -> Int {\n    return x\n}\nfn main() {\n    let xs: List<Int> = [3, 5, 7, 9]\n    \
var s = 0\n    var i = 0\n    while i < 40 {\n        s = s + xs[id(i) % 4] + xs.len()\n        i = i + 1\n    }\n    \
print(s)\n}\n";
    let (out, (alone, stretch)) = stops(calling, Marking::Loops);
    assert_eq!(out, "400\n");
    assert_eq!(
        (alone, stretch),
        (80, 0),
        "every operation of a calling loop runs alone"
    );
    // The seam's two extremes take the other continuation on each program, with the same output.
    let (out, (alone, stretch)) = stops(contained, Marking::Never);
    assert_eq!((out.as_str(), alone, stretch), ("400\n", 80, 0));
    let (out, (alone, stretch)) = stops(calling, Marking::Always);
    assert_eq!((out.as_str(), alone), ("400\n", 0));
    assert_eq!(
        stretch, 40,
        "one stretch per iteration: the call ends it, the second operation continues it"
    );
}

/// Every object budget from 0 to one past the boundary: at each one the two tiers (and both continuations of the
/// extension tier) end the same way, and no object is left at teardown — whatever operation the budget refuses, and
/// whatever that operation had already done.
fn every_object_budget(name: &str, src: &str) {
    let m = compile(src);
    let (reference, _) = both(&m, &Limits::default(), name);
    let set: fn(&mut Limits, u64) = |l, x| l.max_objects = x as u32;
    let b = boundary(Tier::Extension, &m, &reference, 1 << 16, &set);
    assert!(
        b > 0 && b < 200,
        "{name}: object boundary {b} is not small enough to enumerate"
    );
    for x in 0..=b + 1 {
        let mut l = Limits::default();
        set(&mut l, x);
        both(&m, &l, &format!("{name}: object budget {x}"));
    }
}

const OWN_LIST: &str = "fn alive(w: Weak<List<Int>>) -> Bool {\n    return match w.upgrade() {\n        Some(l) => true\n        None => false\n    }\n}\n\nfn main() {\n    var a: List<Int> = [1]\n    let wa = weak(a)\n    let outer: List<List<Int>> = []\n    let empty: List<Int> = []\n    outer.push(a)\n    a = empty\n    print(alive(wa), outer.len())\n    var got: List<Int> = outer[0]\n    let fresh: List<Int> = [2]\n    let wf = weak(fresh)\n    outer[0] = fresh\n    print(alive(wa), alive(wf), got.len())\n    got = empty\n    print(alive(wa), alive(wf))\n    outer[0] = empty\n    print(alive(wa), alive(wf))\n    var i = 0\n    while i < 3 {\n        var t: List<Int> = [i]\n        let wt = weak(t)\n        outer.push(t)\n        t = empty\n        print(alive(wt), outer.len(), outer.is_empty())\n        outer[outer.len() - 1] = empty\n        print(alive(wt))\n        i = i + 1\n    }\n}\n";
const OWN_MAP: &str = "fn alive(w: Weak<List<Int>>) -> Bool {\n    return match w.upgrade() {\n        Some(l) => true\n        None => false\n    }\n}\n\nfn main() {\n    let empty: List<Int> = []\n    var v: List<Int> = [1]\n    let wv = weak(v)\n    let m: Map<Int, List<Int>> = [:]\n    m[7] = v\n    v = empty\n    print(alive(wv), m.len(), m.contains_key(7), m.is_empty())\n    var got: List<Int> = m[7]\n    var r: List<Int> = [2]\n    let wr = weak(r)\n    m[7] = r\n    r = empty\n    print(alive(wv), alive(wr), got.len(), m.len())\n    got = empty\n    print(alive(wv), alive(wr))\n    m[7] = empty\n    print(alive(wv), alive(wr))\n    let s: Set<Int> = Set::of()\n    print(s.insert(3), s.insert(3), s.contains(3), s.remove(3), s.remove(3), s.is_empty())\n}\n";
const ERR_AFTER_WORK: &str = "fn main() {\n    let outer: List<List<Int>> = []\n    var i = 0\n    while i < 4 {\n        let t: List<Int> = [i, i]\n        outer.push(t)\n        print(outer.len())\n        i = i + 1\n    }\n    let m: Map<Int, List<Int>> = [:]\n    m[1] = outer[0]\n    m[2] = outer[1]\n    print(m.len())\n    outer[9] = outer[0]\n    print(\"unreachable\")\n}\n";

/// What the extension operations do to the lifetime of heap values, observed through weak references: `push` and an
/// indexed store keep the stored value alive after its variable lets go of it; an indexed read gives the reader its own
/// reference, which outlives the container's; an indexed store over an element releases the element, and the object is
/// destroyed exactly when its last reference goes. The expected output was recorded from an earlier, separately built
/// interpreter for the same source (recorded, not derived from this tree). On top of that: both tiers and both
/// continuations agree at every limit boundary, at every step budget and at every object budget, with no object left at
/// teardown in any of those runs — including the run that ends in an error after part of the work is done.
#[test]
fn heap_value_lifetimes_follow_the_baseline_in_both_tiers_at_every_budget() {
    let cases: [(&str, &str, &str, &str); 3] = [
        (
            "list ownership",
            OWN_LIST,
            "true 1\ntrue true 1\nfalse true\nfalse true\ntrue 2 false\nfalse\ntrue 3 false\nfalse\ntrue 4 false\nfalse\n",
            "Ok",
        ),
        (
            "map ownership",
            OWN_MAP,
            "true 1 true false\ntrue true 1 1\nfalse true\nfalse false\ntrue false true true false true\n",
            "Ok",
        ),
        (
            "error after work",
            ERR_AFTER_WORK,
            "1\n2\n3\n4\n2\n",
            "Err(IndexOutOfBounds",
        ),
    ];
    for (name, src, output, result) in cases {
        let (reference, entered) = both(&compile(src), &Limits::default(), name);
        assert_eq!(reference.output, output, "{name}: the baseline's output");
        assert!(
            reference.result.starts_with(result),
            "{name}: {}",
            reference.result
        );
        assert!(
            entered[COLL] > 0 && entered[MEMBER] > 0,
            "{name}: both families ran in the extension tier: {entered:?}"
        );
        equivalent(name, src);
        every_step_budget(name, src);
        every_object_budget(name, src);
    }
    let (reference, _) = both(
        &compile(ERR_AFTER_WORK),
        &Limits::default(),
        "error after work",
    );
    assert!(
        reference.result.contains("index: 9") && reference.result.contains("len: 4"),
        "the error names the index and the length: {}",
        reference.result
    );
}
