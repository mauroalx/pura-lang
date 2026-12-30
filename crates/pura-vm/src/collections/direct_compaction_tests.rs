//! The one-pass compaction of a direct-mode table. Every case runs the same operations on two tables, one
//! compacting in one pass and one with the general three passes (seam `DIRECT_COMPACT_OFF`), and requires the same
//! insertion order, the same index at every position, the same values, `Table::check` (with the direct-mode invariants)
//! and exact accounting after every compaction and after further operations; counters prove which form ran.

use super::keys::{KeyBudget, MAX_KEY_WORK};
use super::table::{self, MapEntry, COMPACTIONS, DIRECT_COMPACTIONS, DIRECT_COMPACT_OFF};
use super::Meter;
use crate::limits::Limits;
use crate::rheap::{Handle, Heap as RHeap, HeapLimits};
use crate::value::{HObj, Value};

type Heap = RHeap<HObj>;

fn heap() -> Heap {
    RHeap::new(HeapLimits {
        max_objects: u32::MAX,
        max_bytes: u64::MAX,
    })
    .unwrap()
}

/// One table's observable state: insertion order with values, the index, `[len, live, holes, cap]`, direct mode.
type State = (Vec<(i64, i64)>, Vec<(usize, u64, u32)>, [u64; 4], bool);

/// Two tables in one heap: `a` compacts in one pass, `b` with the general passes (the seam set around its operations).
struct T {
    h: Heap,
    a: Handle,
    b: Handle,
}

fn meter_op<R>(f: impl FnOnce(&mut Meter<'_>, &mut KeyBudget) -> R) -> R {
    let (mut st, l) = (0u64, Limits::default());
    let mut me = Meter::start(&mut st, &l).unwrap();
    let mut kb = KeyBudget::new(MAX_KEY_WORK);
    f(&mut me, &mut kb)
}

impl T {
    fn new() -> T {
        let mut h = heap();
        let a = meter_op(|me, _| table::new::<MapEntry>(&mut h, 0, me).unwrap());
        let b = meter_op(|me, _| table::new::<MapEntry>(&mut h, 0, me).unwrap());
        T { h, a, b }
    }
    /// Runs `f` on table `a` (seam clear) and on table `b` (seam set); returns both results.
    fn both<R>(&mut self, f: impl Fn(&mut Heap, &Handle) -> R) -> (R, R) {
        let ra = f(&mut self.h, &self.a);
        let old = DIRECT_COMPACT_OFF.with(|c| c.replace(true));
        let rb = f(&mut self.h, &self.b);
        DIRECT_COMPACT_OFF.with(|c| c.set(old));
        (ra, rb)
    }
    fn ins(&mut self, k: i64, v: i64) {
        let (x, y) = self.both(|h, m| {
            meter_op(|me, kb| {
                table::insert::<MapEntry>(h, m, Value::Int(k), Value::Int(v), kb, me, None).is_ok()
            })
        });
        assert!(x && y, "insert {k}");
    }
    fn del(&mut self, k: i64) -> (bool, bool) {
        self.both(|h, m| {
            meter_op(|me, kb| {
                table::remove::<MapEntry>(h, m, &Value::Int(k), kb, me, None)
                    .unwrap()
                    .0
                    .is_some()
            })
        })
    }
    fn get(&mut self, k: i64) -> (Option<i64>, Option<i64>) {
        self.both(|h, m| {
            meter_op(|me, kb| {
                table::get(h, m, &Value::Int(k), kb, me)
                    .unwrap()
                    .map(|v| match v {
                        Value::Int(i) => i,
                        o => panic!("{o:?}"),
                    })
            })
        })
    }
    /// The whole observable state of one table: insertion order with values, the index at every position, the
    /// counts and the mode (with `check` and exact accounting).
    fn state_of(&self, m: &Handle) -> State {
        let t = table::body::<MapEntry>(&self.h, m).unwrap();
        t.check(&self.h).unwrap();
        assert!(self.h.accounting_holds(), "exact charges");
        let mut order = Vec::new();
        let mut p = 0;
        while let Some(q) = t.next_live(p) {
            let e = t.entry(q).unwrap();
            match (&e.key, &e.value) {
                (Value::Int(k), Value::Int(v)) => order.push((*k, *v)),
                o => panic!("{o:?}"),
            }
            p = q + 1;
        }
        (
            order,
            table::index_for_test::<MapEntry>(&self.h, m),
            [t.len(), t.live(), t.holes(), t.cap()],
            t.direct(),
        )
    }
    /// Releases both tables (every handle is released before it is dropped).
    fn finish(self) {
        let T { mut h, a, b } = self;
        h.release(a);
        h.release(b);
    }
    fn states(&self) -> bool {
        let (sa, sb) = (self.state_of(&self.a), self.state_of(&self.b));
        assert_eq!(sa, sb, "the two tables differ");
        sa.3
    }
}

fn counts() -> (u64, u64) {
    (
        COMPACTIONS.with(|c| c.replace(0)),
        DIRECT_COMPACTIONS.with(|c| c.replace(0)),
    )
}

/// Removal orders that reach the compaction trigger (`holes > live + K0`) at different hole layouts: ascending (one run
/// at the start), descending (a run at the end), every other key then the rest (alternating holes merging into runs),
/// and a multiplicative scramble.
fn orders(n: i64) -> Vec<(&'static str, Vec<i64>)> {
    let asc: Vec<i64> = (0..n).collect();
    let desc: Vec<i64> = (0..n).rev().collect();
    let alt: Vec<i64> = (0..n).step_by(2).chain((1..n).step_by(2)).collect();
    let scr: Vec<i64> = (0..n).map(|i| (i * 37 + 11) % n).collect();
    vec![
        ("asc", asc),
        ("desc", desc),
        ("alt", alt),
        ("scramble", scr),
    ]
}

#[test]
fn one_pass_direct_compaction_equals_the_general_compaction() {
    counts();
    let mut compactions = (0u64, 0u64);
    for n in [40i64, 97, 300, 1000] {
        for (name, order) in orders(n) {
            let mut t = T::new();
            for k in 0..n {
                t.ins(k, k * 10);
            }
            assert!(t.states(), "{n} {name}: dense keys are direct");
            // Remove all but a few; compare after every removal (each compaction among them).
            for &k in order.iter().take((n - 3) as usize) {
                assert_eq!(t.del(k), (true, true), "{n} {name}: remove {k}");
                t.states();
            }
            // Re-insert some removed keys (appended at the end) and remove again: a second round of compactions.
            for &k in order.iter().take((n / 2) as usize) {
                t.ins(k, -k);
            }
            for &k in order.iter().skip(1).step_by(2).take((n / 3) as usize) {
                let (x, y) = t.del(k);
                assert_eq!(x, y, "{n} {name}: second removal of {k}");
                t.states();
            }
            for k in -2..n + 2 {
                let (x, y) = t.get(k);
                assert_eq!(x, y, "{n} {name}: get {k}");
            }
            let (c, d) = counts();
            compactions.0 += c;
            compactions.1 += d;
            t.finish();
        }
    }
    // `COMPACTIONS` counts every compaction (both forms, both tables).
    let (all, one_pass) = compactions;
    assert!(one_pass > 0, "the one-pass form ran");
    assert_eq!(
        all,
        2 * one_pass,
        "one general compaction on the seam side for every one-pass compaction"
    );
}

// ---- the larger direct index at a growth ------------------------------------------------------------------

use super::table::{
    idx_bits, idx_bytes, idx_positions, LARGER_INDEX_GROWTHS, LARGER_INDEX_OFF, MAX_DBITS,
};

/// One map built by inserting `keys` in order (with the larger index allowed or not), under `max_bytes`; returns the heap, the handle,
/// and whether every insertion was admitted.
fn build(keys: &[i64], larger: bool, max_bytes: u64) -> (Heap, Handle, bool) {
    let mut h = RHeap::new(HeapLimits {
        max_objects: u32::MAX,
        max_bytes,
    })
    .unwrap();
    let m = meter_op(|me, _| table::new::<MapEntry>(&mut h, 0, me)).unwrap();
    let old = LARGER_INDEX_OFF.with(|c| c.replace(!larger));
    let mut ok = true;
    for &k in keys {
        ok &= meter_op(|me, kb| {
            table::insert::<MapEntry>(&mut h, &m, Value::Int(k), Value::Int(k), kb, me, None)
                .is_ok()
        });
    }
    LARGER_INDEX_OFF.with(|c| c.set(old));
    (h, m, ok)
}

fn finish(mut h: Heap, m: Handle) {
    h.release(m);
}

/// The rule at its boundary. 31 dense keys, then `top`, then key 31, whose insertion grows the table to 64 slots: the
/// former rule's exponent is `b = idx_bits(64) = 7` (`P(7) = 159` positions), the larger one `8` (`P(8) = 287`).
/// `top` = 158 (in `[0, P(7))`): direct at 7 by the former rule, the larger index not used; 159 (`P(7)`, edge) and 286 (`P(8) − 1`):
/// direct at 8 through the larger index; 287 (`P(8)`) and −1: the hash mode at 7. Every state checked (`Table::check` with the
/// direct-mode invariants, exact accounting), every key found, and the same insertion order as without the larger index.
#[test]
fn larger_direct_index_entry_rule_at_its_boundary() {
    let _multi_heap = crate::rheap::NoCoverageCheck::new(); // several heaps on this thread, one after another
    assert_eq!(
        (idx_bits(64), idx_positions(7), idx_positions(8)),
        (7, 159, 287)
    );
    for (top, direct, bits, used) in [
        (158i64, true, 7u8, false),
        (159, true, 8, true),
        (286, true, 8, true),
        (287, false, 7, false),
        (-1, false, 7, false),
    ] {
        let keys: Vec<i64> = (0..31).chain([top, 31]).collect();
        LARGER_INDEX_GROWTHS.with(|c| c.set(0));
        let (h, m, ok) = build(&keys, true, u64::MAX);
        assert!(ok);
        let t = table::body::<MapEntry>(&h, &m).unwrap();
        t.check(&h).unwrap();
        assert!(h.accounting_holds());
        assert_eq!(
            (
                t.cap(),
                t.direct(),
                t.index_bits(),
                LARGER_INDEX_GROWTHS.with(|c| c.get()) > 0
            ),
            (64, direct, bits, used),
            "top {top}"
        );
        let order = |h: &Heap, m: &Handle| {
            let t = table::body::<MapEntry>(h, m).unwrap();
            let mut v = Vec::new();
            let mut p = 0;
            while let Some(q) = t.next_live(p) {
                v.push(format!("{:?}", t.entry(q).unwrap().key));
                p = q + 1;
            }
            v
        };
        let order_larger = order(&h, &m);
        let mut h = h;
        for &k in &keys {
            let got = meter_op(|me, kb| table::get(&mut h, &m, &Value::Int(k), kb, me).unwrap());
            assert_eq!(
                got.map(|v| format!("{v:?}")),
                Some(format!("Int({k})")),
                "top {top}: get {k}"
            );
        }
        finish(h, m);
        // The former rule (built after the first heap is gone: one heap at a time).
        let (h2, m2, ok2) = build(&keys, false, u64::MAX);
        assert!(ok2);
        let t2 = table::body::<MapEntry>(&h2, &m2).unwrap();
        assert_eq!(t2.index_bits(), 7, "top {top}: the former rule's exponent");
        assert_eq!(order(&h2, &m2), order_larger, "top {top}: insertion order");
        finish(h2, m2);
    }
}

/// The fallback: under every byte limit around the growth's admission, the larger index never refuses an insertion that the former
/// rule admits; where the larger index does not fit, the table is exactly the former rule's (same exponent, mode and
/// retained bytes); where it fits, the table is direct at the larger exponent and retains exactly `idx_bytes(8) −
/// idx_bytes(7)` more bytes.
#[test]
fn larger_direct_index_falls_back_to_the_former_index_when_the_larger_one_is_refused() {
    let _multi_heap = crate::rheap::NoCoverageCheck::new(); // several heaps on this thread, one after another
    let keys: Vec<i64> = (0..31).chain([200, 31]).collect();
    let (h, m, _) = build(&keys, false, u64::MAX);
    let need = h.bytes();
    finish(h, m);
    let (mut larger, mut former) = (0, 0);
    let lo = need.saturating_sub(4096);
    for max in (lo..=need + 4096).step_by(8) {
        let (ha, ma, oka) = build(&keys, true, max);
        let (hb, mb, okb) = build(&keys, false, max);
        assert!(
            oka || !okb,
            "the larger index refused where the former rule admits (max {max})"
        );
        if okb {
            let (ta, tb) = (
                table::body::<MapEntry>(&ha, &ma).unwrap(),
                table::body::<MapEntry>(&hb, &mb).unwrap(),
            );
            ta.check(&ha).unwrap();
            assert!(ha.accounting_holds());
            if ta.index_bits() == tb.index_bits() {
                assert_eq!(
                    (ta.direct(), ha.bytes()),
                    (tb.direct(), hb.bytes()),
                    "max {max}"
                );
                former += 1;
            } else {
                assert_eq!(
                    (ta.index_bits(), tb.index_bits(), ta.direct()),
                    (8, 7, true),
                    "max {max}"
                );
                assert_eq!(
                    ha.bytes() - hb.bytes(),
                    idx_bytes(8) - idx_bytes(7),
                    "max {max}"
                );
                larger += 1;
            }
        }
        finish(ha, ma);
        finish(hb, mb);
    }
    assert!(
        larger > 0 && former > 0,
        "both sides of the boundary: {larger} {former}"
    );
}

/// The bound: the larger index is under twice the bytes of the index it replaces, at every exponent the rule can choose.
#[test]
fn larger_direct_index_retains_less_than_twice_the_index_bytes() {
    for b in 5..MAX_DBITS {
        assert!(idx_bytes(b + 1) < 2 * idx_bytes(b), "b {b}");
        assert!(idx_bytes(b + 1) > idx_bytes(b), "b {b}");
    }
    // Below 5 the next index is more than twice as large, which is why the rule is not used there.
    assert!(idx_bytes(2) > 2 * idx_bytes(1));
}

/// The exponent floor: below exponent 5 the larger index is never used (the next index would be more than twice as
/// large). Keys `0, 1, 2, 40`, then `3`: the fifth key grows the table from 4 to 8 slots, whose index exponent is
/// `idx_bits(8) = 4`; every live key is below `P(5) = 63` and key 40 is not below `P(4) = 31`, so only the floor keeps
/// the rule out. The table keeps exponent 4 in hash mode, the counter stays 0, and every key is found.
#[test]
fn larger_direct_index_is_never_used_below_exponent_5() {
    assert_eq!(
        (idx_bits(8), idx_positions(4), idx_positions(5)),
        (4, 31, 63)
    );
    let keys = [0i64, 1, 2, 40, 3];
    LARGER_INDEX_GROWTHS.with(|c| c.set(0));
    let (mut h, m, ok) = build(&keys, true, u64::MAX);
    assert!(ok);
    let t = table::body::<MapEntry>(&h, &m).unwrap();
    t.check(&h).unwrap();
    assert_eq!(
        (
            t.cap(),
            t.index_bits(),
            t.direct(),
            LARGER_INDEX_GROWTHS.with(|c| c.get())
        ),
        (8, 4, false, 0)
    );
    for &k in &keys {
        let got = meter_op(|me, kb| table::get(&mut h, &m, &Value::Int(k), kb, me).unwrap());
        assert_eq!(got.map(|v| format!("{v:?}")), Some(format!("Int({k})")));
    }
    finish(h, m);
}

/// The plan rule: only an unclipped growth (`Plan::Grow`) may take the larger index; a clipped growth
/// (`Plan::GrowClipped`, whose rebuild is charged explicitly and not sized for the rule's pass), and every plan that
/// does not grow, never do.
#[test]
fn larger_direct_index_is_taken_by_an_unclipped_growth_only() {
    use super::table::{larger_index_plan, Plan};
    for c in [4u64, 64, 1 << 20, crate::rheap::MAX_ELEMENTS] {
        assert!(larger_index_plan(Plan::Grow(c)), "Grow({c})");
        assert!(!larger_index_plan(Plan::GrowClipped(c)), "GrowClipped({c})");
    }
    for p in [
        Plan::None,
        Plan::Compact,
        Plan::FallbackCompact,
        Plan::Refuse,
    ] {
        assert!(!larger_index_plan(p), "{p:?}");
    }
}

/// Why the clipped case is structural, not a byte-limit case: a growth target is never below `cap + max(⌈cap/4⌉, 4)`
/// (the clipped threshold of the insertion plan) unless that threshold is above the element limit; heap headroom only
/// selects among the candidates or refuses (`None`: compaction or a byte refusal). Swept over every capacity up to
/// 4,096 and, for each, the headroom of every candidate exactly and minus one byte. At the smallest capacity whose
/// threshold passes the element limit, the index exponent is already above `MAX_DBITS`, so the larger-index rule
/// (exponents `5..MAX_DBITS`) could not apply to a clipped growth even without the plan restriction.
#[test]
fn a_clipped_growth_is_never_caused_by_the_byte_limit_and_never_has_a_direct_exponent() {
    use crate::rheap::{growth_target, MAX_ELEMENTS};
    let threshold = |cap: u64| cap + cap.div_ceil(4).max(4);
    let e = table::slot_bytes::<MapEntry>();
    let mut refusals = 0u32;
    for cap in 0..=4096u64 {
        let need = cap + 1;
        let mut rooms = vec![0, u64::MAX];
        for c in [cap * 2, (cap * 3).div_ceil(2), threshold(cap)] {
            let c = c.max(threshold(cap)).min(MAX_ELEMENTS).max(need);
            rooms.extend([c * e, c * e - 1]);
        }
        for room in rooms {
            match growth_target(cap, need, e, room) {
                Some(c) => assert!(c >= threshold(cap), "cap {cap} room {room}: {c}"),
                None => refusals += 1,
            }
        }
    }
    assert!(
        refusals > 0,
        "the sweep reaches headroom that fits no candidate"
    );
    // The smallest capacity with a clipped threshold, found exactly.
    let (mut lo, mut hi) = (0u64, MAX_ELEMENTS);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if threshold(mid) > MAX_ELEMENTS {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    assert!(threshold(lo) > MAX_ELEMENTS && threshold(lo - 1) <= MAX_ELEMENTS);
    assert!(
        idx_bits(lo + 1) > MAX_DBITS,
        "cap {lo}: exponent {}",
        idx_bits(lo + 1)
    );
    // Clipped targets: `max(MAX_ELEMENTS, need)` for `need ≤ MAX_ELEMENTS`.
    assert_eq!(growth_target(lo, lo + 1, e, u64::MAX), Some(MAX_ELEMENTS));
}

/// The exact byte boundary of the larger index on an unclipped growth (the growth of the boundary fixture to 64
/// slots, `Plan::Grow(64)`). `B7` is the smallest heap-byte limit at which the former rule installs exponent 7 at
/// that growth, `B8` the smallest at which the larger index (exponent 8) is installed: both are admitted against the
/// same headroom, so `B8 − B7 = idx_bytes(8) − idx_bytes(7)` exactly. At `B8 − 1` every insertion is still admitted and
/// the table is exactly the former rule's (exponent 7, hash mode: key 200 is above `P(7)`, the same retained bytes and
/// objects as the build with the rule off); at `B8` and `B8 + 1` it is direct at 8 and retains exactly
/// `idx_bytes(8) − idx_bytes(7)` more bytes. Every state checked.
#[test]
fn larger_direct_index_byte_boundary_is_exact_on_an_unclipped_growth() {
    let _multi_heap = crate::rheap::NoCoverageCheck::new(); // several heaps on this thread, one after another
    let keys: Vec<i64> = (0..31).chain([200, 31]).collect();
    let state = |larger: bool, max: u64| {
        let (h, m, ok) = build(&keys, larger, max);
        let t = table::body::<MapEntry>(&h, &m).unwrap();
        t.check(&h).unwrap();
        assert!(h.accounting_holds());
        let r = (ok, t.index_bits(), t.direct(), h.bytes(), h.live());
        finish(h, m);
        r
    };
    // The plan of the growth (unlimited bytes).
    super::tests::count(|c| c.plans.clear());
    let (h, m, ok) = build(&keys, false, u64::MAX);
    assert!(ok);
    let need = h.bytes();
    finish(h, m);
    let plans = {
        let mut v = Vec::new();
        super::tests::count(|c| v = std::mem::take(&mut c.plans));
        v
    };
    assert!(plans.contains(&super::table::Plan::Grow(64)), "{plans:?}");
    assert!(!plans
        .iter()
        .any(|p| matches!(p, super::table::Plan::GrowClipped(_))));
    // The smallest limit at which `bits(max)` reaches `want`, by bisection over `[lo, hi]` (monotone in the limit).
    let first = |larger: bool, want: u8, lo: u64, hi: u64| {
        let (mut lo, mut hi) = (lo, hi);
        assert!(state(larger, lo).1 < want && state(larger, hi).1 == want);
        while lo + 1 < hi {
            let mid = lo + (hi - lo) / 2;
            if state(larger, mid).1 >= want {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        hi
    };
    let top = need + 4 * idx_bytes(8);
    let b7 = first(false, 7, need / 2, top);
    let b8 = first(true, 8, b7, top);
    assert_eq!(b8 - b7, idx_bytes(8) - idx_bytes(7), "B7 {b7} B8 {b8}");
    let below = state(true, b8 - 1);
    let former = state(false, b8 - 1);
    assert_eq!(
        (below.0, below.1, below.2),
        (true, 7, false),
        "B8 − 1 = {}",
        b8 - 1
    );
    assert_eq!(below, former, "B8 − 1: the former rule's table");
    for max in [b8, b8 + 1] {
        let (at, off) = (state(true, max), state(false, max));
        assert_eq!((at.0, at.1, at.2), (true, 8, true), "max {max}");
        assert_eq!(at.3 - off.3, idx_bytes(8) - idx_bytes(7), "max {max}");
        assert_eq!(at.4, off.4, "max {max}: objects");
    }
}
