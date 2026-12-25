//! `Map` and `Set`: dense insertion-ordered slots plus a balanced (AVL) index over the canonical key order, in one
//! body. Slot `i` holds entry `i` and its index node; a removed entry leaves a hole (owning nothing) until compaction.
//! The body lives in a one-element vector inside the object (`HObj::Map` / `HObj::Set`), so the object stays 40 bytes.
//!
//! **Invariants.** `entries.len() == nodes.len() == len ≤ cap` (`cap` = the admitted capacity of both buffers); a slot
//! is live iff its node height is ≥ 1, and a hole owns nothing; the tree from `root` holds exactly the live slots in
//! strictly increasing key order and is AVL-balanced; every maximal hole run `[s, e]` carries its length in the `aux`
//! of both ends; there is no trailing hole; `holes ≤ live + K0` after every operation; `cap ≤ max(16, 4·live + 4)`
//! except after a refused shrink, for a set under construction, and for a clone (`cap = len`); the generation only
//! increases.
//!
//! **Insertion order** is the order of the live slots. Replacement keeps the slot and the stored key; removal makes a
//! hole; reinsertion appends; compaction, growth and shrink move live slots in ascending order.
//!
//! **Operations follow plan → charge → admit → allocate → commit.** Every refusal (step budget, key work, length bound,
//! object or byte limit, allocator) happens before any change; the commit cannot fail. Maintenance (compaction, growth,
//! shrink) relabels slots but preserves the tree's shape, so an insertion replays its recorded path from the new root
//! without comparing keys. The structural generation advances exactly once per successful structural operation (new
//! key, removal of a present key, `clear` of a non-empty collection), never for maintenance on its own.

use std::cmp::Ordering;

use super::keys::{avl_height_bound, cmp, prewalk, KeyBudget};
use super::{next_gen, CollError, Meter};
use crate::rheap::{
    growth_target, AccountedBuf, ByteAdmission, CapacityToken, Handle, Heap as RHeap, Reservation,
    MAX_ELEMENTS,
};
use crate::value::{HObj, Value};

type Heap = RHeap<HObj>;

pub(crate) const NIL: u32 = u32::MAX;
/// Compaction slack: `holes ≤ live + K0`.
pub(crate) const K0: u64 = 8;
const PATH: usize = 48;

/// One index node: children, scratch (`aux`: the run length on hole-run ends; a relabel target during maintenance)
/// and the subtree height (0 marks a hole).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Node {
    left: u32,
    right: u32,
    aux: u32,
    height: u8,
}

const HOLE: Node = Node {
    left: NIL,
    right: NIL,
    aux: 0,
    height: 0,
};

/// A `Map` slot.
#[derive(Debug)]
pub(crate) struct MapEntry {
    pub(crate) key: Value,
    pub(crate) value: Value,
}

/// The slot type of a table.
pub(crate) trait Entry: Sized + std::fmt::Debug {
    fn key(&self) -> &Value;
    /// The value of a map entry (`None` for a set).
    fn value(&self) -> Option<&Value>;
    fn hole() -> Self;
    /// Gives every owned value to `f`, key first.
    fn into_values(self, f: &mut dyn FnMut(Value));
}

impl Entry for MapEntry {
    fn key(&self) -> &Value {
        &self.key
    }
    fn value(&self) -> Option<&Value> {
        Some(&self.value)
    }
    fn hole() -> Self {
        MapEntry {
            key: Value::Unit,
            value: Value::Unit,
        }
    }
    fn into_values(self, f: &mut dyn FnMut(Value)) {
        f(self.key);
        f(self.value);
    }
}

impl Entry for Value {
    fn key(&self) -> &Value {
        self
    }
    fn value(&self) -> Option<&Value> {
        None
    }
    fn hole() -> Self {
        Value::Unit
    }
    fn into_values(self, f: &mut dyn FnMut(Value)) {
        f(self);
    }
}

/// The body of a `Map` or `Set`.
#[derive(Debug)]
pub(crate) struct Table<E> {
    entries: AccountedBuf<E>,
    nodes: AccountedBuf<Node>,
    root: u32,
    holes: u32,
    gen: u64,
}

/// Bytes charged per admitted slot (entry plus node).
pub(crate) fn slot_bytes<E>() -> u64 {
    (std::mem::size_of::<E>() + std::mem::size_of::<Node>()) as u64
}

impl<E: Entry> Table<E> {
    fn empty() -> Self {
        Table {
            entries: AccountedBuf::new(),
            nodes: AccountedBuf::new(),
            root: NIL,
            holes: 0,
            gen: 0,
        }
    }

    /// The stored charge: the body header plus both accounted buffers.
    pub(crate) fn charge(&self) -> u64 {
        (std::mem::size_of::<Self>() as u64)
            .saturating_add(self.entries.charge())
            .saturating_add(self.nodes.charge())
    }

    pub(crate) fn len(&self) -> u64 {
        self.entries.len() as u64
    }
    pub(crate) fn live(&self) -> u64 {
        self.len() - u64::from(self.holes)
    }
    pub(crate) fn cap(&self) -> u64 {
        u64::from(self.entries.admitted())
    }
    pub(crate) fn generation(&self) -> u64 {
        self.gen
    }
    pub(crate) fn holes(&self) -> u64 {
        u64::from(self.holes)
    }

    fn node(&self, i: u32) -> &Node {
        &self.nodes.as_slice()[i as usize]
    }
    fn ht(&self, i: u32) -> u8 {
        if i == NIL {
            0
        } else {
            self.node(i).height
        }
    }
    fn is_hole(&self, i: usize) -> bool {
        self.nodes.as_slice()[i].height == 0
    }

    /// Consumes the body, giving every owned value to `f` (destruction).
    pub(crate) fn into_values(self, f: &mut dyn FnMut(Value)) {
        let nodes = self.nodes.into_items();
        for (e, n) in self.entries.into_items().into_iter().zip(nodes) {
            if n.height > 0 {
                e.into_values(f);
            }
        }
    }

    /// The slot of the next live entry at or after `pos`, jumping a whole hole run in one step (bounded work per
    /// step however often the table is re-iterated).
    pub(crate) fn next_live(&self, pos: u64) -> Option<u64> {
        let mut p = pos;
        if p < self.len() && self.is_hole(p as usize) {
            p += u64::from(self.node(p as u32).aux);
            #[cfg(all(test, not(pura_bench)))]
            super::tests::count(|c| c.run_jumps += 1);
        }
        (p < self.len()).then_some(p)
    }

    pub(crate) fn entry(&self, slot: u64) -> Option<&E> {
        self.entries.get(slot as usize)
    }

    // ---- AVL ----------------------------------------------------------------------------------------------------

    fn n_mut(&mut self, i: u32) -> &mut Node {
        &mut self.nodes.as_mut_slice()[i as usize]
    }
    fn update(&mut self, x: u32) {
        let h = 1 + self.ht(self.node(x).left).max(self.ht(self.node(x).right));
        self.n_mut(x).height = h;
    }
    fn rot_right(&mut self, y: u32) -> u32 {
        let x = self.node(y).left;
        let t = self.node(x).right;
        self.n_mut(y).left = t;
        self.n_mut(x).right = y;
        self.update(y);
        self.update(x);
        #[cfg(all(test, not(pura_bench)))]
        super::tests::count(|c| c.rotations += 1);
        x
    }
    fn rot_left(&mut self, x: u32) -> u32 {
        let y = self.node(x).right;
        let t = self.node(y).left;
        self.n_mut(x).right = t;
        self.n_mut(y).left = x;
        self.update(x);
        self.update(y);
        #[cfg(all(test, not(pura_bench)))]
        super::tests::count(|c| c.rotations += 1);
        y
    }
    fn rebalance(&mut self, x: u32) -> u32 {
        self.update(x);
        let (l, r) = (self.node(x).left, self.node(x).right);
        let bf = i32::from(self.ht(l)) - i32::from(self.ht(r));
        if bf > 1 {
            if self.ht(self.node(l).left) < self.ht(self.node(l).right) {
                let nl = self.rot_left(l);
                self.n_mut(x).left = nl;
            }
            self.rot_right(x)
        } else if bf < -1 {
            if self.ht(self.node(r).right) < self.ht(self.node(r).left) {
                let nr = self.rot_right(r);
                self.n_mut(x).right = nr;
            }
            self.rot_left(x)
        } else {
            x
        }
    }
    fn set_child(&mut self, parent: Option<(u32, bool)>, c: u32) {
        match parent {
            None => self.root = c,
            Some((p, false)) => self.n_mut(p).left = c,
            Some((p, true)) => self.n_mut(p).right = c,
        }
    }
    /// Rebalances the path `idx[0..m]` bottom-up (`dir[j]`: the direction from `idx[j]` to `idx[j+1]`).
    /// Stops as soon as a subtree keeps its root and its height: nothing above it can change.
    fn retrace(&mut self, path: &Path, m: usize) {
        for j in (0..m).rev() {
            let x = path.idx[j];
            let before = self.node(x).height;
            let sub = self.rebalance(x);
            let parent = (j > 0).then(|| (path.idx[j - 1], path.dir[j - 1]));
            self.set_child(parent, sub);
            if sub == x && self.node(x).height == before {
                return;
            }
        }
    }

    // ---- maintenance ----------------------------------------------------------------------------------------------

    /// Pass A: numbers the live slots in ascending order into `aux`; returns the count.
    fn number_live(&mut self) -> u32 {
        let (len, mut w, mut p) = (self.entries.len(), 0u32, 0usize);
        while p < len {
            if self.is_hole(p) {
                p += self.node(p as u32).aux as usize;
                continue;
            }
            self.n_mut(p as u32).aux = w;
            w += 1;
            p += 1;
        }
        w
    }

    /// In-place compaction: allocation-free, cannot fail, stable, shape-preserving relabeling.
    fn compact(&mut self) {
        #[cfg(all(test, not(pura_bench)))]
        super::tests::count(|c| c.compactions += 1);
        let live = self.number_live() as usize;
        let len = self.entries.len();
        let mut p = 0usize;
        while p < len {
            if self.is_hole(p) {
                p += self.node(p as u32).aux as usize;
                continue;
            }
            let n = *self.node(p as u32);
            let l = if n.left == NIL {
                NIL
            } else {
                self.node(n.left).aux
            };
            let r = if n.right == NIL {
                NIL
            } else {
                self.node(n.right).aux
            };
            let nn = self.n_mut(p as u32);
            nn.left = l;
            nn.right = r;
            p += 1;
        }
        if self.root != NIL {
            self.root = self.node(self.root).aux;
        }
        let mut p = 0usize;
        while p < len {
            if self.is_hole(p) {
                p += self.node(p as u32).aux as usize;
                continue;
            }
            let w = self.node(p as u32).aux as usize;
            if w != p {
                self.entries.as_mut_slice().swap(w, p);
                let n = *self.node(p as u32);
                self.nodes.as_mut_slice()[w] = n;
            }
            p += 1;
        }
        self.entries.truncate(live);
        self.nodes.truncate(live);
        self.holes = 0;
    }

    /// Moves the live slots, in ascending order and relabeled, into the new (empty, admitted) buffers and installs
    /// them; returns the old buffers, which then own nothing. Shape-preserving; no allocation beyond the new buffers'
    /// reserved capacity; cannot fail.
    fn rebuild_into(
        &mut self,
        mut ne: AccountedBuf<E>,
        mut nn: AccountedBuf<Node>,
        tok: &CapacityToken,
    ) -> (AccountedBuf<E>, AccountedBuf<Node>) {
        #[cfg(all(test, not(pura_bench)))]
        super::tests::count(|c| c.rebuilds += 1);
        self.number_live();
        let len = self.entries.len();
        let mut p = 0usize;
        while p < len {
            if self.is_hole(p) {
                p += self.node(p as u32).aux as usize;
                continue;
            }
            let n = *self.node(p as u32);
            let l = if n.left == NIL {
                NIL
            } else {
                self.node(n.left).aux
            };
            let r = if n.right == NIL {
                NIL
            } else {
                self.node(n.right).aux
            };
            let e = std::mem::replace(&mut self.entries.as_mut_slice()[p], E::hole());
            assert!(
                ne.push_within(e).is_ok(),
                "new storage holds every live slot"
            );
            assert!(
                nn.push_within(Node {
                    left: l,
                    right: r,
                    aux: 0,
                    height: n.height,
                })
                .is_ok(),
                "new storage holds every live slot"
            );
            p += 1;
        }
        if self.root != NIL {
            self.root = self.node(self.root).aux;
        }
        self.holes = 0;
        let old_e = self.entries.replace(ne, tok);
        let old_n = self.nodes.replace(nn, tok);
        (old_e, old_n)
    }

    /// Recomputes the recorded path after a relabeling, following the recorded directions from the new root (no key
    /// comparison).
    fn replay(&self, path: &mut Path) {
        #[cfg(all(test, not(pura_bench)))]
        super::tests::count(|c| c.replays += 1);
        let mut x = self.root;
        for j in 0..path.m {
            path.idx[j] = x;
            x = if path.dir[j] {
                self.node(x).right
            } else {
                self.node(x).left
            };
        }
        debug_assert_eq!(x, NIL, "the replayed path ends where the new slot attaches");
    }

    /// Appends a new entry (key absent; `len < cap`) and links it at the end of `path`; rebalances.
    /// Both buffers are checked for room first, so a refusal (an integrity fault: the plan admitted the room) changes
    /// nothing and hands the entry back.
    fn append_linked(&mut self, e: E, path: &Path) -> Result<(), (CollError, E)> {
        let i = self.entries.len() as u32;
        let room = |len: usize, admitted: u32| len < admitted as usize;
        if !room(self.entries.len(), self.entries.admitted())
            || !room(self.nodes.len(), self.nodes.admitted())
        {
            return Err((CollError::Integrity, e));
        }
        self.entries
            .push_within(e)
            .map_err(|e| (CollError::Integrity, e))?;
        if self
            .nodes
            .push_within(Node {
                left: NIL,
                right: NIL,
                aux: 0,
                height: 1,
            })
            .is_err()
        {
            unreachable!("room checked above");
        }
        let parent = (path.m > 0).then(|| (path.idx[path.m - 1], path.dir[path.m - 1]));
        self.set_child(parent, i);
        self.retrace(path, path.m);
        Ok(())
    }

    /// Unlinks the live slot `idx[m−1]` (found by search), turns it into a hole, maintains run tags and trailing
    /// truncation; returns its entry.
    fn unlink(&mut self, path: &mut Path) -> E {
        let j = path.m - 1;
        let r = path.idx[j];
        let (l, rr) = (self.node(r).left, self.node(r).right);
        let parent = (j > 0).then(|| (path.idx[j - 1], path.dir[j - 1]));
        let mut m = j;
        if l == NIL || rr == NIL {
            let c = if l == NIL { rr } else { l };
            self.set_child(parent, c);
        } else {
            // Successor: leftmost slot of the right subtree, extending the path.
            path.dir[j] = true;
            let mut k = j + 1;
            let mut s = rr;
            path.idx[k] = s;
            while self.node(s).left != NIL {
                path.dir[k] = false;
                s = self.node(s).left;
                k += 1;
                path.idx[k] = s;
            }
            if s != rr {
                let sp = path.idx[k - 1];
                let sr = self.node(s).right;
                self.n_mut(sp).left = sr;
                self.n_mut(s).right = rr;
            }
            let rh = self.node(r).height;
            let sn = self.n_mut(s);
            sn.left = l;
            sn.height = rh;
            self.set_child(parent, s);
            path.idx[j] = s;
            m = k; // retrace from the successor's former parent (or `s` itself) upward
        }
        self.retrace(path, m);
        // Make the slot a hole.
        let e = std::mem::replace(&mut self.entries.as_mut_slice()[r as usize], E::hole());
        *self.n_mut(r) = HOLE;
        let r = r as usize;
        let len = self.entries.len();
        let a = if r > 0 && self.is_hole(r - 1) {
            self.node((r - 1) as u32).aux as usize
        } else {
            0
        };
        let b = if r + 1 < len && self.is_hole(r + 1) {
            self.node((r + 1) as u32).aux as usize
        } else {
            0
        };
        let run = (a + 1 + b) as u32;
        self.n_mut((r - a) as u32).aux = run;
        self.n_mut((r + b) as u32).aux = run;
        self.holes += 1;
        if r + b == len - 1 {
            // The run reaches the end: truncate it (no trailing hole).
            let start = r - a;
            self.entries.truncate(start);
            self.nodes.truncate(start);
            self.holes -= run;
        }
        e
    }

    /// Checks every invariant (tests).
    #[cfg(test)]
    pub(crate) fn check(&self, heap: &Heap) -> Result<(), String> {
        let len = self.entries.len();
        if self.nodes.len() != len
            || len as u64 > self.cap()
            || self.nodes.admitted() != self.entries.admitted()
        {
            return Err("I1".into());
        }
        let mut holes = 0u64;
        let mut p = 0usize;
        while p < len {
            if self.is_hole(p) {
                let run = self.node(p as u32).aux as usize;
                if run == 0 || p + run > len || self.node((p + run - 1) as u32).aux as usize != run
                {
                    return Err(format!("I5 run tag at {p}"));
                }
                for q in p..p + run {
                    if !self.is_hole(q) || !matches!(self.entries.as_slice()[q].key(), Value::Unit)
                    {
                        return Err(format!("I2 hole {q}"));
                    }
                }
                holes += run as u64;
                p += run;
            } else {
                p += 1;
            }
        }
        if holes != u64::from(self.holes) {
            return Err("holes count".into());
        }
        if len > 0 && self.is_hole(len - 1) {
            return Err("I6".into());
        }
        // In-order walk: count, order, balance.
        let mut stack = Vec::new();
        let mut x = self.root;
        let mut seen = 0u64;
        let mut prev: Option<u32> = None;
        loop {
            while x != NIL {
                stack.push(x);
                x = self.node(x).left;
            }
            let Some(y) = stack.pop() else { break };
            let n = self.node(y);
            if n.height == 0 {
                return Err("hole in tree".into());
            }
            let (hl, hr) = (self.ht(n.left), self.ht(n.right));
            if n.height != 1 + hl.max(hr) || hl.abs_diff(hr) > 1 {
                return Err(format!("I4 at {y}"));
            }
            if let Some(p) = prev {
                let mut kb = KeyBudget::new(u64::MAX);
                if cmp(
                    self.entries.as_slice()[p as usize].key(),
                    self.entries.as_slice()[y as usize].key(),
                    heap,
                    &mut kb,
                ) != Ok(Ordering::Less)
                {
                    return Err("I3 order".into());
                }
            }
            prev = Some(y);
            seen += 1;
            x = n.right;
        }
        if seen != self.live() {
            return Err("I3 count".into());
        }
        Ok(())
    }
}

/// A recorded search path: slots and directions (`true` = right), at most `PATH` levels.
pub(crate) struct Path {
    idx: [u32; PATH],
    dir: [bool; PATH],
    m: usize,
}

impl Path {
    fn new() -> Path {
        Path {
            idx: [NIL; PATH],
            dir: [false; PATH],
            m: 0,
        }
    }
}

/// What a search keeps of its way down: the whole path (mutations replay it) or only its depth (read-only lookups).
/// Both bound the depth by `PATH`, so a corrupted index fails closed instead of looping.
trait Trail {
    /// Visits slot `x` at the next level.
    fn visit(&mut self, x: u32) -> Result<(), CollError>;
    /// The search continues from the last visited slot to its right (`true`) or left child.
    fn turn(&mut self, right: bool);
    /// The last visited slot holds the key.
    fn hit(&mut self);
}

impl Trail for Path {
    #[inline(always)]
    fn visit(&mut self, x: u32) -> Result<(), CollError> {
        *self.idx.get_mut(self.m).ok_or(CollError::Integrity)? = x;
        Ok(())
    }
    #[inline(always)]
    fn turn(&mut self, right: bool) {
        self.dir[self.m] = right;
        self.m += 1;
    }
    #[inline(always)]
    fn hit(&mut self) {
        self.m += 1;
    }
}

/// The trail of a read-only lookup: its depth only.
struct Depth(usize);

impl Trail for Depth {
    #[inline(always)]
    fn visit(&mut self, _x: u32) -> Result<(), CollError> {
        if self.0 == PATH {
            return Err(CollError::Integrity);
        }
        self.0 += 1;
        Ok(())
    }
    #[inline(always)]
    fn turn(&mut self, _right: bool) {}
    #[inline(always)]
    fn hit(&mut self) {}
}

enum Found {
    Present(u32),
    Absent,
}

/// Searches `k`, charging each comparison to `kb`; records the path (present: it ends at the slot).
#[inline]
fn search<E: Entry, T: Trail>(
    t: &Table<E>,
    k: &Value,
    heap: &Heap,
    kb: &mut KeyBudget,
    path: &mut T,
) -> Result<Found, CollError> {
    // Scalar keys: the same comparisons, each charged one unit (and a string pair its shorter length) before it is
    // made, without the generic comparator's call and dispatch per level.
    match k {
        Value::Int(key) => {
            return search_scalar::<E, T, true>(t, path, kb, |e, _| match e {
                Value::Int(x) => Ok(key.cmp(x)),
                _ => Err(CollError::Integrity),
            })
        }
        Value::Obj(kh) => {
            if let HObj::Str(ks) = heap.get(kh).map_err(|_| CollError::Integrity)? {
                let ks: &[u8] = ks.as_bytes();
                return search_scalar::<E, T, false>(t, path, kb, |e, kb| match e {
                    Value::Obj(eh) => match heap.get(eh).map_err(|_| CollError::Integrity)? {
                        HObj::Str(es) => {
                            kb.charge(ks.len().min(es.len()) as u64)?;
                            Ok(ks.cmp(es.as_bytes()))
                        }
                        _ => Err(CollError::Integrity),
                    },
                    _ => Err(CollError::Integrity),
                });
            }
        }
        _ => {}
    }
    let mut x = t.root;
    while x != NIL {
        path.visit(x)?;
        #[cfg(all(test, not(pura_bench)))]
        super::tests::count(|c| c.comparisons += 1);
        // An index outside the storage is a corrupted table: fail closed (never index out of bounds).
        let e = t.entries.get(x as usize).ok_or(CollError::Integrity)?;
        let o = cmp(k, e.key(), heap, kb)?;
        let n = t.nodes.get(x as usize).ok_or(CollError::Integrity)?;
        match o {
            Ordering::Equal => {
                path.hit();
                return Ok(Found::Present(x));
            }
            Ordering::Less => {
                path.turn(false);
                x = n.left;
            }
            Ordering::Greater => {
                path.turn(true);
                x = n.right;
            }
        }
    }
    Ok(Found::Absent)
}

/// The search loop for scalar keys: `order(stored, kb)` compares the argument key with a stored key, charging any extra
/// units (a string pair's shorter length) before comparing. Each comparison is charged one unit before it is made,
/// exactly as the generic comparator charges. `SELECT` chooses the child without a branch (used for `Int` keys, whose
/// comparison needs no further load); with a branch, the next level's loads can start speculatively (used for
/// `String` keys, whose comparison loads the stored string). Measured both ways for both key kinds.
#[inline]
fn search_scalar<E: Entry, T: Trail, const SELECT: bool>(
    t: &Table<E>,
    path: &mut T,
    kb: &mut KeyBudget,
    mut order: impl FnMut(&Value, &mut KeyBudget) -> Result<Ordering, CollError>,
) -> Result<Found, CollError> {
    let (entries, nodes) = (t.entries.as_slice(), t.nodes.as_slice());
    let mut x = t.root;
    while x != NIL {
        path.visit(x)?;
        #[cfg(all(test, not(pura_bench)))]
        super::tests::count(|c| c.comparisons += 1);
        kb.charge(1)?;
        let e = entries.get(x as usize).ok_or(CollError::Integrity)?;
        let o = order(e.key(), kb)?;
        let n = nodes.get(x as usize).ok_or(CollError::Integrity)?;
        if SELECT {
            // Cheap comparison of cached data: the child is selected without a branch (no misprediction).
            if o == Ordering::Equal {
                path.hit();
                return Ok(Found::Present(x));
            }
            let right = o == Ordering::Greater;
            path.turn(right);
            x = if right { n.right } else { n.left };
        } else {
            // Comparison through further loads: a branch lets the next level's loads start speculatively.
            match o {
                Ordering::Equal => {
                    path.hit();
                    return Ok(Found::Present(x));
                }
                Ordering::Less => {
                    path.turn(false);
                    x = n.left;
                }
                Ordering::Greater => {
                    path.turn(true);
                    x = n.right;
                }
            }
        }
    }
    Ok(Found::Absent)
}

/// Test seam (corruption injection only): overwrites one index link of `h`'s table. `slot = None` sets the root.
#[cfg(test)]
pub(crate) fn corrupt_link_for_test<E: Kind>(
    heap: &mut Heap,
    h: &Handle,
    slot: Option<u32>,
    right: bool,
    to: u32,
) {
    let t = tbl_mut::<E>(heap, h).expect("table");
    match slot {
        None => t.root = to,
        Some(x) => {
            let n = &mut t.nodes.as_mut_slice()[x as usize];
            if right {
                n.right = to;
            } else {
                n.left = to;
            }
        }
    }
}

/// Test seam: the root slot and a node's children.
#[cfg(test)]
pub(crate) fn links_for_test<E: Kind>(heap: &Heap, h: &Handle, slot: Option<u32>) -> (u32, u32) {
    let t = tbl::<E>(heap, h).expect("table");
    match slot {
        None => (t.root, t.root),
        Some(x) => (t.node(x).left, t.node(x).right),
    }
}

/// Access to the body of a `Map` (`MapEntry`) or `Set` (`Value`) object.
pub(crate) trait Kind: Entry + 'static {
    /// Whether entries carry a value (Map) or not (Set).
    const IS_MAP: bool;
    /// The entry for a new key (`v` is `Value::Unit` for a set).
    fn from_kv(k: Value, v: Value) -> Self;
    fn body(p: &HObj) -> Option<&Table<Self>>;
    fn body_mut(p: &mut HObj) -> Option<&mut Table<Self>>;
    fn wrap(v: Vec<Table<Self>>) -> HObj;
    /// The body of a payload that was never published (handed back by a refused allocation).
    fn unwrap(p: HObj) -> Option<Vec<Table<Self>>>;
}

impl Kind for MapEntry {
    const IS_MAP: bool = true;
    fn from_kv(key: Value, value: Value) -> Self {
        MapEntry { key, value }
    }
    fn body(p: &HObj) -> Option<&Table<Self>> {
        match p {
            HObj::Map(v) => v.first(),
            _ => None,
        }
    }
    fn body_mut(p: &mut HObj) -> Option<&mut Table<Self>> {
        match p {
            HObj::Map(v) => v.first_mut(),
            _ => None,
        }
    }
    fn wrap(v: Vec<Table<Self>>) -> HObj {
        HObj::Map(v)
    }
    fn unwrap(p: HObj) -> Option<Vec<Table<Self>>> {
        match p {
            HObj::Map(v) => Some(v),
            _ => None,
        }
    }
}

impl Kind for Value {
    const IS_MAP: bool = false;
    fn from_kv(k: Value, _v: Value) -> Self {
        k
    }
    fn body(p: &HObj) -> Option<&Table<Self>> {
        match p {
            HObj::Set(v) => v.first(),
            _ => None,
        }
    }
    fn body_mut(p: &mut HObj) -> Option<&mut Table<Self>> {
        match p {
            HObj::Set(v) => v.first_mut(),
            _ => None,
        }
    }
    fn wrap(v: Vec<Table<Self>>) -> HObj {
        HObj::Set(v)
    }
    fn unwrap(p: HObj) -> Option<Vec<Table<Self>>> {
        match p {
            HObj::Set(v) => Some(v),
            _ => None,
        }
    }
}

fn tbl<'h, E: Kind>(heap: &'h Heap, h: &Handle) -> Result<&'h Table<E>, CollError> {
    E::body(heap.get(h)?).ok_or(CollError::Integrity)
}

fn tbl_mut<'h, E: Kind>(heap: &'h mut Heap, h: &Handle) -> Result<&'h mut Table<E>, CollError> {
    E::body_mut(heap.get_mut_shared(h)?).ok_or(CollError::Integrity)
}

/// The body of a new table with storage for `n` slots, admitted by `tok`.
pub(super) fn new_body<E: Entry>(n: u64, tok: &CapacityToken) -> Result<Vec<Table<E>>, CollError> {
    // The body header is physical storage charged to the object too: drawn from the same budget first.
    tok.draw(std::mem::size_of::<Table<E>>() as u64)
        .map_err(|_| CollError::Storage)?;
    let mut v: Vec<Table<E>> = Vec::new();
    v.try_reserve_exact(1).map_err(|_| CollError::Storage)?;
    let entries = AccountedBuf::try_with_capacity(n, tok).map_err(|_| CollError::Storage)?;
    let nodes = AccountedBuf::try_with_capacity(n, tok).map_err(|_| CollError::Storage)?;
    v.push(Table {
        entries,
        nodes,
        root: NIL,
        holes: 0,
        gen: 0,
    });
    Ok(v)
}

fn header<E>() -> u64 {
    std::mem::size_of::<Table<E>>() as u64
}

/// A new `Map` or `Set` with storage admitted and allocated for `n` entries. Atomic.
pub(crate) fn new<E: Kind>(
    heap: &mut Heap,
    n: u64,
    m: &mut Meter<'_>,
) -> Result<Handle, CollError> {
    if n > MAX_ELEMENTS {
        return Err(CollError::LengthExceeded);
    }
    m.units(n.saturating_mul(6).saturating_add(7))?;
    let bytes = n
        .checked_mul(slot_bytes::<E>())
        .and_then(|b| b.checked_add(header::<E>()))
        .ok_or(CollError::ByteLimit)?;
    let r = heap.reserve(bytes)?;
    match new_body::<E>(n, &heap.token_for_reservation(&r)) {
        Ok(body) => heap.alloc(r, E::wrap(body)).map_err(|(e, _)| e.into()),
        Err(e) => {
            heap.unreserve(r);
            Err(e)
        }
    }
}

/// Key work, search precharge and search for `k` in `h`.
fn find<E: Kind>(
    heap: &Heap,
    h: &Handle,
    k: &Value,
    kb: &mut KeyBudget,
    m: &mut Meter<'_>,
    path: &mut Path,
) -> Result<Found, CollError> {
    let t = tbl::<E>(heap, h)?;
    let hk = prewalk(k, heap, kb, m)?;
    m.units(avl_height_bound(t.live()).saturating_mul(hk.saturating_add(1)))?;
    path.m = 0;
    search(t, k, heap, kb, path)
}

/// The slot holding key `k` in `t`, or `None`: a read-only search whose comparisons the caller has already paid for
/// (at most `h(live)` comparisons of at most `H(k) + 1` units each).
pub(crate) fn find_slot<E: Entry>(
    t: &Table<E>,
    k: &Value,
    heap: &Heap,
) -> Result<Option<u32>, CollError> {
    let mut kb = KeyBudget::new(u64::MAX);
    match search(t, k, heap, &mut kb, &mut Depth(0))? {
        Found::Present(x) => Ok(Some(x)),
        Found::Absent => Ok(None),
    }
}

/// A read-only lookup: the table is resolved once and the search keeps no path. Charges exactly as [`find`].
#[inline]
fn lookup<'h, E: Kind>(
    heap: &'h Heap,
    h: &Handle,
    k: &Value,
    kb: &mut KeyBudget,
    m: &mut Meter<'_>,
) -> Result<(&'h Table<E>, Found), CollError> {
    let t = tbl::<E>(heap, h)?;
    let hk = prewalk(k, heap, kb, m)?;
    let bound = avl_height_bound(t.live());
    m.units(bound.saturating_mul(hk.saturating_add(1)))?;
    // `Int` key with room for every comparison a valid tree can need (`h(live)`, one unit each): the search runs
    // without per-level charges and its exact comparison count is charged after — that charge cannot fail, so the
    // refusal decision and the key work used are those of the per-level path. Otherwise the per-level path.
    if let Value::Int(key) = k {
        if kb.room() >= bound {
            let (found, compared) = search_int_bounded(t, *key, bound)?;
            kb.charge(compared)?;
            return Ok((t, found));
        }
    }
    Ok((t, search(t, k, heap, kb, &mut Depth(0))?))
}

/// A read-only search for an `Int` key in a valid tree: at most `bound` = `h(live)` levels (a deeper path is a
/// corrupted table: fail closed). Returns the outcome and the number of comparisons made.
#[inline]
fn search_int_bounded<E: Entry>(
    t: &Table<E>,
    key: i64,
    bound: u64,
) -> Result<(Found, u64), CollError> {
    let (entries, nodes) = (t.entries.as_slice(), t.nodes.as_slice());
    let mut x = t.root;
    let mut d = 0u64;
    while x != NIL {
        if d == bound {
            return Err(CollError::Integrity);
        }
        d += 1;
        #[cfg(all(test, not(pura_bench)))]
        super::tests::count(|c| c.comparisons += 1);
        let e = entries.get(x as usize).ok_or(CollError::Integrity)?;
        let Value::Int(stored) = e.key() else {
            return Err(CollError::Integrity);
        };
        let n = nodes.get(x as usize).ok_or(CollError::Integrity)?;
        // As the per-level path for `Int` keys: the child is selected without a branch (no misprediction).
        if key == *stored {
            return Ok((Found::Present(x), d));
        }
        x = if key > *stored { n.right } else { n.left };
    }
    Ok((Found::Absent, d))
}

/// Whether `k` is present.
pub(crate) fn contains<E: Kind>(
    heap: &Heap,
    h: &Handle,
    k: &Value,
    kb: &mut KeyBudget,
    m: &mut Meter<'_>,
) -> Result<bool, CollError> {
    Ok(matches!(
        lookup::<E>(heap, h, k, kb, m)?.1,
        Found::Present(_)
    ))
}

/// The slot of key `k` in a map body the caller has already resolved from its handle (one resolution per operation),
/// or `None`: the same pre-walk, charges and search as [`lookup`]. The outcome is flat (`Option<u32>`): a nested
/// outcome carrying a `Value` is moved through misaligned stack copies whose reloads fail store forwarding.
#[inline]
pub(crate) fn find_in(
    t: &Table<MapEntry>,
    heap: &Heap,
    k: &Value,
    kb: &mut KeyBudget,
    m: &mut Meter<'_>,
) -> Result<Option<u32>, CollError> {
    let hk = prewalk(k, heap, kb, m)?;
    let bound = avl_height_bound(t.live());
    m.units(bound.saturating_mul(hk.saturating_add(1)))?;
    let found = if let (Value::Int(key), true) = (k, kb.room() >= bound) {
        let (found, compared) = search_int_bounded(t, *key, bound)?;
        kb.charge(compared)?;
        found
    } else {
        search(t, k, heap, kb, &mut Depth(0))?
    };
    Ok(match found {
        Found::Present(r) => Some(r),
        Found::Absent => None,
    })
}

/// The value of the live map entry in slot `r` of a resolved body.
#[inline]
pub(crate) fn value_at(t: &Table<MapEntry>, r: u32) -> Result<&Value, CollError> {
    t.entries
        .get(r as usize)
        .and_then(|e| e.value())
        .ok_or(CollError::Integrity)
}

/// A new reference to the heap value in slot `r` of the map `h` (found by [`find_in`]).
pub(crate) fn dup_value(heap: &mut Heap, h: &Handle, r: usize) -> Result<Value, CollError> {
    dup_part::<MapEntry>(heap, h, r, true)
}

/// A new reference to the value of `k` in the map `h` (`None`: absent).
pub(crate) fn get(
    heap: &mut Heap,
    h: &Handle,
    k: &Value,
    kb: &mut KeyBudget,
    m: &mut Meter<'_>,
) -> Result<Option<Value>, CollError> {
    let (t, found) = lookup::<MapEntry>(heap, h, k, kb, m)?;
    let Found::Present(r) = found else {
        return Ok(None);
    };
    // An inline value is copied from the table already resolved; a heap value is duplicated through the heap.
    let inline = t
        .entries
        .get(r as usize)
        .and_then(|e| e.value())
        .ok_or(CollError::Integrity)?
        .inline_copy();
    match inline {
        Some(v) => Ok(Some(v)),
        None => dup_part::<MapEntry>(heap, h, r as usize, true).map(Some),
    }
}

/// The outcome of an insertion.
#[derive(Debug)]
pub(crate) enum Inserted {
    /// The key was new; the entry was appended.
    New,
    /// The key was present (Map: the value was replaced and the previous one is returned; Set: nothing changed).
    Present(Option<Value>),
}

/// The maintenance an insertion of a new key needs, decided before anything changes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Plan {
    None,
    Compact,
    Grow(u64),
    GrowClipped(u64),
    FallbackCompact,
    Refuse,
}

fn plan<E: Entry>(t: &Table<E>, room: u64) -> Plan {
    let (len, cap, holes) = (t.len(), t.cap(), t.holes());
    if len < cap {
        return Plan::None;
    }
    if holes >= cap.div_ceil(4).max(1) {
        return Plan::Compact;
    }
    match growth_target(cap, len + 1, slot_bytes::<E>(), room) {
        Some(c) if c < cap + cap.div_ceil(4).max(4) => Plan::GrowClipped(c),
        Some(c) => Plan::Grow(c),
        None if holes > 0 => Plan::FallbackCompact,
        None => Plan::Refuse,
    }
}

/// Inserts `k` (with `v` for a map; `Value::Unit` for a set), both owned by the caller and moved in. A new key is
/// appended (structural: the generation advances once). A present key keeps its slot and stored key: a map's value is
/// replaced and the previous value is returned to the caller (ownership transferred), and the argument key is
/// released after the commit; for a set nothing changes. If `result_bytes` is given, one object is reserved for the
/// caller's result before any change and returned with the outcome, sized for that outcome: `result_bytes` when a
/// value is returned (a present key), none when nothing is (a new key: an empty `None`).
///
/// On refusal the collection, the heap counts and all reference counts are unchanged, and `k`, `v` are handed back.
#[allow(clippy::type_complexity)]
pub(crate) fn insert<E: Kind>(
    heap: &mut Heap,
    h: &Handle,
    k: Value,
    v: Value,
    kb: &mut KeyBudget,
    m: &mut Meter<'_>,
    result_bytes: Option<u64>,
) -> Result<(Inserted, Option<Reservation>), (CollError, Value, Value)> {
    insert_with::<E>(heap, h, k, v, kb, m, result_bytes, true)
}

/// [`insert`], with `maintenance = false` for a construction entry (`CollExtend`): the entry runs against the
/// pre-admitted capacity, and an insertion that would need growth or compaction is an integrity fault, before any
/// effect (the construction protocol admits the whole literal at `CollNew`).
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub(crate) fn insert_with<E: Kind>(
    heap: &mut Heap,
    h: &Handle,
    k: Value,
    v: Value,
    kb: &mut KeyBudget,
    m: &mut Meter<'_>,
    result_bytes: Option<u64>,
    maintenance: bool,
) -> Result<(Inserted, Option<Reservation>), (CollError, Value, Value)> {
    macro_rules! fail {
        ($e:expr) => {
            return Err(($e, k, v))
        };
    }
    let mut path = Path::new();
    let found = match find::<E>(heap, h, &k, kb, m, &mut path) {
        Ok(f) => f,
        Err(e) => fail!(e),
    };
    let is_map = E::IS_MAP;
    if let Found::Present(r) = found {
        if let Err(e) = m.units(if is_map { 2 } else { 0 }) {
            fail!(e);
        }
        let res = match result_bytes.map(|b| heap.reserve(b)) {
            None => None,
            Some(Ok(r)) => Some(r),
            Some(Err(e)) => fail!(e.into()),
        };
        let old = if is_map {
            let t = match tbl_mut::<MapEntry>(heap, h) {
                Ok(t) => t,
                Err(e) => {
                    if let Some(res) = res {
                        heap.unreserve(res);
                    }
                    fail!(e)
                }
            };
            Some(std::mem::replace(
                &mut t.entries.as_mut_slice()[r as usize].value,
                v,
            ))
        } else {
            None
        };
        // The argument key is not stored: release it now that the collection is consistent.
        k.release(heap);
        return Ok((Inserted::Present(old), res));
    }
    // Absent: plan, charge, length bound, admit, allocate, commit.
    let (n, len) = match tbl::<E>(heap, h) {
        Ok(t) => (t.live(), t.len()),
        Err(e) => fail!(e),
    };
    // A new key's result is `None` (an object, no bytes): the growth plan keeps the whole headroom.
    let room = heap.headroom();
    let p = match tbl::<E>(heap, h) {
        Ok(t) => plan(t, room),
        Err(e) => fail!(e),
    };
    #[cfg(all(test, not(pura_bench)))]
    super::tests::count(|c| c.plans.push(p));
    if !maintenance && !matches!(p, Plan::None) {
        fail!(CollError::Integrity);
    }
    let mut units = 2 * avl_height_bound(n + 1) + 73;
    match p {
        Plan::FallbackCompact => units += 4 * len,
        Plan::GrowClipped(_) => units += 4 * len + 4,
        _ => {}
    }
    if let Err(e) = m.units(units) {
        fail!(e);
    }
    if n >= MAX_ELEMENTS {
        fail!(CollError::LengthExceeded);
    }
    let res = match result_bytes.map(|_| heap.reserve(0)) {
        None => None,
        Some(Ok(r)) => Some(r),
        Some(Err(e)) => fail!(e.into()),
    };
    let rollback_res = |heap: &mut Heap, res: Option<Reservation>| {
        if let Some(res) = res {
            heap.unreserve(res);
        }
    };
    let (adm, bufs): (ByteAdmission, Option<(AccountedBuf<E>, AccountedBuf<Node>)>) = match p {
        Plan::Refuse => {
            rollback_res(heap, res);
            fail!(CollError::ByteLimit)
        }
        Plan::Grow(c) | Plan::GrowClipped(c) => {
            let bytes = c.saturating_mul(slot_bytes::<E>());
            let adm = match heap.admit_bytes(bytes) {
                Ok(a) => a,
                Err(e) => {
                    rollback_res(heap, res);
                    fail!(e.into())
                }
            };
            let tok = heap.token_for(&adm);
            let ne = alloc_buf::<E>(c, &tok, heap, 0);
            let nn = match &ne {
                Ok(_) => alloc_buf::<Node>(c, &tok, heap, 1),
                Err(()) => Err(()),
            };
            match (ne, nn) {
                (Ok(ne), Ok(nn)) => (adm, Some((ne, nn))),
                (ne, _) => {
                    // Drop whatever was obtained; cancel the admission and the reservation, in reverse order.
                    drop(ne);
                    heap.cancel(adm);
                    rollback_res(heap, res);
                    fail!(CollError::Storage)
                }
            }
        }
        _ => match heap.admit_bytes(0) {
            Ok(a) => (a, None),
            Err(e) => {
                rollback_res(heap, res);
                fail!(e.into())
            }
        },
    };
    let entry_holder = std::cell::Cell::new(Some((k, v)));
    let out = heap.install(h, adm, |payload, tok| -> Result<_, CollError> {
        let t = E::body_mut(payload).ok_or(CollError::Integrity)?;
        let g = next_gen(t.gen)?;
        let old = match (p, bufs) {
            (Plan::None, _) => None,
            (Plan::Compact | Plan::FallbackCompact, _) => {
                t.compact();
                t.replay(&mut path);
                None
            }
            (_, Some((ne, nn))) => {
                let old = t.rebuild_into(ne, nn, tok);
                t.replay(&mut path);
                Some(old)
            }
            _ => return Err(CollError::Integrity),
        };
        let (k, v) = entry_holder.take().expect("entry moved once");
        if let Err((e, back)) = t.append_linked(E::from_kv(k, v), &path) {
            entry_holder.set(Some(split(back)));
            return Err(e);
        }
        t.gen = g;
        Ok(old)
    });
    let err = match out {
        Ok(Ok(old)) => {
            drop(old); // the old buffers own nothing
            return Ok((Inserted::New, res));
        }
        Ok(Err(e)) => e,
        Err((e, _)) => e.into(), // the old buffers own nothing; the entry (if appended) is in the latched table
    };
    let (k, v) = entry_holder.take().unwrap_or((Value::Unit, Value::Unit));
    if let Some(res) = res {
        heap.unreserve(res);
    }
    Err((err, k, v))
}

/// Allocates a new empty buffer of `c` elements under an admission (test seam: refusal at a chosen stage).
fn alloc_buf<T>(
    c: u64,
    tok: &CapacityToken,
    _heap: &Heap,
    stage: u8,
) -> Result<AccountedBuf<T>, ()> {
    #[cfg(test)]
    if super::tests::refuse_stage(stage) {
        return Err(());
    }
    let _ = stage;
    AccountedBuf::try_with_capacity(c, tok)
}

/// Index write `m[k] = v` on a map: inserts a new key, or replaces the value of a present one and releases the
/// previous value after the map is consistent. On refusal `k`, `v` are handed back.
pub(crate) fn set(
    heap: &mut Heap,
    h: &Handle,
    k: Value,
    v: Value,
    kb: &mut KeyBudget,
    m: &mut Meter<'_>,
) -> Result<(), (CollError, Value, Value)> {
    if let (Inserted::Present(Some(old)), _) = insert::<MapEntry>(heap, h, k, v, kb, m, None)? {
        old.release(heap);
    }
    Ok(())
}

/// Removes `k`. A map transfers the removed value to the caller (`Some`); a set reports presence (`Some(Unit)`).
/// The stored key is released after the table is consistent; then in-place compaction if `holes > live + K0`, and an
/// advisory shrink (refusal is not an error). A removal of an absent key changes nothing. If `result_bytes` is given,
/// one object is reserved for the caller's result before any change, sized for the outcome (`result_bytes` for a
/// returned value, none for an absent key).
pub(crate) fn remove<E: Kind>(
    heap: &mut Heap,
    h: &Handle,
    k: &Value,
    kb: &mut KeyBudget,
    m: &mut Meter<'_>,
    result_bytes: Option<u64>,
) -> Result<(Option<Value>, Option<Reservation>), CollError> {
    let mut path = Path::new();
    let found = find::<E>(heap, h, k, kb, m, &mut path)?;
    let Found::Present(_) = found else {
        // An absent key's result is `None`: only the object, no bytes.
        let res = match result_bytes {
            Some(_) => Some(heap.reserve(0)?),
            None => None,
        };
        return Ok((None, res));
    };
    let n = tbl::<E>(heap, h)?.live();
    m.units(4 * avl_height_bound(n) + 48)?;
    let res = match result_bytes {
        Some(b) => Some(heap.reserve(b)?),
        None => None,
    };
    let t = match tbl_mut::<E>(heap, h).and_then(|t| next_gen(t.gen).map(|g| (t, g))) {
        Ok(x) => x,
        Err(e) => {
            if let Some(res) = res {
                heap.unreserve(res);
            }
            return Err(e);
        }
    };
    let (t, g) = t;
    let e = t.unlink(&mut path);
    t.gen = g;
    if t.holes() > t.live() + K0 {
        t.compact();
    }
    let mut key = None;
    let mut out = None;
    let mut f = |x: Value| {
        if key.is_none() {
            key = Some(x);
        } else {
            out = Some(x);
        }
    };
    e.into_values(&mut f);
    shrink_table::<E>(heap, h);
    if let Some(key) = key {
        key.release(heap);
    }
    Ok((if E::IS_MAP { out } else { Some(Value::Unit) }, res))
}

/// Advisory shrink: when `cap ≥ 16` and `live ≤ cap/4`, rebuild into `max(2·live, 4)` slots, the new storage admitted
/// beside the old one first. Any refusal keeps the old storage and is not an error.
fn shrink_table<E: Kind>(heap: &mut Heap, h: &Handle) {
    let Ok(t) = tbl::<E>(heap, h) else { return };
    let (cap, live) = (t.cap(), t.live());
    if cap < 16 || live > cap / 4 {
        return;
    }
    let c = (2 * live).max(4);
    let Ok(adm) = heap.admit_bytes(c * slot_bytes::<E>()) else {
        #[cfg(all(test, not(pura_bench)))]
        super::tests::count(|x| x.shrink_refused += 1);
        return;
    };
    let tok = heap.token_for(&adm);
    let (Ok(ne), Ok(nn)) = (
        alloc_buf::<E>(c, &tok, heap, 2),
        alloc_buf::<Node>(c, &tok, heap, 3),
    ) else {
        heap.cancel(adm);
        #[cfg(all(test, not(pura_bench)))]
        super::tests::count(|x| x.shrink_refused += 1);
        return;
    };
    if let Ok(Some(old)) = heap.install(h, adm, |p, tok| {
        E::body_mut(p).map(|t| t.rebuild_into(ne, nn, tok))
    }) {
        drop(old);
    }
}

/// Removes every entry: charges `1 + n` steps first; the table then becomes empty and consistent, with no storage
/// (capacity released and the charge reconciled; the generation advances iff it held live entries); only then are
/// the former keys and values released, in slot order. Allocates nothing.
pub(crate) fn clear<E: Kind>(
    heap: &mut Heap,
    h: &Handle,
    m: &mut Meter<'_>,
) -> Result<(), CollError> {
    let n = tbl::<E>(heap, h)?.live();
    m.steps(n)?;
    let adm = heap.admit_bytes(0)?;
    let detached = heap.install(h, adm, |p, tok| -> Result<Table<E>, CollError> {
        let t = E::body_mut(p).ok_or(CollError::Integrity)?;
        let g = if t.live() > 0 {
            next_gen(t.gen)?
        } else {
            t.gen
        };
        let old = Table {
            entries: t.entries.detach(tok),
            nodes: t.nodes.detach(tok),
            root: t.root,
            holes: t.holes,
            gen: t.gen,
        };
        t.root = NIL;
        t.holes = 0;
        t.gen = g;
        Ok(old)
    });
    let detached = match detached {
        Ok(r) => r?,
        Err((e, r)) => {
            if let Some(Ok(d)) = r {
                d.into_values(&mut |v| v.release(heap));
            }
            return Err(e.into());
        }
    };
    detached.into_values(&mut |v| v.release(heap));
    Ok(())
}

/// An entry's key and value (`Value::Unit` for a set's value).
fn split<E: Entry>(e: E) -> (Value, Value) {
    let mut two: [Option<Value>; 2] = [None, None];
    let mut i = 0;
    e.into_values(&mut |v| {
        if let Some(s) = two.get_mut(i) {
            *s = Some(v);
        }
        i += 1;
    });
    let [k, v] = two;
    (k.unwrap_or(Value::Unit), v.unwrap_or(Value::Unit))
}

/// Discards an unpublished table body: releases every reference it owns in reverse order of acquisition (a map entry:
/// value, then key), then drops its storage. Never reaches a zero count for a reference duplicated from a live one.
fn discard_body<E: Entry>(heap: &mut Heap, body: Vec<Table<E>>) {
    for b in body {
        let nodes = b.nodes.into_items().into_iter().rev();
        for (x, n) in b.entries.into_items().into_iter().rev().zip(nodes) {
            if n.height > 0 {
                let (k, v) = split(x);
                v.release(heap);
                k.release(heap);
            }
        }
    }
}

/// Publishes a complete body under its reservation. A refused allocation (an integrity fault; the heap has already
/// settled the reservation) hands the body back, and its references are released.
fn publish<E: Kind>(
    heap: &mut Heap,
    r: Reservation,
    body: Vec<Table<E>>,
) -> Result<Handle, CollError> {
    heap.alloc(r, E::wrap(body)).map_err(|(e, p)| {
        if let Some(b) = E::unwrap(p) {
            discard_body(heap, b);
        }
        e.into()
    })
}

/// A new table holding new references to the same keys and values, the slots (holes included) and index copied
/// verbatim: same insertion order, no compaction, no comparison; fresh identity, generation 0, capacity `len`.
/// Atomic: on refusal (including a count overflow) no object exists and every count is as before.
pub(crate) fn clone<E: Kind>(
    heap: &mut Heap,
    h: &Handle,
    m: &mut Meter<'_>,
) -> Result<Handle, CollError> {
    let (len, live, holes) = {
        let t = tbl::<E>(heap, h)?;
        (t.len(), t.live(), t.holes())
    };
    let rho = if E::IS_MAP { 3 } else { 2 };
    m.units(
        7 + 2 * len
            + (2 * rho - 1) * live
            + 16 * holes
            + 14 * live.saturating_sub(holes)
            + 6 * holes.saturating_sub(live),
    )?;
    let bytes = len
        .checked_mul(slot_bytes::<E>())
        .and_then(|b| b.checked_add(header::<E>()))
        .ok_or(CollError::ByteLimit)?;
    let r = heap.reserve(bytes)?;
    let mut body = match new_body::<E>(len, &heap.token_for_reservation(&r)) {
        Ok(b) => b,
        Err(e) => {
            heap.unreserve(r);
            return Err(e);
        }
    };
    for slot in 0..len as usize {
        let entry = tbl::<E>(heap, h)
            .map(|t| (t.is_hole(slot), *t.node(slot as u32)))
            .and_then(|(hole, node)| {
                if hole {
                    Ok((E::hole(), node))
                } else {
                    Ok((dup_entry::<E>(heap, h, slot)?, node))
                }
            });
        match entry {
            Ok((e, node)) => {
                let b = &mut body[0];
                assert!(b.entries.push_within(e).is_ok() && b.nodes.push_within(node).is_ok());
            }
            Err(e) => {
                // Undo every increment in reverse order (none reaches zero), drop the unpublished storage.
                discard_body(heap, body);
                heap.unreserve(r);
                return Err(e);
            }
        }
    }
    match tbl::<E>(heap, h) {
        Ok(t) => {
            body[0].root = t.root;
            body[0].holes = t.holes;
        }
        Err(e) => {
            discard_body(heap, body);
            heap.unreserve(r);
            return Err(e);
        }
    }
    publish(heap, r, body)
}

/// A new reference to the key (`value = false`) or the map value of live slot `slot` (an iteration step).
pub(crate) fn dup_slot_part<E: Kind>(
    heap: &mut Heap,
    h: &Handle,
    slot: usize,
    value: bool,
) -> Result<Value, CollError> {
    dup_part::<E>(heap, h, slot, value)
}

/// A new reference to the key (or the map value) of slot `slot`: inline values by copy, heap values by a validated
/// +1 through the table (handles stay in the heap module).
fn dup_part<E: Kind>(
    heap: &mut Heap,
    h: &Handle,
    slot: usize,
    value: bool,
) -> Result<Value, CollError> {
    let inline = {
        let e = tbl::<E>(heap, h)?
            .entries
            .get(slot)
            .ok_or(CollError::Integrity)?;
        let v = if value {
            e.value().ok_or(CollError::Integrity)?
        } else {
            e.key()
        };
        v.inline_copy()
    };
    match inline {
        Some(x) => Ok(x),
        None => heap
            .dup_child(h, |p| {
                let e = E::body(p)?.entries.get(slot)?;
                match if value { e.value()? } else { e.key() } {
                    Value::Obj(c) => Some(c),
                    _ => None,
                }
            })
            .map(Value::Obj)
            .map_err(CollError::from),
    }
}

/// New references to the key and value of the live slot `slot`; on a failed value increment the key's is undone.
fn dup_entry<E: Kind>(heap: &mut Heap, h: &Handle, slot: usize) -> Result<E, CollError> {
    let k = dup_part::<E>(heap, h, slot, false)?;
    if !E::IS_MAP {
        return Ok(E::from_kv(k, Value::Unit));
    }
    match dup_part::<E>(heap, h, slot, true) {
        Ok(v) => Ok(E::from_kv(k, v)),
        Err(e) => {
            k.release(heap);
            Err(e)
        }
    }
}

/// One iteration step over `h` from slot `pos`, which must still have the generation `gen` the iteration started
/// with: the next live slot at or after `pos` (`None`: exhausted). A structural change since the start is
/// [`CollError::Modified`]. Work per step is O(1) (one hole-run jump).
pub(crate) fn iter_next<E: Kind>(
    heap: &Heap,
    h: &Handle,
    pos: u64,
    gen: u64,
) -> Result<Option<u64>, CollError> {
    let t = tbl::<E>(heap, h)?;
    if t.gen != gen {
        return Err(CollError::Modified);
    }
    Ok(t.next_live(pos))
}

/// The table body of `h` (read-only access for iteration and tests).
pub(crate) fn body<'h, E: Kind>(heap: &'h Heap, h: &Handle) -> Result<&'h Table<E>, CollError> {
    tbl::<E>(heap, h)
}

/// `Set::from(list)`: a new set of the list's elements in list order, the first occurrence kept. Storage for every
/// element is reserved first; the set is built unpublished (each new element costs one increment, a duplicate none);
/// then an advisory publication shrink admits its smaller storage beside the larger before allocating it. Atomic: on
/// any refusal no object exists and every count is as before.
pub(crate) fn set_from_list(
    heap: &mut Heap,
    list: &Handle,
    kw_max: u64,
    m: &mut Meter<'_>,
) -> Result<Handle, CollError> {
    let count = super::list::len(heap, list)?;
    m.units(count.saturating_mul(6).saturating_add(7))?;
    if count > MAX_ELEMENTS {
        return Err(CollError::LengthExceeded);
    }
    let bytes = count
        .checked_mul(slot_bytes::<Value>())
        .and_then(|b| b.checked_add(header::<Value>()))
        .ok_or(CollError::ByteLimit)?;
    let r = heap.reserve(bytes)?;
    let mut body = match new_body::<Value>(count, &heap.token_for_reservation(&r)) {
        Ok(b) => b,
        Err(e) => {
            heap.unreserve(r);
            return Err(e);
        }
    };
    let mut path = Path::new();
    for i in 0..count as usize {
        let step = (|| -> Result<(), CollError> {
            let mut kb = KeyBudget::new(kw_max);
            let found = {
                let el = match heap.get(list)? {
                    HObj::List { items, .. } => items.get(i).ok_or(CollError::Integrity)?,
                    _ => return Err(CollError::Integrity),
                };
                let n = body[0].live();
                let hk = prewalk(el, heap, &mut kb, m)?;
                m.units(1)?;
                m.units(avl_height_bound(n).saturating_mul(hk.saturating_add(1)))?;
                path.m = 0;
                search(&body[0], el, heap, &mut kb, &mut path)?
            };
            if let Found::Absent = found {
                m.units(2 * avl_height_bound(body[0].live() + 1) + 73)?;
                let el = super::list::get(heap, list, i as u64)?;
                if let Err((e, back)) = body[0].append_linked(el, &path) {
                    back.release(heap);
                    return Err(e);
                }
            }
            Ok(())
        })();
        if let Err(e) = step {
            discard_body(heap, body);
            heap.unreserve(r);
            return Err(e);
        }
    }
    // Publication shrink check (charged before it; a refusal discards the unpublished set like any other).
    if let Err(e) = m.units(6) {
        #[cfg(all(test, not(pura_bench)))]
        super::tests::count(|x| x.publication_check_refused += 1);
        discard_body(heap, body);
        heap.unreserve(r);
        return Err(e);
    }
    let (cap, live) = (body[0].cap(), body[0].live());
    if cap >= 16 && live <= cap / 4 {
        let c = (2 * live).max(4);
        let mut shrunk = false;
        if let Ok(adm) = heap.admit_bytes(c * slot_bytes::<Value>()) {
            let tok = heap.token_for(&adm);
            if let (Ok(ne), Ok(nn)) = (
                alloc_buf::<Value>(c, &tok, heap, 2),
                alloc_buf::<Node>(c, &tok, heap, 3),
            ) {
                drop(body[0].rebuild_into(ne, nn, &tok));
                shrunk = true;
            }
            heap.cancel(adm);
        }
        #[cfg(all(test, not(pura_bench)))]
        super::tests::count(|x| {
            if shrunk {
                x.pub_shrink_ok += 1;
            } else {
                x.shrink_refused += 1;
            }
        });
        let _ = shrunk;
    }
    publish(heap, r, body)
}
