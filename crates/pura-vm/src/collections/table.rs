//! `Map` and `Set`: dense insertion-ordered slots plus a two-part key index, in one body. Slot `i` holds entry `i` and
//! its index node; a removed entry leaves a hole (owning nothing) until compaction. The body lives in a one-element
//! vector inside the object (`HObj::Map` / `HObj::Set`), so the object stays 40 bytes.
//!
//! **Index (experimental).** An `Int` key is first placed in an *ordered compact hash index*:
//! `2^b + W − 1` positions (`W = min(WINDOW, 2^b)`), each empty or holding `(hash, slot)` with the fixed, unseeded
//! hash `hash(k) = k · HASH_MUL (mod 2^64)` — a bijection on 64-bit integers, so equal stored hashes ⇔ equal keys and a
//! probe never makes a structural comparison that can fail. A key's home is the top `b` bits of its hash; it sits in
//! its window `[home, home + W − 1]`, and the occupied positions are strictly increasing in hash over the whole array.
//! A key enters the index only if its window has a free position where order allows (shifting at most the rest of
//! that window); otherwise — and for every key that is not an `Int` — it goes to the **overflow index**: the AVL tree
//! over the canonical key order (the former sole index), now holding only those slots. A lookup probes at most `W`
//! positions and then, on a miss with a non-empty overflow, searches the AVL. Growth of the hash index never moves a key
//! out of its window (ordered layout with monotone homes: a doubling never increases a key's displacement), so growth
//! and compaction stay comparison-free; an advisory shrink re-lays the index and moves any key that no longer fits to
//! the overflow (Int comparisons, prepaid by the removals that made the shrink possible).
//!
//! **Direct mode (experimental, not ratified).** The same index buffer (the same `2^b + W − 1` positions,
//! so the same admitted and retained bytes) can instead be *direct-mapped*: position `p` holds the slot of the `Int`
//! key `p`, or is empty. A table enters direct mode only at a re-layout of its index (growth or shrink into a new
//! buffer of exponent `b ≤ MAX_DBITS`) whose overflow tree is empty and whose live keys all lie in `[0, 2^b + W − 1)`;
//! the test reads the live keys once, in the re-layout's own pass, and needs no comparison between keys. A direct
//! table's later re-layouts keep it direct and keep every position (growth enlarges the range, a shrink picks the
//! smallest exponent whose range still holds the last occupied position, as [`Table::fits`]). An `Int` key outside the
//! range turns the index back into the hash mode in place ([`Table::direct_to_hash`]: same buffer, one sort) and then
//! takes the hash placement; only if that layout would not fit does the key go to the overflow tree (the index staying
//! direct). The overflow tree's shape is never changed by a mode change, so a recorded path stays valid. A lookup is one bounds check
//! and one load (the stored key is checked on a hit, as the hash mode's full hash is); a placement shifts nothing. The
//! mode is the top bit of the node buffer's otherwise unused `owner` word (`DFLAG`; bit 30, `DNOCONV`, marks a failed
//! conversion); the index's `owner` word stays the plain occupancy count in both modes. Direct mode is admitted up to
//! `b ≤ MAX_DBITS = 29`. Dense insertion-ordered slots, holes, compaction, the generation and the shrink policy are
//! the same in both modes. One growth rule changes the bytes: an unclipped growth whose live keys would just miss the
//! direct range of its exponent `b` can install the index of exponent `b + 1` so that the table enters direct mode at
//! once (the larger direct index, [`Table::wants_larger_index`]; admitted first, with a fallback to `b`).
//!
//! **Invariants.** `entries.len() == nodes.len() == len ≤ cap` (`cap` = the admitted capacity of both buffers); a slot
//! is a hole iff its entry's key is `Unit` (a hole owns nothing; for maps the hole-run tag lives in
//! the dead entry's value and a removed hashed slot's node is left untouched), a live slot in the hash index has height `HASHED`, every
//! other live slot is in the AVL tree; the tree from `root` holds exactly the live non-hashed slots in strictly
//! increasing key order and is AVL-balanced; the hash index holds exactly the `HASHED` slots, each once, ordered and in
//! its window; an index is installed with an exponent `b ≥ idx_bits(cap)`, but the index is best effort: a growth
//! admitted for its slots and not for its larger index keeps the current index, so an installed index (`b > 0`) with
//! `b < idx_bits(cap)` is a valid state until a later re-layout installs a new one (membership does not depend on
//! `b`); every maximal hole run `[s, e]` carries its length in the `aux` of both ends; there is no trailing hole;
//! `holes ≤ live + K0` after every operation; `cap ≤ max(16, 4·live + 4)` except after a refused shrink, for a set
//! under construction, and for a clone (`cap = len`); the generation only increases.
//!
//! **Insertion order** is the order of the live slots. Replacement keeps the slot and the stored key; removal makes a
//! hole; reinsertion appends; compaction, growth and shrink move live slots in ascending order.
//!
//! **Operations follow plan → charge → admit → allocate → commit.** Every refusal (step budget, key work, length bound,
//! object or byte limit, allocator) happens before any change; the commit cannot fail. Maintenance (compaction, growth)
//! relabels slots but preserves the tree's shape and every hashed key's membership, so an insertion replays its
//! recorded path from the new root without comparing keys. The structural generation advances exactly once per
//! successful structural operation (new key, removal of a present key, `clear` of a non-empty collection), never for
//! maintenance on its own.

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

/// The fixed multiplier of the index hash (`⌊2^64/φ⌋`, odd: multiplication by it is a bijection on 64-bit integers).
const HASH_MUL: u64 = 0x9E37_79B9_7F4A_7C15;
/// The probe window of the hash index (positions examined from a key's home at most).
pub(crate) const WINDOW: usize = 32;
/// Node height marking a live slot held by the hash index (AVL heights stay far below it).
const HASHED: u8 = u8::MAX;
/// The largest hash-index size exponent (`2^31` positions plus the window tail).
const MAX_IBITS: u8 = 31;
/// No index position (a lookup that did not hit the hash index).
const NOPOS: usize = usize::MAX;
/// The direct-mode flag, in the node buffer's `owner` word (unused otherwise by tables; the index's `owner` word
/// is the occupancy count). Every re-layout sets that word; a node-buffer replacement carries it over.
const DFLAG: u32 = 1 << 31;
/// A direct-mode index whose conversion to the hash mode did not fit (until the next re-layout, an
/// out-of-range key goes straight to the overflow tree instead of retrying the conversion).
const DNOCONV: u32 = 1 << 30;
/// The largest index exponent of a direct-mode table (a documented bound of the rule: `2^29 + 31` positions).
pub(crate) const MAX_DBITS: u8 = 29;

/// One hash-index position (8 bytes): empty (`slot == NIL`) or the high 32 bits of a key's 64-bit hash and its slot.
/// The low half is not stored: the hash is a bijection of the `Int` key, so the full hash of an occupied position is
/// recomputed from the key in its slot ([`full_hash`]) when the high halves of two hashes are equal. The home of a key
/// (the top `bits ≤ MAX_IBITS < 32` bits of its hash) needs only the high half.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct IndexSlot {
    hi: u32,
    slot: u32,
}

impl IndexSlot {
    #[inline(always)]
    fn new(hash: u64, slot: u32) -> IndexSlot {
        IndexSlot {
            hi: (hash >> 32) as u32,
            slot,
        }
    }
    /// The key's home position for an index shift `shift = 64 − bits` (`shift > 32`).
    #[inline(always)]
    fn home(&self, shift: u32) -> usize {
        ((u64::from(self.hi) << 32) >> shift) as usize
    }
}

/// The full hash of the key stored in the slot of the occupied position `s` (`None`: the slot is out of range or its
/// key is not an `Int`, an integrity fault).
#[inline]
fn full_hash<E: Entry>(entries: &[E], s: &IndexSlot) -> Option<u64> {
    match entries.get(s.slot as usize)?.key() {
        Value::Int(k) => Some(hash_int(*k)),
        _ => None,
    }
}

const EMPTY_IX: IndexSlot = IndexSlot { hi: 0, slot: NIL };

/// The index hash of an `Int` key.
#[inline(always)]
pub(crate) fn hash_int(k: i64) -> u64 {
    (k as u64).wrapping_mul(HASH_MUL)
}

/// The hash-index size exponent for a capacity: `0` (no index) for `cap = 0`, else `⌈log2(max(8, cap + ⌈cap/2⌉))⌉`
/// clamped to `MAX_IBITS` (load at most 2/3 at full capacity below the clamp).
pub(crate) fn idx_bits(cap: u64) -> u8 {
    if cap == 0 {
        return 0;
    }
    let want = cap.saturating_add(cap.div_ceil(2)).max(8);
    let bits = u64::BITS - (want - 1).leading_zeros();
    (bits as u8).min(MAX_IBITS)
}

/// The window of an index of exponent `bits` (`bits ≥ 1`).
#[inline(always)]
fn window(bits: u8) -> usize {
    WINDOW.min(1usize << bits)
}

/// The number of positions of an index of exponent `bits` (`0` for no index).
pub(crate) fn idx_positions(bits: u8) -> u64 {
    if bits == 0 {
        0
    } else {
        (1u64 << bits) + window(bits) as u64 - 1
    }
}

/// The bytes of an index of exponent `bits`.
pub(crate) fn idx_bytes(bits: u8) -> u64 {
    idx_positions(bits) * std::mem::size_of::<IndexSlot>() as u64
}

/// The first empty position `e` in `(c, c + WINDOW]` such that every key in `[c, e)` stays in its window when moved
/// one position right; `None` if there is none.
fn right_gap(ix: &[IndexSlot], c: usize, w: usize, shift: u32) -> Option<usize> {
    let last = (c + WINDOW).min(ix.len() - 1);
    // The positions `c..=last` through a subslice (as `take(last + 1).skip(c)`: empty when `c > last`).
    let start = c.min(last + 1);
    for (off, s) in ix[start..=last].iter().enumerate() {
        let p = start + off;
        if s.slot == NIL {
            return Some(p);
        }
        if p + 1 > s.home(shift) + w - 1 {
            return None;
        }
    }
    None
}

/// The last empty position `e` in `[a − WINDOW, a)` such that every key in `(e, a]` stays in its window (at or after
/// its home) when moved one position left; `None` if there is none.
fn left_gap(ix: &[IndexSlot], a: usize, shift: u32) -> Option<usize> {
    let first = a.saturating_sub(WINDOW);
    let mut p = a;
    loop {
        let s = ix[p];
        if s.slot == NIL {
            return Some(p);
        }
        if p == first || p - 1 < s.home(shift) {
            return None;
        }
        p -= 1;
    }
}

/// A new hash index of exponent `bits ≥ 1`, all positions empty, under an admission.
fn alloc_index(bits: u8, tok: &CapacityToken, stage: u8) -> Result<AccountedBuf<IndexSlot>, ()> {
    #[cfg(test)]
    if super::tests::refuse_stage(stage) {
        return Err(());
    }
    let _ = stage;
    let n = idx_positions(bits);
    let mut b = AccountedBuf::try_with_capacity(n, tok)?;
    b.fill_within(usize::try_from(n).map_err(|_| ())?, EMPTY_IX)?;
    Ok(b)
}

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
    /// Whether this slot is a hole. A hole's key is `Value::Unit`, which is never a live key: the analysis refuses a
    /// `Unit` key type (E0031), the verifier requires `Hashable` of a key/element type (`Unit` is `Equatable` only),
    /// and at the storage level every insertion pre-walks its key first (`keys::prewalk_general`), which refuses any
    /// key that is not an `Int`, `Bool`, string or composite with `CollError::Integrity` before any search or append.
    /// So the entry itself marks the hole and no other per-slot state needs to be read.
    #[inline(always)]
    fn is_hole_entry(&self) -> bool {
        matches!(self.key(), Value::Unit)
    }
    /// Whether this entry kind keeps a hole run's length inside the dead entry (then the slot's `Node` of a hashed slot
    /// is never touched by a removal); otherwise the length is kept in the slot's `Node::aux`.
    const RUN_IN_ENTRY: bool;
    /// The run tag stored in the hole entry (`RUN_IN_ENTRY` kinds; `0` when none is stored).
    fn hole_run(&self) -> u32;
    /// Stores the run tag `run` in this hole entry (`RUN_IN_ENTRY` kinds; no effect otherwise).
    fn set_hole_run(&mut self, run: u32);
    /// A hole entry carrying the same run tag as `self` (a hole), owning nothing (clone).
    fn hole_like(&self) -> Self;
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
    // A map hole keeps its run tag in its (dead) value field as an `Int`, which owns nothing.
    const RUN_IN_ENTRY: bool = true;
    #[inline(always)]
    fn hole_run(&self) -> u32 {
        match self.value {
            Value::Int(n) => u32::try_from(n).unwrap_or(0),
            _ => 0,
        }
    }
    #[inline(always)]
    fn set_hole_run(&mut self, run: u32) {
        self.value = Value::Int(i64::from(run));
    }
    fn hole_like(&self) -> Self {
        let mut h = Self::hole();
        h.set_hole_run(self.hole_run());
        h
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
    // A set slot is a single `Value`: no room for the run tag; it stays in the slot's `Node::aux`.
    const RUN_IN_ENTRY: bool = false;
    fn hole_run(&self) -> u32 {
        0
    }
    fn set_hole_run(&mut self, _run: u32) {}
    fn hole_like(&self) -> Self {
        Value::Unit
    }
}

/// The storage a rebuild retires (owning nothing): entries, nodes and, if replaced, the hash index.
type Retired<E> = (
    AccountedBuf<E>,
    AccountedBuf<Node>,
    Option<AccountedBuf<IndexSlot>>,
);

/// The body of a `Map` or `Set`.
#[derive(Debug)]
pub(crate) struct Table<E> {
    entries: AccountedBuf<E>,
    nodes: AccountedBuf<Node>,
    /// The hash index (empty: none); its `owner` word counts the occupied positions.
    index: AccountedBuf<IndexSlot>,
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
            index: AccountedBuf::new(),
            root: NIL,
            holes: 0,
            gen: 0,
        }
    }

    /// The stored charge: the body header plus the three accounted buffers (slots, nodes, hash index).
    pub(crate) fn charge(&self) -> u64 {
        (std::mem::size_of::<Self>() as u64)
            .saturating_add(self.entries.charge())
            .saturating_add(self.nodes.charge())
            .saturating_add(self.index.charge())
    }

    /// The hash-index size exponent (`0`: no index), recovered from the position count `2^b + min(WINDOW, 2^b) − 1`
    /// (always in `[2^b, 2^(b+1))`).
    #[inline(always)]
    pub(crate) fn index_bits(&self) -> u8 {
        let n = self.index.len();
        if n == 0 {
            0
        } else {
            (usize::BITS - 1 - n.leading_zeros()) as u8
        }
    }

    /// The number of keys held by the hash index (either mode).
    pub(crate) fn hashed(&self) -> u64 {
        u64::from(self.index.owner)
    }

    /// Whether the index is in direct mode.
    #[inline(always)]
    pub(crate) fn direct(&self) -> bool {
        self.nodes.owner & DFLAG != 0
    }

    /// The number of live slots held by the overflow tree (tests and probes).
    #[cfg(test)]
    pub(crate) fn overflow_len(&self) -> u64 {
        (0..self.entries.len())
            .filter(|&i| {
                let h = self.nodes.as_slice()[i].height;
                !self.is_hole(i) && h != 0 && h != HASHED
            })
            .count() as u64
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
        self.entries.as_slice()[i].is_hole_entry()
    }

    /// The run tag of the hole `p` (meaningful at a run's two ends): in the dead entry or in the slot's node.
    #[inline(always)]
    fn run_at(&self, p: usize) -> u32 {
        if E::RUN_IN_ENTRY {
            self.entries.as_slice()[p].hole_run()
        } else {
            self.nodes.as_slice()[p].aux
        }
    }

    /// Stores the run tag of the hole `p`.
    #[inline(always)]
    fn set_run_at(&mut self, p: usize, run: u32) {
        if E::RUN_IN_ENTRY {
            self.entries.as_mut_slice()[p].set_hole_run(run);
        } else {
            self.nodes.as_mut_slice()[p].aux = run;
        }
    }

    /// Consumes the body, giving every owned value to `f` (destruction).
    pub(crate) fn into_values(self, f: &mut dyn FnMut(Value)) {
        for e in self.entries.into_items() {
            if !e.is_hole_entry() {
                e.into_values(f);
            }
        }
    }

    /// The slot of the next live entry at or after `pos`, jumping a whole hole run in one step (bounded work per
    /// step however often the table is re-iterated).
    pub(crate) fn next_live(&self, pos: u64) -> Option<u64> {
        let mut p = pos;
        if p < self.len() && self.is_hole(p as usize) {
            p += u64::from(self.run_at(p as usize));
            #[cfg(all(test, not(pura_bench)))]
            super::tests::count(|c| c.run_jumps += 1);
        }
        (p < self.len()).then_some(p)
    }

    pub(crate) fn entry(&self, slot: u64) -> Option<&E> {
        self.entries.get(slot as usize)
    }

    // ---- hash index -------------------------------------------------------------------------------------------

    /// The position and slot of `Int` key `key` in the hash index, or `None`: at most `min(WINDOW, 2^b)` positions
    /// from the key's home, stopping at the first occupied position whose hash is not smaller. No key comparison.
    #[inline(always)]
    fn probe(&self, key: i64) -> Result<Option<(usize, u32)>, CollError> {
        if self.index.owner == 0 {
            return Ok(None);
        }
        if self.nodes.owner & DFLAG != 0 {
            // Direct mode: position `key` (a negative key wraps far past the end). The stored key is checked on a hit.
            return match self.index.as_slice().get(key as usize) {
                Some(s) if s.slot != NIL => match self.entries.get(s.slot as usize).map(Entry::key)
                {
                    Some(Value::Int(k)) if *k == key => Ok(Some((key as usize, s.slot))),
                    _ => Err(CollError::Integrity),
                },
                _ => Ok(None),
            };
        }
        let bits = self.index_bits();
        let h = hash_int(key);
        let home = (h >> (64 - u32::from(bits))) as usize;
        let win = self
            .index
            .as_slice()
            .get(home..home + window(bits))
            .ok_or(CollError::Integrity)?;
        let hh = (h >> 32) as u32;
        for (i, s) in win.iter().enumerate() {
            if s.slot != NIL && s.hi >= hh {
                if s.hi > hh {
                    return Ok(None);
                }
                // Equal high halves: the order (and the identity) is decided by the full hash of the stored key.
                let sh = full_hash(self.entries.as_slice(), s).ok_or(CollError::Integrity)?;
                if sh >= h {
                    return Ok((sh == h).then_some((home + i, s.slot)));
                }
            }
        }
        Ok(None)
    }

    /// S: [`Table::probe`] of a table in direct mode (the caller tested [`Table::direct`]): the slot of `Int` key
    /// `key` at index position `key`, or `None` (an empty index, an empty position, or a key outside the index — a
    /// negative key wraps far past the end); the stored key is checked on a hit (an integrity fault otherwise).
    #[inline(always)]
    fn direct_slot(&self, key: i64) -> Result<Option<u32>, CollError> {
        if self.index.owner == 0 {
            return Ok(None);
        }
        match self.index.as_slice().get(key as usize) {
            Some(s) if s.slot != NIL => match self.entries.get(s.slot as usize).map(Entry::key) {
                Some(Value::Int(k)) if *k == key => Ok(Some(s.slot)),
                _ => Err(CollError::Integrity),
            },
            _ => Ok(None),
        }
    }

    /// Places the absent key of hash `h` (slot `slot`) in the hash index, keeping the order and every key's window;
    /// at most `WINDOW + 1` positions are shifted, by one, to the right or to the left. `false`: no room (the caller
    /// links the key in the overflow tree). Deterministic: a function of the index contents and `h` only.
    fn place(&mut self, key: i64, slot: u32) -> bool {
        #[cfg(test)]
        if super::tests::no_hash() {
            return false;
        }
        if self.nodes.owner & DFLAG != 0 {
            // Direct mode: position `key` if it is in range (it is empty: the key is absent). Nothing is shifted.
            match self.index.as_mut_slice().get_mut(key as usize) {
                Some(s) if s.slot == NIL => {
                    *s = IndexSlot { hi: 0, slot };
                    self.index.owner += 1;
                    #[cfg(test)]
                    DIRECT_PLACED.with(|c| c.set(c.get() + 1));
                    return true;
                }
                Some(_) => return false, // occupied: unreachable for an absent key (an integrity fault `check` reports)
                None => {
                    // Out of range: the index returns to the hash mode in place, then the key takes the hash placement.
                    // If the hash layout does not fit, the index stays direct and the key goes to the overflow tree.
                    // (After a conversion that did not fit, every later out-of-range key goes to the tree until the next
                    // re-layout: no repeated attempt.)
                    if self.nodes.owner & DNOCONV != 0 || !self.direct_to_hash() {
                        return false;
                    }
                }
            }
        }
        let h = hash_int(key);
        let bits = self.index_bits();
        if bits == 0 {
            return false;
        }
        let (w, shift) = (window(bits), 64 - u32::from(bits));
        let home = (h >> shift) as usize;
        let hi = home + w - 1;
        let new = IndexSlot::new(h, slot);
        let hh = (h >> 32) as u32;
        let entries = self.entries.as_slice();
        let ix = self.index.as_mut_slice();
        // `c`: the first occupied position of the window with a greater hash (`hi + 1`: none). Positions before
        // `home` hold only smaller hashes (homes are monotone in the hash), so the order admits exactly the empty
        // positions after the last smaller key and before `c`.
        let mut c = hi + 1;
        let mut free = NOPOS;
        // The window `home..=hi` through a subslice (as `take(hi + 1).skip(home)`: clamped to the index
        // length, empty when `home` is past it).
        let end = (hi + 1).min(ix.len());
        let start = home.min(end);
        for (off, s) in ix[start..end].iter().enumerate() {
            let p = start + off;
            if s.slot == NIL {
                if free == NOPOS {
                    free = p;
                }
            } else if s.hi > hh || (s.hi == hh && full_hash(entries, s).is_none_or(|f| f > h)) {
                c = p;
                break;
            } else {
                free = NOPOS;
            }
        }
        let placed = if free != NOPOS {
            ix[free] = new;
            true
        } else if let Some(e) = (c <= hi).then(|| right_gap(ix, c, w, shift)).flatten() {
            // Shift `[c, e)` right by one; each key stays in its window (checked by `right_gap`).
            ix.copy_within(c..e, c + 1);
            ix[c] = new;
            #[cfg(all(test, not(pura_bench)))]
            super::tests::count(|x| x.shift_right += 1);
            true
        } else if let Some(e) = (c > home).then(|| left_gap(ix, c - 1, shift)).flatten() {
            // `c − 1 ≥ home` holds a smaller key (no free position after it): shift `(e, c − 1]` left by one.
            ix.copy_within(e + 1..c, e);
            ix[c - 1] = new;
            #[cfg(all(test, not(pura_bench)))]
            super::tests::count(|x| x.shift_left += 1);
            true
        } else {
            false
        };
        if placed {
            self.index.owner += 1;
        }
        placed
    }

    /// The exponent of the hash index a shrink to capacity `c` installs (`0`: keep the current index, relabeled): the
    /// smallest `b` in `[idx_bits(c), current)` at which every key [`Table::fits`]. `fits` is monotone in `b` (a
    /// doubling never increases a key's displacement and never narrows the window), so a binary search finds it in at
    /// most 5 read-only passes over the index; no key leaves the hash index.
    fn shrink_index_bits(&self, c: u64) -> u8 {
        let cur = self.index_bits();
        let (mut lo, mut hi) = (idx_bits(c).max(1), cur);
        if lo >= hi {
            return 0;
        }
        // Invariant: `fits(hi)` (the current layout is valid at `cur`), and every `b < lo` was excluded.
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if self.fits(mid) {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        if hi < cur {
            hi
        } else {
            0
        }
    }

    /// [`Table::shrink_index_bits`] for a shrink to capacity `c`, after turning a direct-mode index whose range
    /// would not let it shrink to `idx_bits(c)` back into the hash mode in place (same buffer and bytes; membership,
    /// tree and charge unchanged), so that such a table does not retain a larger index than the hash mode would choose.
    /// Exception: after an out-of-range conversion that did not fit (`DNOCONV` set), the conversion is not retried here
    /// either (no repeated attempt, as on insertion): the index stays direct at the smallest exponent that still holds
    /// its last occupied position ([`Table::fits`]), which can exceed the hash mode's choice. That index stays admitted
    /// and charged; the mark is cleared by the next re-layout that installs a new index.
    fn shrink_index_bits_for_direct(&mut self, c: u64) -> u8 {
        if self.direct() && self.nodes.owner & DNOCONV == 0 && !self.fits(idx_bits(c).max(1)) {
            let _ = self.direct_to_hash();
        }
        self.shrink_index_bits(c)
    }

    /// Installs a new (all-empty) hash index on a table that has none; returns the former (empty, unadmitted) one.
    fn attach_index(
        &mut self,
        ni: AccountedBuf<IndexSlot>,
        tok: &CapacityToken,
    ) -> AccountedBuf<IndexSlot> {
        debug_assert_eq!(
            self.index.owner, 0,
            "an index is attached only to a table without one"
        );
        self.index.replace(ni, tok)
    }

    /// Empties hash-index position `pos` (found by this operation's search).
    fn unplace(&mut self, pos: usize) -> u32 {
        let s = std::mem::replace(&mut self.index.as_mut_slice()[pos], EMPTY_IX);
        self.index.owner -= 1;
        s.slot
    }

    /// Relabels the hash index's slots in place through the relabel targets in `aux` (set by `number_live`).
    fn remap_index(&mut self) {
        let nodes = self.nodes.as_slice();
        for s in self.index.as_mut_slice() {
            if s.slot != NIL {
                s.slot = nodes[s.slot as usize].aux;
            }
        }
    }

    /// Whether every key of the hash index stays in its window when the index is laid out at exponent `bits ≥ 1`
    /// (keys in order, each at `max(previous + 1, home)`). Read-only; `O(positions)`.
    fn fits(&self, bits: u8) -> bool {
        if self.direct() {
            // Direct mode keeps every position: the range of exponent `bits` must hold the last occupied one.
            return bits <= MAX_DBITS
                && self
                    .index
                    .as_slice()
                    .iter()
                    .rposition(|s| s.slot != NIL)
                    .is_none_or(|p| (p as u64) < idx_positions(bits));
        }
        let (w, shift) = (window(bits), 64 - u32::from(bits));
        let mut next = 0usize;
        for s in self.index.as_slice() {
            if s.slot == NIL {
                continue;
            }
            let home = s.home(shift);
            let q = next.max(home);
            if q >= home + w {
                return false;
            }
            next = q + 1;
        }
        true
    }

    /// Lays the hash index out into `ni` (a new, all-empty index whose exponent `fits`), relabeling slots through
    /// the relabel targets in `aux` (set by `number_live`; the old nodes are still installed). Never moves a key out
    /// of the hash index: growth always fits (a doubling never increases a key's displacement) and a shrink chooses an
    /// exponent that fits.
    ///
    /// `ident`: every slot is its own relabel target (no hole; `aux` is not numbered), so slots are kept as they are.
    fn relayout(&self, ni: &mut AccountedBuf<IndexSlot>, fin: &[E], ident: bool) -> u32 {
        let bits = (usize::BITS - 1 - ni.len().leading_zeros()) as u8;
        let nodes = self.nodes.as_slice();
        let label = |slot: u32| {
            if ident {
                slot
            } else {
                nodes[slot as usize].aux
            }
        };
        if self.direct() {
            // Direct → direct. Every position is kept (the caller checked `fits`), slots relabeled.
            let out = ni.as_mut_slice();
            if ident {
                // Identity relabeling: the old positions are copied as they are. `fits` put every occupied one
                // below the new length (a shrink drops only empty positions).
                let old = self.index.as_slice();
                let n = old.len().min(out.len());
                assert!(
                    old[n..].iter().all(|s| s.slot == NIL),
                    "a re-layout keeps every position"
                );
                out[..n].copy_from_slice(&old[..n]);
                ni.owner = old[..n].iter().filter(|s| s.slot != NIL).count() as u32;
                return DFLAG;
            }
            let mut placed = 0u32;
            for (p, s) in self.index.as_slice().iter().enumerate() {
                if s.slot != NIL {
                    out[p] = IndexSlot {
                        hi: 0,
                        slot: nodes[s.slot as usize].aux,
                    };
                    placed += 1;
                }
            }
            ni.owner = placed;
            return DFLAG;
        }
        if self.direct_eligible(bits, fin) {
            // Hash → direct. The tree is empty, so every live slot is hashed and holds an `Int` key in range;
            // `fin` holds the live entries at their new slots.
            let out = ni.as_mut_slice();
            let mut placed = 0u32;
            for (w, e) in fin.iter().enumerate() {
                if let Value::Int(k) = e.key() {
                    out[*k as usize] = IndexSlot {
                        hi: 0,
                        slot: w as u32,
                    };
                    placed += 1;
                }
            }
            ni.owner = placed;
            #[cfg(test)]
            TO_DIRECT_INDEX.with(|c| c.set(c.get() + 1));
            return DFLAG;
        }
        let shift = 64 - u32::from(bits);
        let mut next = 0usize;
        let mut placed = 0u32;
        let out = ni.as_mut_slice();
        for s in self.index.as_slice() {
            if s.slot == NIL {
                continue;
            }
            let home = s.home(shift);
            let q = next.max(home);
            debug_assert!(
                q < home + window(bits),
                "a re-layout keeps every key in its window"
            );
            out[q] = IndexSlot {
                hi: s.hi,
                slot: label(s.slot),
            };
            next = q + 1;
            placed += 1;
        }
        ni.owner = placed;
        0
    }

    /// Turns the direct-mode index into the hash mode in place, in the same buffer (no allocation, no key
    /// comparison): the occupied positions are packed to the front (in key order), sorted by hash (stored high half,
    /// then the full hash recomputed from the slot's key), and laid out at `max(previous + 1, home)` from the right,
    /// each key's new position kept in its `hi` field until it moves. `false` (index unchanged, still direct): some key
    /// would leave its window; the packed keys are then put back at their direct positions. Bounded work: one sort of the
    /// occupied positions, at most once per entry into direct mode (a re-layout), whose amortized cost the insertions
    /// and removals that led to that re-layout prepaid (`2·h(n+1)` units per insertion, `4·h(live)+48` per removal).
    fn direct_to_hash(&mut self) -> bool {
        #[cfg(test)]
        TO_HASH_INDEX_TRIED.with(|c| c.set(c.get() + 1));
        let bits = self.index_bits();
        let (w, shift) = (window(bits), 64 - u32::from(bits));
        let entries = self.entries.as_slice();
        let ix = self.index.as_mut_slice();
        let key_of = |s: &IndexSlot| match entries.get(s.slot as usize).map(Entry::key) {
            Some(Value::Int(k)) => *k,
            _ => 0, // unreachable for a valid direct index (every slot holds an `Int` key); `check` reports it
        };
        // Pack (key order), recording each key's hash high half.
        let mut n = 0usize;
        for p in 0..ix.len() {
            let s = ix[p];
            if s.slot != NIL {
                ix[p] = EMPTY_IX;
                ix[n] = IndexSlot::new(hash_int(key_of(&s)), s.slot);
                n += 1;
            }
        }
        let full = |s: &IndexSlot| hash_int(key_of(s));
        ix[..n].sort_unstable_by(|a, b| a.hi.cmp(&b.hi).then_with(|| full(a).cmp(&full(b))));
        // Positions `max(previous + 1, home)`; all must stay in their window.
        let mut next = 0usize;
        let mut fit = true;
        for s in ix[..n].iter_mut() {
            let home = s.home(shift);
            let q = next.max(home);
            if q >= home + w {
                fit = false;
                break;
            }
            next = q + 1;
            s.hi = q as u32; // the new position (`q < 2^31`), until the key moves
        }
        #[cfg(test)]
        let fit = fit && !FORCE_DIRECT_NOFIT.with(std::cell::Cell::get);
        if !fit {
            // Back to the direct layout: key order, then each key at position `key` (≥ its packed index), from the right.
            ix[..n].sort_unstable_by_key(|s| key_of(s));
            for i in (0..n).rev() {
                let s = ix[i];
                let q = key_of(&s) as usize;
                ix[i] = EMPTY_IX;
                ix[q] = IndexSlot {
                    hi: 0,
                    slot: s.slot,
                };
            }
            self.nodes.owner |= DNOCONV;
            return false;
        }
        // Spread from the right: `q_i ≥ i` and strictly increasing, so each target is free when it is written.
        for i in (0..n).rev() {
            let s = ix[i];
            let q = s.hi as usize;
            ix[i] = EMPTY_IX;
            ix[q] = IndexSlot::new(full(&s), s.slot);
        }
        self.nodes.owner &= !(DFLAG | DNOCONV);
        #[cfg(test)]
        TO_HASH_INDEX.with(|c| c.set(c.get() + 1));
        true
    }

    /// The larger direct index (it changes retained and admitted bytes, never steps): whether a growth that installs
    /// the index exponent `bits` installs `bits + 1` instead, so that the table enters direct mode now: the overflow
    /// tree is empty, `bits + 1 ≤ MAX_DBITS`, at least one key is live, every live key is an `Int` in
    /// `[0, idx_positions(bits + 1))`, and some live key is not below `idx_positions(bits)` (direct mode at `bits` would
    /// not hold it). The larger index is less than twice the bytes of the one it replaces (`idx_bytes(b + 1) <
    /// 2·idx_bytes(b)` for `b ≥ 5`, the only exponents it is used at) and is admitted before it is allocated, like any
    /// index; if it cannot be admitted, the growth falls back to `bits` exactly as before. One read-only pass over the
    /// slots, asked only by an unclipped growth ([`larger_index_plan`]), whose rebuild is itself a pass over the slots
    /// paid by the amortized per-insertion charge.
    fn wants_larger_index(&self, bits: u8) -> bool {
        #[cfg(test)]
        if DIRECT_INDEX_OFF.with(std::cell::Cell::get)
            || LARGER_INDEX_OFF.with(std::cell::Cell::get)
        {
            return false;
        }
        // A direct table's keys all lie below its own range, which `bits` (≥ its exponent) covers.
        // Below exponent 5 the next index is more than twice as large (`P(b) = 2^b + min(32, 2^b) − 1`): not used.
        if self.direct() || self.root != NIL || !(5..MAX_DBITS).contains(&bits) {
            return false;
        }
        let (lo, hi) = (idx_positions(bits), idx_positions(bits + 1));
        let (mut live, mut above) = (0u64, false);
        for e in self.entries.as_slice() {
            if e.is_hole_entry() {
                continue;
            }
            match e.key() {
                Value::Int(k) if (*k as u64) < hi => {
                    above |= (*k as u64) >= lo;
                    live += 1;
                }
                _ => return false,
            }
        }
        live > 0 && above
    }

    /// Whether a re-layout into an index of exponent `bits` may enter direct mode: an empty overflow tree,
    /// `bits ≤ MAX_DBITS`, at least one live key, and every live key (`fin`: the live entries) an `Int` in
    /// `[0, idx_positions(bits))`. Read-only, one pass, no key comparison.
    fn direct_eligible(&self, bits: u8, fin: &[E]) -> bool {
        #[cfg(test)]
        if DIRECT_INDEX_OFF.with(std::cell::Cell::get) {
            return false;
        }
        if self.root != NIL || bits > MAX_DBITS || fin.is_empty() {
            return false;
        }
        let n = idx_positions(bits);
        fin.iter()
            .all(|e| matches!(e.key(), Value::Int(k) if (*k as u64) < n))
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
                p += self.run_at(p) as usize;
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
        // A direct-mode table (whose overflow tree is empty) compacts in one pass.
        if self.direct() && self.root == NIL && direct_compact_on() {
            #[cfg(test)]
            {
                COMPACTIONS.with(|c| c.set(c.get() + 1));
                RELABEL_SKIPS.with(|c| c.set(c.get() + 1));
            }
            self.compact_direct();
            return;
        }
        let live = self.number_live() as usize;
        self.remap_index();
        let len = self.entries.len();
        let mut p = 0usize;
        // With an empty overflow tree every live slot is hashed, and a hashed slot has no tree links
        // (invariant H7, checked by `check`): relabeling its children would write `NIL` over `NIL`. The pass is skipped.
        let skip = self.root == NIL;
        #[cfg(test)]
        let skip = skip && map_flat_on();
        #[cfg(test)]
        COMPACTIONS.with(|c| c.set(c.get() + 1));
        if skip {
            #[cfg(test)]
            RELABEL_SKIPS.with(|c| c.set(c.get() + 1));
            p = len;
        }
        while p < len {
            if self.is_hole(p) {
                p += self.run_at(p) as usize;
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
                p += self.run_at(p) as usize;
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

    /// [`Table::compact`] of a direct-mode table in one pass. Direct mode holds only with an empty overflow
    /// tree (every live slot hashed, no tree links: the relabel pass has nothing to do) and positions each live `Int` key
    /// `k` at index position `k` (invariant D5). So the three passes of the general form — numbering the live slots
    /// (`aux`), relabeling every index position through `aux`, moving the live entries and nodes down — become one pass
    /// over the slots that moves each live entry and node to its rank `w` exactly as the general move pass does, records
    /// `w` in its `aux` as the numbering does, and stores `w` in the index position of its key, which is the general
    /// relabel's result for that position (the only index positions holding a slot are the live keys' positions).
    /// Same final entries, nodes, index and counts; allocation-free; cannot fail. (A live key outside the index — never
    /// the case in direct mode — would leave its position stale; the probe's stored-key check then refuses with
    /// `Integrity`, failing closed.)
    fn compact_direct(&mut self) {
        #[cfg(test)]
        DIRECT_COMPACTIONS.with(|c| c.set(c.get() + 1));
        let len = self.entries.len();
        let (mut w, mut p) = (0usize, 0usize);
        while p < len {
            if self.is_hole(p) {
                p += self.run_at(p) as usize;
                continue;
            }
            if w != p {
                self.entries.as_mut_slice().swap(w, p);
                let n = *self.node(p as u32);
                self.nodes.as_mut_slice()[w] = n;
            }
            self.n_mut(w as u32).aux = w as u32;
            if let Value::Int(k) = *self.entries.as_slice()[w].key() {
                if let Some(s) = self.index.as_mut_slice().get_mut(k as usize) {
                    s.slot = w as u32;
                }
            }
            w += 1;
            p += 1;
        }
        self.entries.truncate(w);
        self.nodes.truncate(w);
        self.holes = 0;
    }

    /// GIP (grow in place): like [`Table::rebuild_into`], but the entry buffer stays where it is. Its physical
    /// capacity was already raised to `cap` under this operation's admission (see `insert`), so the live entries
    /// are compacted in place (stable, as [`Table::compact`]) and the buffer's admitted capacity becomes `cap`; the
    /// nodes move into the new (empty, admitted) node buffer `nn` and the hash index is laid out into `ni` (or kept and
    /// relabeled). Shape-preserving; no allocation; cannot fail (the caller checked `cap ≤ physical capacity` and that
    /// `nn` admits `cap`). Returns the retired buffers (the entry part is empty).
    fn rebuild_in_place(
        &mut self,
        cap: u64,
        mut nn: AccountedBuf<Node>,
        ni: Option<AccountedBuf<IndexSlot>>,
        tok: &CapacityToken,
    ) -> Retired<E> {
        #[cfg(all(test, not(pura_bench)))]
        super::tests::count(|c| {
            c.rebuilds += 1;
            c.in_place_rebuilds += 1;
        });
        let len = self.entries.len();
        // Without a hole every slot is live and is its own relabel target (the numbering `number_live` would write),
        // so no entry moves and every relabeling is the identity: the numbering pass is skipped, the nodes are
        // copied in one run (links unchanged) and the index keeps its slots.
        let dense = self.holes == 0;
        #[cfg(test)]
        let dense = dense && !DENSE_REBUILD_OFF.with(std::cell::Cell::get);
        #[cfg(test)]
        if dense {
            DENSE_REBUILDS.with(|c| c.set(c.get() + 1));
        }
        let live = if dense {
            assert!(
                nn.extend_within_map(&self.nodes.as_slice()[..len], |n| Node { aux: 0, ..*n })
                    .is_ok(),
                "new storage holds every live slot"
            );
            len
        } else {
            self.number_live() as usize
        };
        let mut p = if dense { len } else { 0 };
        while p < len {
            if self.is_hole(p) {
                p += self.run_at(p) as usize;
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
            // `w ≤ p` and positions below `p` are final or vacated (as in `compact`): the swap moves entry `p` to its
            // label and leaves at `p` what was at `w`, which owns nothing.
            let w = n.aux as usize;
            if w != p {
                self.entries.as_mut_slice().swap(w, p);
            }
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
        // Dense: `aux` is not numbered and the root keeps its slot.
        if self.root != NIL && !dense {
            self.root = self.node(self.root).aux;
        }
        self.holes = 0;
        // The mode word the new node buffer carries (the re-layout's, or the current one when kept).
        let (old_i, mode) = match ni {
            Some(mut ni) => {
                let mode = self.relayout(&mut ni, &self.entries.as_slice()[..live], dense);
                (Some(self.index.replace(ni, tok)), mode)
            }
            None => {
                // Dense: every relabel target is the slot itself, so the relabeling is the identity.
                if !dense {
                    self.remap_index();
                }
                (None, self.nodes.owner)
            }
        };
        // Every position from `live` on now holds a hole (it owns nothing).
        self.entries.truncate(live);
        crate::rheap::Body::set_admitted(&mut self.entries, cap, tok);
        let old_n = self.nodes.replace(nn, tok);
        self.nodes.owner = mode;
        (AccountedBuf::new(), old_n, old_i)
    }

    /// Moves the live slots, in ascending order and relabeled, into the new (empty, admitted) buffers and installs
    /// them; returns the old buffers, which then own nothing. With a new index `ni` (all empty, an exponent that
    /// [`Table::fits`]) the hash index is laid out into it; without one the current index (if any) is kept and
    /// relabeled in place. Shape-preserving (overflow tree and hash-index membership); no allocation beyond the new
    /// buffers' reserved capacity; cannot fail.
    fn rebuild_into(
        &mut self,
        mut ne: AccountedBuf<E>,
        mut nn: AccountedBuf<Node>,
        ni: Option<AccountedBuf<IndexSlot>>,
        tok: &CapacityToken,
    ) -> Retired<E> {
        #[cfg(all(test, not(pura_bench)))]
        super::tests::count(|c| c.rebuilds += 1);
        self.number_live();
        let len = self.entries.len();
        let mut p = 0usize;
        while p < len {
            if self.is_hole(p) {
                p += self.run_at(p) as usize;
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
        // The mode word the new node buffer carries (the re-layout's, or the current one when kept).
        let (old_i, mode) = match ni {
            Some(mut ni) => {
                let mode = self.relayout(&mut ni, ne.as_slice(), false);
                (Some(self.index.replace(ni, tok)), mode)
            }
            None => {
                self.remap_index();
                (None, self.nodes.owner)
            }
        };
        let old_e = self.entries.replace(ne, tok);
        let old_n = self.nodes.replace(nn, tok);
        self.nodes.owner = mode;
        (old_e, old_n, old_i)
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

    /// Appends a new entry (key absent; `len < cap`): an `Int` key goes to the hash index if its window has room,
    /// any other key (or one without room) is linked at the end of `path` in the overflow tree, which is rebalanced.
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
        let hashed = match e.key() {
            Value::Int(k) => self.place(*k, i),
            _ => false,
        };
        #[cfg(all(test, not(pura_bench)))]
        super::tests::count(|c| {
            if hashed {
                c.hash_placed += 1
            } else {
                c.overflow_placed += 1
            }
        });
        if self.entries.push_within(e).is_err() {
            unreachable!("room checked above");
        }
        if self
            .nodes
            .push_within(Node {
                left: NIL,
                right: NIL,
                aux: 0,
                height: if hashed { HASHED } else { 1 },
            })
            .is_err()
        {
            unreachable!("room checked above");
        }
        if hashed {
            return Ok(());
        }
        let parent = (path.m > 0).then(|| (path.idx[path.m - 1], path.dir[path.m - 1]));
        self.set_child(parent, i);
        self.retrace(path, path.m);
        Ok(())
    }

    /// Unlinks the live slot `idx[m−1]` (found by search), turns it into a hole, maintains run tags and trailing
    /// truncation; returns its entry.
    fn unlink(&mut self, path: &mut Path) -> E {
        if path.hpos != NOPOS {
            return self.unlink_hashed(path.hpos);
        }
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
        self.make_hole(r, true)
    }

    /// Unlinks the key found in the hash index at position `pos` ([`Table::unlink`] of a path whose `hpos` is `pos`).
    fn unlink_hashed(&mut self, pos: usize) -> E {
        let r = self.unplace(pos);
        self.make_hole(r, false)
    }

    /// Turns the live slot `r` (already out of both indexes) into a hole, maintains run tags and trailing truncation;
    /// returns its entry.
    ///
    /// `tree`: the slot was an overflow-tree node. The hole is marked by its entry (key `Unit`); a hashed slot's node
    /// is not touched when the entry kind keeps run tags in the entry ([`Entry::RUN_IN_ENTRY`]): it is dead storage
    /// that nothing reads (every reader tests the entry first) until compaction or truncation drops it.
    fn make_hole(&mut self, r: u32, tree: bool) -> E {
        let e = std::mem::replace(&mut self.entries.as_mut_slice()[r as usize], E::hole());
        if tree || !E::RUN_IN_ENTRY {
            *self.n_mut(r) = HOLE;
        }
        let r = r as usize;
        let len = self.entries.len();
        let a = if r > 0 && self.is_hole(r - 1) {
            self.run_at(r - 1) as usize
        } else {
            0
        };
        let b = if r + 1 < len && self.is_hole(r + 1) {
            self.run_at(r + 1) as usize
        } else {
            0
        };
        let run = (a + 1 + b) as u32;
        self.set_run_at(r - a, run);
        self.set_run_at(r + b, run);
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
                let run = self.run_at(p) as usize;
                if run == 0 || p + run > len || self.run_at(p + run - 1) as usize != run {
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
            if n.height == 0 || self.is_hole(y as usize) {
                return Err("hole in tree".into());
            }
            if n.height == HASHED {
                return Err(format!("H1 hashed slot {y} in tree"));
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
        if seen + self.hashed() != self.live() {
            return Err("I3 count".into());
        }
        self.check_index()
    }

    /// Checks the hash-index invariants (tests): size, occupancy count, every key in its window with its own hash
    /// and slot, strictly increasing hashes, exactly the `HASHED` slots indexed (each once).
    #[cfg(test)]
    pub(crate) fn check_index(&self) -> Result<(), String> {
        let bits = self.index_bits();
        if bits == 0 {
            if self.index.owner != 0 || self.index.admitted() != 0 {
                return Err("H0 no index but a count or storage".into());
            }
        } else {
            if self.index.len() as u64 != idx_positions(bits)
                || self.index.admitted() as usize != self.index.len()
            {
                return Err("H0 index size".into());
            }
        }
        let (w, shift) = if bits == 0 {
            (0, 0)
        } else {
            (window(bits), 64 - u32::from(bits))
        };
        let direct = self.direct();
        if direct && (bits == 0 || bits > MAX_DBITS) {
            return Err("D0 direct mode without an index or above MAX_DBITS".into());
        }
        if !direct && self.nodes.owner != 0 || self.nodes.owner & !(DFLAG | DNOCONV) != 0 {
            return Err("D0 mode word: a mark outside direct mode or a stray bit".into());
        }
        let mut seen = vec![false; self.entries.len()];
        let mut prev: Option<u64> = None;
        let mut count = 0u64;
        for (p, s) in self.index.as_slice().iter().enumerate() {
            if s.slot == NIL {
                continue;
            }
            if direct {
                // Position `p` holds the slot of key `p` (high half unused, zero).
                let slot = s.slot as usize;
                if slot >= self.entries.len() || seen[slot] {
                    return Err(format!("D4 slot {slot} out of range or indexed twice"));
                }
                seen[slot] = true;
                if self.nodes.as_slice()[slot].height != HASHED {
                    return Err(format!("D4 indexed slot {slot} not marked hashed"));
                }
                match self.entries.as_slice()[slot].key() {
                    Value::Int(k) if *k as u64 == p as u64 && s.hi == 0 => {}
                    _ => return Err(format!("D5 position {p}: slot {slot} key mismatch")),
                }
                count += 1;
                continue;
            }
            let home = s.home(shift);
            if p < home || p >= home + w {
                return Err(format!("H2 position {p} outside window of home {home}"));
            }
            let Some(fh) = full_hash(self.entries.as_slice(), s) else {
                return Err(format!(
                    "H5 position {p}: slot out of range or key is not an Int"
                ));
            };
            if prev.is_some_and(|q| q >= fh) {
                return Err(format!("H3 order at {p}"));
            }
            prev = Some(fh);
            let slot = s.slot as usize;
            if slot >= self.entries.len() || seen[slot] {
                return Err(format!("H4 slot {slot} out of range or indexed twice"));
            }
            seen[slot] = true;
            if self.nodes.as_slice()[slot].height != HASHED {
                return Err(format!("H4 indexed slot {slot} not marked hashed"));
            }
            match self.entries.as_slice()[slot].key() {
                Value::Int(k) if (hash_int(*k) >> 32) as u32 == s.hi => {}
                _ => return Err(format!("H5 slot {slot} key does not match its hash")),
            }
            count += 1;
        }
        if count != self.hashed() {
            return Err("H6 occupancy count".into());
        }
        for (i, n) in self.nodes.as_slice().iter().enumerate() {
            // A hole's node is dead storage (a hashed slot's node is not rewritten on removal): skip it.
            if self.entries.as_slice()[i].is_hole_entry() {
                if seen[i] {
                    return Err(format!("H7 hole {i} is indexed"));
                }
                continue;
            }
            if (n.height == HASHED) != seen[i] {
                return Err(format!("H7 slot {i} hashed mark / index mismatch"));
            }
            if n.height == HASHED && (n.left != NIL || n.right != NIL) {
                return Err(format!("H7 hashed slot {i} has tree links"));
            }
        }
        Ok(())
    }
}

/// A recorded search path: slots and directions (`true` = right), at most `PATH` levels.
pub(crate) struct Path {
    idx: [u32; PATH],
    dir: [bool; PATH],
    m: usize,
    /// The hash-index position of a key found there (`NOPOS`: not found in the hash index).
    hpos: usize,
}

/// S: the path of a search of an empty overflow tree (nothing visited, not found in the hash index): what
/// [`Path::new`] followed by that search leaves, without building it per operation.
const EMPTY_PATH: Path = Path {
    idx: [NIL; PATH],
    dir: [false; PATH],
    m: 0,
    hpos: NOPOS,
};

impl Path {
    fn new() -> Path {
        Path {
            idx: [NIL; PATH],
            dir: [false; PATH],
            m: 0,
            hpos: NOPOS,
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
    /// The key was found in the hash index at position `pos`.
    fn hashed(&mut self, pos: usize);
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
    #[inline(always)]
    fn hashed(&mut self, pos: usize) {
        self.hpos = pos;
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
    #[inline(always)]
    fn hashed(&mut self, _pos: usize) {}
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
    // `Int` keys: the hash index first. A hit is one key comparison (equal hashes ⇔ equal keys), charged one unit
    // before the result is used; a miss makes no key comparison and continues in the overflow tree.
    if let Value::Int(key) = k {
        if let Some((pos, slot)) = t.probe(*key)? {
            kb.charge(1)?;
            #[cfg(all(test, not(pura_bench)))]
            super::tests::count(|c| {
                c.comparisons += 1;
                c.hash_hits += 1;
            });
            path.hashed(pos);
            return Ok(Found::Present(slot));
        }
    }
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

/// The hash-index contents `(position, hash, slot)` of `h` (tests).
#[cfg(test)]
pub(crate) fn index_for_test<E: Kind>(heap: &Heap, h: &Handle) -> Vec<(usize, u64, u32)> {
    let t = tbl::<E>(heap, h).expect("table");
    t.index
        .as_slice()
        .iter()
        .enumerate()
        .filter(|(_, s)| s.slot != NIL)
        .map(|(p, s)| {
            (
                p,
                full_hash(t.entries.as_slice(), s).expect("valid index"),
                s.slot,
            )
        })
        .collect()
}

/// Corrupts the hash index of `h` for validator tests: `0` swaps the first two occupied positions (order), `1` moves
/// the first key one position before its home (window), `2` clears the hashed mark of the first indexed slot.
#[cfg(test)]
pub(crate) fn corrupt_index_for_test<E: Kind>(heap: &mut Heap, h: &Handle, how: u8) {
    let t = tbl_mut::<E>(heap, h).expect("table");
    let occ: Vec<usize> = (0..t.index.len())
        .filter(|&p| t.index.as_slice()[p].slot != NIL)
        .collect();
    match how {
        0 => {
            // Two adjacent occupied positions that stay in each other's windows: only the order breaks.
            let (w, shift) = (window(t.index_bits()), 64 - u32::from(t.index_bits()));
            let ix = t.index.as_slice();
            let home = |p: usize| ix[p].home(shift);
            let p = occ
                .windows(2)
                .find(|x| x[1] == x[0] + 1 && home(x[1]) <= x[0] && x[1] < home(x[0]) + w)
                .map(|x| x[0])
                .expect("an adjacent swappable pair");
            t.index.as_mut_slice().swap(p, p + 1);
        }
        1 => {
            // A key whose home is not position 0 and whose position before its home is empty.
            let shift = 64 - u32::from(t.index_bits());
            let ix = t.index.as_slice();
            let (p, home) = occ
                .iter()
                .map(|&p| (p, ix[p].home(shift)))
                .find(|&(_, home)| home > 0 && ix[home - 1].slot == NIL)
                .expect("a movable key");
            let s = ix[p];
            t.index.as_mut_slice()[p] = EMPTY_IX;
            t.index.as_mut_slice()[home - 1] = s;
        }
        _ => {
            let slot = t.index.as_slice()[occ[0]].slot;
            t.n_mut(slot).height = 1;
        }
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
    new_body_ix(n, None, tok)
}

/// [`new_body`] with a hash-index buffer: `Some(b)` allocates `idx_positions(b)` positions, all empty if `fill`
/// (`(b, false)`: admitted but empty, for a verbatim copy).
fn new_body_ix<E: Entry>(
    n: u64,
    ix: Option<(u8, bool)>,
    tok: &CapacityToken,
) -> Result<Vec<Table<E>>, CollError> {
    // The body header is physical storage charged to the object too: drawn from the same budget first.
    tok.draw(std::mem::size_of::<Table<E>>() as u64)
        .map_err(|_| CollError::Storage)?;
    let mut v: Vec<Table<E>> = Vec::new();
    v.try_reserve_exact(1).map_err(|_| CollError::Storage)?;
    let entries = AccountedBuf::try_with_capacity(n, tok).map_err(|_| CollError::Storage)?;
    let nodes = AccountedBuf::try_with_capacity(n, tok).map_err(|_| CollError::Storage)?;
    let index = match ix {
        None => AccountedBuf::new(),
        // Best effort: an index that cannot be allocated leaves the table without one.
        Some((b, true)) => alloc_index(b, tok, 6).unwrap_or_else(|()| AccountedBuf::new()),
        Some((b, false)) => AccountedBuf::try_with_capacity(idx_positions(b), tok)
            .map_err(|_| CollError::Storage)?,
    };
    v.push(Table {
        entries,
        nodes,
        index,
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
    path.hpos = NOPOS;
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
    // The hash index first: a hit is one comparison (`bound ≥ 1` whenever a key is present); a miss compares nothing.
    if let Some((_, slot)) = t.probe(key)? {
        #[cfg(all(test, not(pura_bench)))]
        super::tests::count(|c| {
            c.comparisons += 1;
            c.hash_hits += 1;
        });
        return Ok((Found::Present(slot), 1));
    }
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

/// The map object of the value `mv`, resolved once (`Err(true)`: not an object; `Err(false)`: another kind
/// or a failed resolution — the caller maps them exactly as `coll_handle` does).
#[inline]
pub(crate) fn map_obj_of<'h>(heap: &'h Heap, mv: &Value) -> Result<&'h HObj, bool> {
    let Value::Obj(h) = mv else {
        return Err(true);
    };
    match heap.get(h) {
        Ok(o @ HObj::Map(_)) => Ok(o),
        _ => Err(false),
    }
}

/// The table of a map object from [`map_obj_of`] (the resolution `lookup` makes, without a second heap
/// access).
#[inline]
pub(crate) fn map_body(o: &HObj) -> Result<&Table<MapEntry>, CollError> {
    MapEntry::body(o).ok_or(CollError::Integrity)
}

/// [`get`] of an `Int` key on a body already resolved by [`map_body`]: the same pre-walk, charges and
/// search as [`lookup`] (one unit of key work and step room for the key, `h(live)·2` units charged before the search,
/// the bounded search when the key budget has room for it, else the per-level search), without a second resolution.
/// Returns the slot found and, for an inline value, its copy (a heap value is duplicated by the caller with
/// [`dup_value`] once this borrow of the heap has ended).
#[inline]
pub(crate) fn get_int_in(
    t: &Table<MapEntry>,
    heap: &Heap,
    key: i64,
    kb: &mut KeyBudget,
    m: &mut Meter<'_>,
) -> Result<Option<(u32, Option<Value>)>, CollError> {
    let k = Value::Int(key);
    let hk = prewalk(&k, heap, kb, m)?;
    let bound = avl_height_bound(t.live());
    m.units(bound.saturating_mul(hk.saturating_add(1)))?;
    let found = if kb.room() >= bound {
        let (found, compared) = search_int_bounded(t, key, bound)?;
        kb.charge(compared)?;
        found
    } else {
        search(t, &k, heap, kb, &mut Depth(0))?
    };
    let Found::Present(r) = found else {
        return Ok(None);
    };
    let inline = value_at(t, r)?.inline_copy();
    Ok(Some((r, inline)))
}

/// [`get_int_in`] in one body for the compiled / fused map match: the `Int` key's pre-walk (one unit of key
/// work, then one work unit), `h(live)·2` units, then — when the key budget has room for the bounded search — the
/// hash-index probe inline (either mode; a hit charges one unit of key work) and, on a miss with a non-empty overflow
/// tree, the bounded tree search out of line (its comparisons charged after it, as before); otherwise the per-level
/// search. The same charges, refusals and order as [`get_int_in`]; the inline value is copied in place. Returns the slot
/// and, for an inline value, its copy.
#[inline(always)]
pub(crate) fn get_int_flat(
    t: &Table<MapEntry>,
    heap: &Heap,
    key: i64,
    kb: &mut KeyBudget,
    m: &mut Meter<'_>,
) -> Result<Option<(u32, Option<Value>)>, CollError> {
    #[cfg(test)]
    if GET_FLAT_OFF.with(std::cell::Cell::get) {
        return get_int_in(t, heap, key, kb, m);
    }
    let Some(slot) = get_int_slot_flat(t, heap, key, kb, m)? else {
        return Ok(None);
    };
    let inline = entry_value(t, slot)?.inline_copy();
    Ok(Some((slot, inline)))
}

/// The value of the entry at `slot` (`Integrity` when there is none), as [`get_int_flat`] reads it.
#[inline(always)]
pub(crate) fn entry_value(t: &Table<MapEntry>, slot: u32) -> Result<&Value, CollError> {
    Ok(&t
        .entries
        .get(slot as usize)
        .ok_or(CollError::Integrity)?
        .value)
}

/// [`get_int_flat`]'s lookup without the value copy: the same pre-walk, units, probe, bounded or per-level
/// search, charges and refusals in the same order; returns the slot found.
#[inline(always)]
pub(crate) fn get_int_slot_flat(
    t: &Table<MapEntry>,
    heap: &Heap,
    key: i64,
    kb: &mut KeyBudget,
    m: &mut Meter<'_>,
) -> Result<Option<u32>, CollError> {
    #[cfg(test)]
    GET_FLAT.with(|c| c.set(c.get() + 1));
    // `prewalk` of an `Int` key: `charge_walk(1)`.
    kb.charge(1)?;
    m.units(1)?;
    #[cfg(all(test, not(pura_bench)))]
    super::tests::count(|c| c.prewalk_nodes += 1);
    let bound = avl_height_bound(t.live());
    m.units(bound.saturating_mul(2))?;
    let slot = if kb.room() >= bound {
        match t.probe(key)? {
            Some((_, slot)) => {
                #[cfg(all(test, not(pura_bench)))]
                super::tests::count(|c| {
                    c.comparisons += 1;
                    c.hash_hits += 1;
                });
                kb.charge(1)?;
                slot
            }
            None if t.root == NIL => return Ok(None),
            None => {
                let (found, compared) = search_int_bounded(t, key, bound)?;
                kb.charge(compared)?;
                match found {
                    Found::Present(r) => r,
                    Found::Absent => return Ok(None),
                }
            }
        }
    } else {
        match search(t, &Value::Int(key), heap, kb, &mut Depth(0))? {
            Found::Present(r) => r,
            Found::Absent => return Ok(None),
        }
    };
    Ok(Some(slot))
}

/// S: whether the direct-mode fast paths run (always, outside test builds; a test seam sends every operation to
/// the flattened paths).
#[inline(always)]
pub(crate) fn direct_fast_paths_on() -> bool {
    #[cfg(test)]
    {
        !DIRECT_FAST_PATHS_OFF.with(std::cell::Cell::get)
    }
    #[cfg(not(test))]
    {
        true
    }
}

#[cfg(test)]
thread_local! {
    /// S: with it set, no direct-mode fast path runs (control seam).
    pub(crate) static DIRECT_FAST_PATHS_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// S: direct-mode removals and index writes (path probes).
    pub(crate) static DIRECT_REMOVES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    pub(crate) static DIRECT_SETS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// S: direct-mode removals of an absent key (transient `None` admission) and new keys placed in place.
    pub(crate) static DIRECT_REMOVES_ABSENT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    pub(crate) static DIRECT_SETS_NEW: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// S: the outcome of [`map_remove_int_direct`].
pub(crate) enum RemoveDirect<'a> {
    /// Not a map body whose index is in direct mode with an empty overflow tree: nothing was charged, read beyond the
    /// receiver, or changed; the caller runs [`map_remove_int_flat`] (which makes every receiver check in its order).
    NotDirect,
    /// The meter start (its base step) refused; nothing else happened.
    Start(CollError),
    /// The key is absent: the admission of the `None` result (no bytes) was checked and returned at once
    /// ([`Heap::admit_transient`]; nothing when the caller asked for no result admission).
    Absent(Meter<'a>, Result<(), CollError>),
    /// The search or the commit refused, or the key was removed: its value with the result reservation, exactly as
    /// [`map_remove_int_flat`]'s outcome.
    Done(
        Meter<'a>,
        Result<(Option<Value>, Option<Reservation>), CollError>,
    ),
}

/// S (direct-mode fast path): [`map_remove_int_flat`] for a map whose index is in direct mode and whose overflow
/// tree is empty, tested on the receiver's resolution before anything is charged (any other state: [`RemoveDirect::NotDirect`]).
/// Then, in [`map_remove_int_flat`]'s order: the meter start, the key's pre-walk, `h(live)·2` units, index position
/// `key` (a hit's stored key checked; one unit of key work); absent (the tree is empty, so nothing else is searched): the
/// `None` result's admission; present: `4·h(live) + 48` units, the result reservation, the generation, the unlink (the
/// position emptied, the slot made a hole), compaction when `holes > live + K0`, the advisory shrink test and shrink,
/// then the key's release.
#[allow(clippy::type_complexity)]
#[inline(always)]
pub(crate) fn map_remove_int_direct<'a>(
    heap: &mut Heap,
    mv: &Value,
    key: i64,
    kb: &mut KeyBudget,
    steps: &'a mut u64,
    limits: &'a crate::limits::Limits,
    result_bytes: Option<u64>,
) -> RemoveDirect<'a> {
    if !direct_fast_paths_on() {
        return RemoveDirect::NotDirect;
    }
    let Value::Obj(h) = mv else {
        return RemoveDirect::NotDirect;
    };
    let t = match heap.get(h) {
        Ok(o @ HObj::Map(_)) => match MapEntry::body(o) {
            Some(t) if t.direct() && t.root == NIL => t,
            _ => return RemoveDirect::NotDirect,
        },
        _ => return RemoveDirect::NotDirect,
    };
    let mut m = match Meter::start(steps, limits) {
        Ok(m) => m,
        Err(e) => return RemoveDirect::Start(e),
    };
    #[cfg(test)]
    {
        MAP_REMOVE_FLAT.with(|c| c.set(c.get() + 1));
        DIRECT_REMOVES.with(|c| c.set(c.get() + 1));
    }
    let hk = match prewalk_int(kb, &mut m) {
        Ok(x) => x,
        Err(e) => return RemoveDirect::Done(m, Err(e)),
    };
    let bound = avl_height_bound(t.live());
    if let Err(e) = m.units(bound.saturating_mul(hk.saturating_add(1))) {
        return RemoveDirect::Done(m, Err(e));
    }
    match t.direct_slot(key) {
        Err(e) => return RemoveDirect::Done(m, Err(e)),
        Ok(None) => {
            #[cfg(test)]
            DIRECT_REMOVES_ABSENT.with(|c| c.set(c.get() + 1));
            let r = match result_bytes {
                Some(_) => heap.admit_transient(0).map_err(CollError::from),
                None => Ok(()),
            };
            return RemoveDirect::Absent(m, r);
        }
        Ok(Some(_)) => {}
    }
    if let Err(e) = kb.charge(1) {
        return RemoveDirect::Done(m, Err(e));
    }
    #[cfg(all(test, not(pura_bench)))]
    super::tests::count(|c| {
        c.comparisons += 1;
        c.hash_hits += 1;
    });
    if let Err(e) = m.units(4 * bound + 48) {
        return RemoveDirect::Done(m, Err(e));
    }
    let res = match result_bytes {
        Some(b) => match heap.reserve(b) {
            Ok(r) => Some(r),
            Err(e) => return RemoveDirect::Done(m, Err(e.into())),
        },
        None => None,
    };
    let (t, g) = match tbl_mut::<MapEntry>(heap, h).and_then(|t| next_gen(t.gen).map(|g| (t, g))) {
        Ok(x) => x,
        Err(e) => {
            if let Some(res) = res {
                heap.unreserve(res);
            }
            return RemoveDirect::Done(m, Err(e));
        }
    };
    let e = t.unlink_hashed(key as usize);
    t.gen = g;
    if t.holes() > t.live() + K0 {
        t.compact();
    }
    let (cap, live) = (t.cap(), t.live());
    let shrink = cap >= 16 && live <= cap / 4;
    let MapEntry { key, value } = e;
    if shrink {
        shrink_table::<MapEntry>(heap, h);
    }
    key.release(heap);
    RemoveDirect::Done(m, Ok((Some(value), res)))
}

/// A refusal of [`map_remove_int_flat`] before its search: the receiver check of `coll_handle` (not an
/// object; an unresolvable handle or not a map) or the meter start.
pub(crate) enum RemoveIntRefusal {
    NotObj,
    NotMap,
    Start(CollError),
}

/// Where [`map_remove_int_flat`]'s search found the key.
#[derive(Clone, Copy)]
enum RemoveHit {
    Absent,
    /// In the hash index at position `pos`.
    Hashed(usize),
    /// In the overflow tree (its recorded path is in the caller's `path`).
    Tree,
}

/// `m.remove(key)` of an `Int` key for the compiled / fused map match (`native::map_remove_fused`), with
/// the receiver resolved once for its check and the search, and once, mutably, for the commit. In order, exactly as
/// before (`coll_handle`, `Meter::start`, then [`remove`] through its flattened `Int`-key form):
/// - the receiver: not an object ([`RemoveIntRefusal::NotObj`]), an unresolvable handle or not a map
///   ([`RemoveIntRefusal::NotMap`]); then the meter start (its base step; [`RemoveIntRefusal::Start`]);
/// - the map body (`Integrity` if missing), the key's pre-walk (one unit of key work, one work unit), `h(live)·2`
///   units, the hash-index probe (a hit charges one unit of key work), else the per-level tree search with its recorded
///   path (an empty tree is not searched: that search visits, compares and charges nothing and finds nothing);
/// - absent: the result's reservation (an object, no bytes);
/// - present: `4·h(live) + 48` units (`h` of the same live count), the result reservation before any change, the
///   generation, the unlink, compaction when `holes > live + K0`, the advisory shrink (entered only when its first test,
///   `cap ≥ 16` and `live ≤ cap/4`, holds on this resolution — `shrink_table` makes the same test on a resolution that
///   cannot fail where this one succeeded), then the key's release.
///
/// Returns the started meter with the outcome.
#[allow(clippy::type_complexity)]
#[inline(always)]
pub(crate) fn map_remove_int_flat<'a>(
    heap: &mut Heap,
    mv: &Value,
    key: i64,
    kb: &mut KeyBudget,
    steps: &'a mut u64,
    limits: &'a crate::limits::Limits,
    result_bytes: Option<u64>,
) -> Result<
    (
        Meter<'a>,
        Result<(Option<Value>, Option<Reservation>), CollError>,
    ),
    RemoveIntRefusal,
> {
    let Value::Obj(h) = mv else {
        return Err(RemoveIntRefusal::NotObj);
    };
    let o = match heap.get(h) {
        Ok(o @ HObj::Map(_)) => o,
        _ => return Err(RemoveIntRefusal::NotMap),
    };
    let mut m = Meter::start(steps, limits).map_err(RemoveIntRefusal::Start)?;
    #[cfg(test)]
    MAP_REMOVE_FLAT.with(|c| c.set(c.get() + 1));
    let mut path: Option<Path> = None;
    let searched: Result<(RemoveHit, u64), CollError> = 'search: {
        let Some(t) = MapEntry::body(o) else {
            break 'search Err(CollError::Integrity);
        };
        let hk = match prewalk_int(kb, &mut m) {
            Ok(x) => x,
            Err(e) => break 'search Err(e),
        };
        let bound = avl_height_bound(t.live());
        if let Err(e) = m.units(bound.saturating_mul(hk.saturating_add(1))) {
            break 'search Err(e);
        }
        match t.probe(key) {
            Err(e) => break 'search Err(e),
            Ok(Some((pos, _))) => {
                if let Err(e) = kb.charge(1) {
                    break 'search Err(e);
                }
                #[cfg(all(test, not(pura_bench)))]
                super::tests::count(|c| {
                    c.comparisons += 1;
                    c.hash_hits += 1;
                });
                break 'search Ok((RemoveHit::Hashed(pos), bound));
            }
            Ok(None) => {}
        }
        if t.root == NIL {
            break 'search Ok((RemoveHit::Absent, bound));
        }
        let p = path.insert(Path::new());
        match search_scalar::<MapEntry, Path, true>(t, p, kb, |e, _| match e {
            Value::Int(x) => Ok(key.cmp(x)),
            _ => Err(CollError::Integrity),
        }) {
            Err(e) => Err(e),
            Ok(Found::Present(_)) => Ok((RemoveHit::Tree, bound)),
            Ok(Found::Absent) => Ok((RemoveHit::Absent, bound)),
        }
    };
    let (hit, bound) = match searched {
        Ok(x) => x,
        Err(e) => return Ok((m, Err(e))),
    };
    let r = 'commit: {
        if let RemoveHit::Absent = hit {
            // An absent key's result is `None`: only the object, no bytes.
            break 'commit match result_bytes {
                Some(_) => heap
                    .reserve(0)
                    .map(|r| (None, Some(r)))
                    .map_err(CollError::from),
                None => Ok((None, None)),
            };
        }
        if let Err(e) = m.units(4 * bound + 48) {
            break 'commit Err(e);
        }
        let res = match result_bytes {
            Some(b) => match heap.reserve(b) {
                Ok(r) => Some(r),
                Err(e) => break 'commit Err(e.into()),
            },
            None => None,
        };
        let tg = tbl_mut::<MapEntry>(heap, h).and_then(|t| next_gen(t.gen).map(|g| (t, g)));
        let (t, g) = match (tg, hit, path.as_mut()) {
            (Ok(x), RemoveHit::Hashed(_), _) | (Ok(x), RemoveHit::Tree, Some(_)) => x,
            (Err(e), _, _) => {
                if let Some(res) = res {
                    heap.unreserve(res);
                }
                break 'commit Err(e);
            }
            (Ok(_), _, _) => {
                if let Some(res) = res {
                    heap.unreserve(res);
                }
                break 'commit Err(CollError::Integrity);
            }
        };
        let e = match (hit, path.as_mut()) {
            (RemoveHit::Tree, Some(p)) => {
                #[cfg(test)]
                MAP_REMOVE_TREE.with(|c| c.set(c.get() + 1));
                t.unlink(p)
            }
            (RemoveHit::Hashed(pos), _) => t.unlink_hashed(pos),
            _ => unreachable!("refused above"),
        };
        t.gen = g;
        if t.holes() > t.live() + K0 {
            t.compact();
        }
        let (cap, live) = (t.cap(), t.live());
        let shrink = cap >= 16 && live <= cap / 4;
        let MapEntry { key, value } = e;
        if shrink {
            shrink_table::<MapEntry>(heap, h);
        }
        key.release(heap);
        Ok((Some(value), res))
    };
    Ok((m, r))
}

/// F1: the outcome of [`search_int_lazy`].
enum IntHit {
    /// Found in the hash index at position `pos` (slot `slot`); no path was created.
    Hashed { pos: usize, slot: u32 },
    /// Not in the hash index: the overflow tree's outcome (its path is in the caller's `path`).
    Tree(Found),
}

/// F1: [`search`] of `Value::Int(key)` with a fresh path (`m = 0`, `hpos = NOPOS`, as [`find`] resets it),
/// except that the path is created (in `path`) only when the overflow tree is searched: the hash index first (a hit
/// charges one unit before its result is used and is reported with its position; a miss compares nothing), then the
/// per-level tree search with the same comparator, charges and recorded path.
#[inline(always)]
fn search_int_lazy<E: Entry>(
    t: &Table<E>,
    key: i64,
    kb: &mut KeyBudget,
    path: &mut Option<Path>,
) -> Result<IntHit, CollError> {
    if let Some((pos, slot)) = t.probe(key)? {
        kb.charge(1)?;
        #[cfg(all(test, not(pura_bench)))]
        super::tests::count(|c| {
            c.comparisons += 1;
            c.hash_hits += 1;
        });
        return Ok(IntHit::Hashed { pos, slot });
    }
    let p = path.insert(Path::new());
    let found = search_scalar::<E, Path, true>(t, p, kb, |e, _| match e {
        Value::Int(x) => Ok(key.cmp(x)),
        _ => Err(CollError::Integrity),
    })?;
    Ok(IntHit::Tree(found))
}

/// What [`map_set_int_flat`] did with an index write `c[key] = v` of an `Int` key.
pub(crate) enum MapSetInt {
    /// The receiver is a list: nothing was charged or changed; the value is handed back (the caller runs the list path).
    List(Value),
    /// The receiver's handle did not resolve, or it is neither a list nor a map (`index_set`'s kind check refuses with
    /// an integrity fault); nothing was charged or changed; the value is handed back.
    NotColl(Value),
    /// The map index write ran: the replaced value (`None` for a new key), or the refusal with the key (as a value)
    /// and the value handed back.
    Done(Result<Option<Value>, (CollError, Value, Value)>),
}

/// The pre-walk of an `Int` key: exactly [`prewalk`]'s scalar case (one unit of key work and one work unit).
#[inline(always)]
fn prewalk_int(kb: &mut KeyBudget, m: &mut Meter<'_>) -> Result<u64, CollError> {
    kb.charge(1)?;
    m.units(1)?;
    #[cfg(all(test, not(pura_bench)))]
    super::tests::count(|c| c.prewalk_nodes += 1);
    Ok(1)
}

/// Index write `c[key] = v` of an `Int` key (`index_set` after its register reads), with the receiver
/// resolved once, mutably, for the kind check, the search and the commit. Every check, charge and error of the former
/// path (`kind_of`, then [`insert`] through `map_set_int`: [`find`]'s pre-walk, units and search, then
/// [`insert_present`] or [`insert_absent`]) happens in the same order:
/// - the kind check (an unresolvable handle, a set or a non-collection: [`MapSetInt::NotColl`]; a list:
///   [`MapSetInt::List`]); the map body (`Integrity` if missing);
/// - the key's pre-walk (one unit of key work, one work unit), `h(live)·2` units, the hash-index probe (a hit charges one
///   unit of key work), else the per-level tree search with its recorded path (built in place only on a miss);
/// - present: two units, then the value replaced in place (the previous value returned to the caller);
/// - absent: the plan (from the headroom read before the resolution: a pure read of counts nothing changes before the
///   plan), then, for a plan that needs no maintenance and no new hash index (the in-place commit), the units,
///   the length bound and the commit on the same resolution with `install`'s settlement after it; every other plan
///   continues in [`insert_absent_planned`] exactly as [`insert_absent`] does.
///
/// The resolution cannot fail later than the former first one, and nothing between the former resolutions changes the
/// heap (only the step meter and the key budget), so the outcome, the charges and the refusals are those of the former
/// path.
///
/// Inlined into its callers (the typed map index write's owner runs it as its own body).
#[inline(always)]
pub(crate) fn map_set_int_flat(
    heap: &mut Heap,
    h: &Handle,
    key: i64,
    v: Value,
    kb: &mut KeyBudget,
    m: &mut Meter<'_>,
) -> MapSetInt {
    #[cfg(test)]
    MAP_SET_FLAT.with(|c| c.set(c.get() + 1));
    let room = heap.headroom();
    let o = match heap.get_mut_shared(h) {
        Ok(o) => o,
        Err(_) => return MapSetInt::NotColl(v),
    };
    let t = match o {
        HObj::Map(_) => match MapEntry::body_mut(o) {
            Some(t) => t,
            None => return MapSetInt::Done(Err((CollError::Integrity, Value::Int(key), v))),
        },
        HObj::List { .. } => return MapSetInt::List(v),
        _ => return MapSetInt::NotColl(v),
    };
    macro_rules! fail {
        ($e:expr) => {
            return MapSetInt::Done(Err(($e, Value::Int(key), v)))
        };
    }
    // S (direct-mode fast path): an index in direct mode with an empty overflow tree (tested on this resolution,
    // before any charge) looks the key up at index position `key` and skips the tree search (an empty tree visits,
    // compares and charges nothing, and leaves the path empty); the charges, refusals and order are unchanged.
    let direct = t.direct() && t.root == NIL && direct_fast_paths_on();
    #[cfg(test)]
    if direct {
        DIRECT_SETS.with(|c| c.set(c.get() + 1));
    }
    if let Err(e) = prewalk_int(kb, m) {
        fail!(e);
    }
    let n = t.live();
    if let Err(e) = m.units(avl_height_bound(n).saturating_mul(2)) {
        fail!(e);
    }
    let looked = if direct {
        t.direct_slot(key)
    } else {
        t.probe(key).map(|o| o.map(|(_, slot)| slot))
    };
    let hit = match looked {
        Err(e) => fail!(e),
        Ok(Some(slot)) => {
            if let Err(e) = kb.charge(1) {
                fail!(e);
            }
            #[cfg(all(test, not(pura_bench)))]
            super::tests::count(|c| {
                c.comparisons += 1;
                c.hash_hits += 1;
            });
            Some(slot)
        }
        Ok(None) => None,
    };
    // Present: `insert_present` of a map (two units; no result reservation for an index write).
    macro_rules! present {
        ($slot:expr) => {{
            if let Err(e) = m.units(2) {
                fail!(e);
            }
            let old = std::mem::replace(&mut t.entries.as_mut_slice()[$slot as usize].value, v);
            // The argument key is an `Int`: its release is a no-op.
            return MapSetInt::Done(Ok(Some(old)));
        }};
    }
    if let Some(slot) = hit {
        present!(slot);
    }
    // A hash-index miss: the per-level tree search with its recorded path (as `search_int_lazy`). L3: an empty
    // overflow tree (always so for the direct form) is not searched: that search visits, compares and charges nothing and
    // leaves the path as built, so the in-place commit uses the empty path and any other plan builds it.
    let mut path_buf: Option<Path> = None;
    if t.root != NIL {
        let path = path_buf.insert(Path::new());
        match search_scalar::<MapEntry, Path, true>(t, path, kb, |e, _| match e {
            Value::Int(x) => Ok(key.cmp(x)),
            _ => Err(CollError::Integrity),
        }) {
            Err(e) => fail!(e),
            Ok(Found::Present(slot)) => present!(slot),
            Ok(Found::Absent) => {}
        }
    }
    let (len, cap, cur_bits) = (t.len(), t.cap(), t.index_bits());
    let p = plan(t, room);
    #[cfg(all(test, not(pura_bench)))]
    super::tests::count(|c| c.plans.push(p));
    // `insert_absent_planned`'s in-place condition for an `Int` key: no maintenance and an index already installed
    // (with none, the plan installs one: `ix_bits = idx_bits(cap) > 0`).
    let in_place = matches!(p, Plan::None) && cur_bits > 0;
    #[cfg(test)]
    let in_place = in_place && !IN_PLACE_COMMIT_OFF.with(std::cell::Cell::get);
    if !in_place {
        let r = insert_absent_planned::<MapEntry>(
            heap,
            h,
            Value::Int(key),
            v,
            m,
            None,
            path_buf.get_or_insert_with(Path::new),
            Planned {
                n,
                len,
                cap,
                cur_bits,
                p,
            },
        );
        return MapSetInt::Done(r.map(|(ins, _)| match ins {
            Inserted::New => None,
            Inserted::Present(old) => old,
        }));
    }
    if let Err(e) = m.units(2 * avl_height_bound(n + 1) + 73) {
        fail!(e);
    }
    if n >= MAX_ELEMENTS {
        fail!(CollError::LengthExceeded);
    }
    #[cfg(test)]
    {
        IN_PLACE_COMMITS.with(|c| c.set(c.get() + 1));
        if direct {
            DIRECT_SETS_NEW.with(|c| c.set(c.get() + 1));
        }
    }
    let before = t.charge();
    let mut back: Option<(Value, Value)> = None;
    let out = match next_gen(t.gen) {
        Err(e) => {
            back = Some((Value::Int(key), v));
            Err(e)
        }
        Ok(g) => match t.append_linked(
            MapEntry::from_kv(Value::Int(key), v),
            path_buf.as_ref().unwrap_or(&EMPTY_PATH),
        ) {
            Ok(()) => {
                t.gen = g;
                Ok(())
            }
            Err((e, b)) => {
                back = Some(split(b));
                Err(e)
            }
        },
    };
    let after = t.charge();
    let err = match heap.settle_charge(before, after) {
        Err(e) => e.into(),
        Ok(()) => match out {
            Ok(()) => return MapSetInt::Done(Ok(None)),
            Err(e) => e,
        },
    };
    let (k, v) = back.unwrap_or((Value::Unit, Value::Unit));
    MapSetInt::Done(Err((err, k, v)))
}

/// `Set.insert` of an `Int` key: [`insert`] (no result reservation) with the same table resolution, pre-walk, units
/// and charges, the search through [`search_int_lazy`] (the path is built only on a hash-index miss), then the present
/// or absent continuation of [`insert`] — [`map_set_int_flat`]'s search for a set. On refusal
/// the key (as a value) and `Value::Unit` are handed back.
#[allow(clippy::type_complexity)]
pub(crate) fn set_insert_int(
    heap: &mut Heap,
    h: &Handle,
    key: i64,
    kb: &mut KeyBudget,
    m: &mut Meter<'_>,
) -> Result<(Inserted, Option<Reservation>), (CollError, Value, Value)> {
    #[cfg(test)]
    if SET_INSERT_FLAT_OFF.with(std::cell::Cell::get) {
        return insert::<Value>(heap, h, Value::Int(key), Value::Unit, kb, m, None);
    }
    #[cfg(test)]
    SET_INSERT_FLAT.with(|c| c.set(c.get() + 1));
    let k = Value::Int(key);
    let v = Value::Unit;
    let mut path = None;
    let r = (|| {
        let t = tbl::<Value>(heap, h)?;
        let hk = prewalk(&k, heap, kb, m)?;
        m.units(avl_height_bound(t.live()).saturating_mul(hk.saturating_add(1)))?;
        search_int_lazy(t, key, kb, &mut path)
    })();
    match (r, path.as_mut()) {
        (Err(e), _) => Err((e, k, v)),
        (Ok(IntHit::Hashed { slot, .. } | IntHit::Tree(Found::Present(slot))), _) => {
            insert_present::<Value>(heap, h, slot, k, v, m, None)
        }
        (Ok(IntHit::Tree(Found::Absent)), Some(p)) => {
            insert_absent::<Value>(heap, h, k, v, m, None, p)
        }
        (Ok(IntHit::Tree(Found::Absent)), None) => Err((CollError::Integrity, k, v)),
    }
}

/// Whether the `CollKey` set fast paths run (always, outside test builds; the test seam `SET_KEY_INT_OFF` restores the
/// generic member path, and `SET_KEY_INT_DIRECT_OFF` keeps the fast paths but without their direct-mode lookup).
#[inline(always)]
pub(crate) fn set_key_int_on() -> bool {
    #[cfg(test)]
    {
        !SET_KEY_INT_OFF.with(std::cell::Cell::get)
    }
    #[cfg(not(test))]
    {
        true
    }
}

#[inline(always)]
fn set_key_int_direct_on() -> bool {
    #[cfg(test)]
    {
        !SET_KEY_INT_DIRECT_OFF.with(std::cell::Cell::get)
    }
    #[cfg(not(test))]
    {
        true
    }
}

#[cfg(test)]
thread_local! {
    /// Test seams: `SET_KEY_INT_OFF` (every `CollKey` set operation takes the generic member path), `SET_KEY_INT_DIRECT_OFF`
    /// (the fast paths look keys up through the general probe).
    pub(crate) static SET_KEY_INT_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    pub(crate) static SET_KEY_INT_DIRECT_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Test counters: fast-path contains / insert, and those of them that took the direct-mode lookup.
    pub(crate) static SET_CONTAINS_INT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    pub(crate) static SET_CONTAINS_INT_DIRECT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    pub(crate) static SET_INSERT_INT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    pub(crate) static SET_INSERT_INT_DIRECT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// `Set.contains` of an `Int` key on the resolved set object `o` (the caller has checked its kind and charged
/// the operation's base step): exactly [`contains`] through [`lookup`] — the body (an integrity fault if absent), the
/// pre-walk, `h(live)·(hk+1)` units, then, with room for `h(live)` comparisons, the bounded search and its comparison
/// count, else the per-level search. A table in direct mode with an empty overflow tree looks the key up at index
/// position `key` ([`Table::direct_slot`]): what the bounded search does there (the probe's direct case, then a tree
/// of no levels), with the same comparison count (1 on a hit, 0 on a miss).
#[inline]
pub(crate) fn set_contains_int(
    o: &HObj,
    heap: &Heap,
    key: i64,
    kb: &mut KeyBudget,
    m: &mut Meter<'_>,
) -> Result<bool, CollError> {
    let t = <Value as Kind>::body(o).ok_or(CollError::Integrity)?;
    #[cfg(test)]
    SET_CONTAINS_INT.with(|c| c.set(c.get() + 1));
    let hk = prewalk_int(kb, m)?;
    let bound = avl_height_bound(t.live());
    m.units(bound.saturating_mul(hk.saturating_add(1)))?;
    if kb.room() >= bound {
        let (found, compared) = if t.direct() && t.root == NIL && set_key_int_direct_on() {
            #[cfg(test)]
            SET_CONTAINS_INT_DIRECT.with(|c| c.set(c.get() + 1));
            match t.direct_slot(key)? {
                Some(slot) => {
                    #[cfg(all(test, not(pura_bench)))]
                    super::tests::count(|c| {
                        c.comparisons += 1;
                        c.hash_hits += 1;
                    });
                    (Found::Present(slot), 1)
                }
                None => (Found::Absent, 0),
            }
        } else {
            search_int_bounded(t, key, bound)?
        };
        kb.charge(compared)?;
        return Ok(matches!(found, Found::Present(_)));
    }
    Ok(matches!(
        search(t, &Value::Int(key), heap, kb, &mut Depth(0))?,
        Found::Present(_)
    ))
}

/// `Set.insert` of an `Int` key (after the member's kind check and base step): [`set_insert_int`] with one
/// mutable resolution for the body, the search and the in-place commit — [`map_set_int_flat`]'s structure for a set.
/// The body (an integrity fault if absent), the pre-walk, `h(live)·2` units, the probe (in direct mode with an empty
/// overflow tree: index position `key`, [`Table::direct_slot`]); a hit charges one unit of key work and continues as
/// [`insert_present`] of a set (zero units, no reservation); a miss searches the overflow tree only if it is not empty
/// (an empty tree visits, compares and charges nothing and leaves the path empty), then, with no maintenance
/// and an installed index, the in-place commit of [`insert_absent_planned`] (its units, length bound, generation,
/// append, settlement), else [`insert_absent_planned`] itself. On refusal the key (as a value) and `Value::Unit` are
/// handed back, as [`set_insert_int`].
#[allow(clippy::type_complexity, clippy::too_many_lines)]
pub(crate) fn set_insert_int_flat(
    heap: &mut Heap,
    h: &Handle,
    key: i64,
    kb: &mut KeyBudget,
    m: &mut Meter<'_>,
) -> Result<Inserted, (CollError, Value, Value)> {
    #[cfg(test)]
    if SET_INSERT_FLAT_OFF.with(std::cell::Cell::get) {
        return insert::<Value>(heap, h, Value::Int(key), Value::Unit, kb, m, None).map(|(i, _)| i);
    }
    #[cfg(test)]
    {
        SET_INSERT_FLAT.with(|c| c.set(c.get() + 1));
        SET_INSERT_INT.with(|c| c.set(c.get() + 1));
    }
    let room = heap.headroom();
    let t = match tbl_mut::<Value>(heap, h) {
        Ok(t) => t,
        Err(e) => return Err((e, Value::Int(key), Value::Unit)),
    };
    macro_rules! fail {
        ($e:expr) => {
            return Err(($e, Value::Int(key), Value::Unit))
        };
    }
    let direct = t.direct() && t.root == NIL && set_key_int_direct_on();
    #[cfg(test)]
    if direct {
        SET_INSERT_INT_DIRECT.with(|c| c.set(c.get() + 1));
    }
    if let Err(e) = prewalk_int(kb, m) {
        fail!(e);
    }
    let n = t.live();
    if let Err(e) = m.units(avl_height_bound(n).saturating_mul(2)) {
        fail!(e);
    }
    let looked = if direct {
        t.direct_slot(key)
    } else {
        t.probe(key).map(|o| o.map(|(_, slot)| slot))
    };
    // Present: `insert_present` of a set (zero units, no result reservation; the `Int` key's release is a no-op).
    macro_rules! present {
        () => {{
            if let Err(e) = m.units(0) {
                fail!(e);
            }
            return Ok(Inserted::Present(None));
        }};
    }
    match looked {
        Err(e) => fail!(e),
        Ok(Some(_)) => {
            if let Err(e) = kb.charge(1) {
                fail!(e);
            }
            #[cfg(all(test, not(pura_bench)))]
            super::tests::count(|c| {
                c.comparisons += 1;
                c.hash_hits += 1;
            });
            present!();
        }
        Ok(None) => {}
    }
    let mut path_buf: Option<Path> = None;
    if t.root != NIL {
        let path = path_buf.insert(Path::new());
        match search_scalar::<Value, Path, true>(t, path, kb, |e, _| match e {
            Value::Int(x) => Ok(key.cmp(x)),
            _ => Err(CollError::Integrity),
        }) {
            Err(e) => fail!(e),
            Ok(Found::Present(_)) => present!(),
            Ok(Found::Absent) => {}
        }
    }
    let (len, cap, cur_bits) = (t.len(), t.cap(), t.index_bits());
    let p = plan(t, room);
    #[cfg(all(test, not(pura_bench)))]
    super::tests::count(|c| c.plans.push(p));
    // `insert_absent_planned`'s in-place condition for an `Int` key: no maintenance and an index already installed.
    let in_place = matches!(p, Plan::None) && cur_bits > 0;
    #[cfg(test)]
    let in_place = in_place && !IN_PLACE_COMMIT_OFF.with(std::cell::Cell::get);
    if !in_place {
        return insert_absent_planned::<Value>(
            heap,
            h,
            Value::Int(key),
            Value::Unit,
            m,
            None,
            path_buf.get_or_insert_with(Path::new),
            Planned {
                n,
                len,
                cap,
                cur_bits,
                p,
            },
        )
        .map(|(i, _)| i);
    }
    if let Err(e) = m.units(2 * avl_height_bound(n + 1) + 73) {
        fail!(e);
    }
    if n >= MAX_ELEMENTS {
        fail!(CollError::LengthExceeded);
    }
    #[cfg(test)]
    IN_PLACE_COMMITS.with(|c| c.set(c.get() + 1));
    let before = t.charge();
    let mut back: Option<(Value, Value)> = None;
    let out = match next_gen(t.gen) {
        Err(e) => {
            back = Some((Value::Int(key), Value::Unit));
            Err(e)
        }
        Ok(g) => match t.append_linked(
            <Value as Kind>::from_kv(Value::Int(key), Value::Unit),
            path_buf.as_ref().unwrap_or(&EMPTY_PATH),
        ) {
            Ok(()) => {
                t.gen = g;
                Ok(())
            }
            Err((e, b)) => {
                back = Some(split(b));
                Err(e)
            }
        },
    };
    let after = t.charge();
    let err = match heap.settle_charge(before, after) {
        Err(e) => e.into(),
        Ok(()) => match out {
            Ok(()) => return Ok(Inserted::New),
            Err(e) => e,
        },
    };
    let (k, v) = back.unwrap_or((Value::Unit, Value::Unit));
    Err((err, k, v))
}

/// Whether a direct-mode table compacts in one pass (always, outside test builds).
#[inline(always)]
fn direct_compact_on() -> bool {
    // (The flattened-path seam, which restores the former compaction with its relabel pass, also restores the three passes.)
    #[cfg(test)]
    {
        !DIRECT_COMPACT_OFF.with(std::cell::Cell::get) && map_flat_on()
    }
    #[cfg(not(test))]
    {
        true
    }
}

/// Whether the flattened `Int`-key map index write and removal run (always, outside test builds; a test seam
/// turns them off to compare with the generic paths).
#[inline(always)]
pub(crate) fn map_flat_on() -> bool {
    #[cfg(test)]
    {
        !MAP_FLAT_OFF.with(std::cell::Cell::get)
    }
    #[cfg(not(test))]
    {
        true
    }
}

// Dense in-place rebuild seam (test builds only: `true` makes a rebuild without holes take the general
// relabeling path) and its counter (rebuilds that took the dense path).
#[cfg(test)]
thread_local! {
    pub(crate) static DENSE_REBUILD_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    pub(crate) static DENSE_REBUILDS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

// Direct-mode seam (test builds only: `true` keeps every table in the hash mode) and counters.
#[cfg(test)]
thread_local! {
    pub(crate) static DIRECT_INDEX_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    pub(crate) static TO_DIRECT_INDEX: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    pub(crate) static DIRECT_PLACED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    pub(crate) static TO_HASH_INDEX_TRIED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    pub(crate) static TO_HASH_INDEX: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Treats every direct → hash conversion as not fitting (the restore path).
    pub(crate) static FORCE_DIRECT_NOFIT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// With `GET_FLAT_OFF`, the compiled / fused get takes [`get_int_in`]; `GET_FLAT` counts the flat body.
    pub(crate) static GET_FLAT_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    pub(crate) static GET_FLAT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
thread_local! {
    /// Test seam: with `MAP_FLAT_OFF`, an `Int`-key index write takes `kind_of` + the generic [`insert`], an `Int`-key
    /// compiled / fused removal takes `coll_handle` + the generic [`remove`], and compaction always relabels children.
    /// Counters: flattened index writes, flattened removals (and those that unlinked a tree key), compactions, child
    /// relabel passes skipped.
    pub(crate) static MAP_FLAT_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    pub(crate) static MAP_SET_FLAT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    pub(crate) static MAP_REMOVE_FLAT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    pub(crate) static MAP_REMOVE_TREE: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    pub(crate) static COMPACTIONS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Growths that installed the larger direct index (path probe).
    pub(crate) static LARGER_INDEX_GROWTHS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// With it set, growth installs the index of the former rule (control seam).
    pub(crate) static LARGER_INDEX_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Direct-mode compactions run in one pass (path probe).
    pub(crate) static DIRECT_COMPACTIONS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// With it set, a direct-mode table compacts with the general three passes (control seam).
    pub(crate) static DIRECT_COMPACT_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    pub(crate) static RELABEL_SKIPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Test seam: every new key of this thread goes to the overflow tree while the guard lives.
#[cfg(test)]
pub(crate) fn tree_only_guard() -> super::tests::TreeOnly {
    super::tests::TreeOnly::new()
}

#[cfg(test)]
thread_local! {
    /// Test seams: with `SET_INSERT_FLAT_OFF`, `set_insert_int` runs the generic insertion; with `IN_PLACE_COMMIT_OFF`,
    /// every new key goes through `Heap::install`. Counters: flattened set insertions, in-place commits, installs.
    pub(crate) static SET_INSERT_FLAT_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    pub(crate) static IN_PLACE_COMMIT_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    pub(crate) static SET_INSERT_FLAT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    pub(crate) static IN_PLACE_COMMITS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    pub(crate) static INSTALL_COMMITS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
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

/// Whether a growth plan may install the larger direct index ([`Table::wants_larger_index`]): an unclipped growth
/// (`Plan::Grow`) only. Its rebuild is paid by the constant per-insertion charge amortized over the at least
/// `max(⌈cap/4⌉, 4)` insertions between two growths, which also covers the rule's read-only pass over the slots; a
/// clipped growth (`Plan::GrowClipped`, the target capped by the element limit) charges its rebuild explicitly before
/// the work, a charge not sized for that pass, so it never takes the larger index. (A clipped growth needs a capacity
/// within `max(⌈cap/4⌉, 4)` of the element limit, whose index exponent is above `MAX_DBITS`, where the rule cannot
/// apply anyway; the restriction makes the charge argument independent of that.)
#[inline(always)]
pub(super) fn larger_index_plan(p: Plan) -> bool {
    matches!(p, Plan::Grow(_))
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
    let mut path = Path::new();
    let found = match find::<E>(heap, h, &k, kb, m, &mut path) {
        Ok(f) => f,
        Err(e) => return Err((e, k, v)),
    };
    match found {
        Found::Present(r) => insert_present::<E>(heap, h, r, k, v, m, result_bytes),
        Found::Absent => insert_absent::<E>(heap, h, k, v, m, result_bytes, &mut path),
    }
}

/// The rest of [`insert`] for a key found in slot `r`: the replacement's charge, the result reservation, the
/// value replacement (a map) and the release of the argument key.
#[allow(clippy::type_complexity)]
#[inline(always)]
fn insert_present<E: Kind>(
    heap: &mut Heap,
    h: &Handle,
    r: u32,
    k: Value,
    v: Value,
    m: &mut Meter<'_>,
    result_bytes: Option<u64>,
) -> Result<(Inserted, Option<Reservation>), (CollError, Value, Value)> {
    macro_rules! fail {
        ($e:expr) => {
            return Err(($e, k, v))
        };
    }
    let is_map = E::IS_MAP;
    {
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
        Ok((Inserted::Present(old), res))
    }
}

/// The rest of [`insert`] for an absent key (`path`: its search's recorded path): plan, charge, length bound,
/// admit, allocate, commit.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
#[inline(always)]
fn insert_absent<E: Kind>(
    heap: &mut Heap,
    h: &Handle,
    k: Value,
    v: Value,
    m: &mut Meter<'_>,
    result_bytes: Option<u64>,
    path: &mut Path,
) -> Result<(Inserted, Option<Reservation>), (CollError, Value, Value)> {
    // Absent: plan, charge, length bound, admit, allocate, commit.
    // A new key's result is `None` (an object, no bytes): the growth plan keeps the whole headroom. The
    // live count, length, capacity, index exponent and plan come from one resolution (the headroom is a pure read of
    // the heap's counts; nothing changes between the two former resolutions).
    let room = heap.headroom();
    let (n, len, cap, cur_bits, p) = match tbl::<E>(heap, h) {
        Ok(t) => (t.live(), t.len(), t.cap(), t.index_bits(), plan(t, room)),
        Err(e) => return Err((e, k, v)),
    };
    #[cfg(all(test, not(pura_bench)))]
    super::tests::count(|c| c.plans.push(p));
    insert_absent_planned::<E>(
        heap,
        h,
        k,
        v,
        m,
        result_bytes,
        path,
        Planned {
            n,
            len,
            cap,
            cur_bits,
            p,
        },
    )
}

/// What an absent key's insertion reads of its table before anything is charged (one resolution).
#[derive(Clone, Copy)]
struct Planned {
    n: u64,
    len: u64,
    cap: u64,
    cur_bits: u8,
    p: Plan,
}

/// The rest of [`insert_absent`] once its plan is known: the units, the length bound, the
/// result reservation, the hash index, the in-place commit or the admitted, installed one.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
#[inline(always)]
fn insert_absent_planned<E: Kind>(
    heap: &mut Heap,
    h: &Handle,
    k: Value,
    v: Value,
    m: &mut Meter<'_>,
    result_bytes: Option<u64>,
    path: &mut Path,
    pl: Planned,
) -> Result<(Inserted, Option<Reservation>), (CollError, Value, Value)> {
    macro_rules! fail {
        ($e:expr) => {
            return Err(($e, k, v))
        };
    }
    let Planned {
        n,
        len,
        cap,
        cur_bits,
        p,
    } = pl;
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
    // The hash index this insertion installs (exponent; 0: none), best effort: an `Int`-keyed table gets an index at
    // its first growth (or, already having capacity, at its first `Int` key) and a larger one whenever growth raises
    // `idx_bits(cap)`. If its bytes cannot be admitted or allocated the slot plan proceeds exactly as without it
    // (the current index, if any, is kept and relabeled). It never changes the plan or any step charge.
    let indexed = cur_bits > 0 || matches!(k, Value::Int(_));
    let mut ix_bits = match p {
        // A larger exponent always fits (proved in `fits`'s monotonicity); the read-only check enforces it anyway, so
        // a re-layout can never be asked to move a key out of the hash index.
        Plan::Grow(c) | Plan::GrowClipped(c) if indexed => match tbl::<E>(heap, h) {
            Ok(t) if idx_bits(c) > cur_bits && (cur_bits == 0 || t.fits(idx_bits(c))) => {
                idx_bits(c)
            }
            _ => 0,
        },
        Plan::None | Plan::Compact | Plan::FallbackCompact if indexed && cur_bits == 0 => {
            idx_bits(cap)
        }
        _ => 0,
    };
    if ix_bits <= cur_bits {
        ix_bits = 0;
    }
    // A new key that needs no maintenance and no new hash index (the common insertion) is committed in place.
    // Through `Heap::install` it would take a zero-byte admission (`admit_bytes(0)` cannot refuse: 0 never exceeds the
    // headroom), allocate nothing, and settle the stored charge after the commit. The same resolution, commit, hand-back
    // of the entry and post-commit settlement (`Heap::settle_charge`: `install`'s with nothing admitted) run here,
    // with the same errors in the same precedence (a settlement fault before the commit's own error).
    let in_place = matches!(p, Plan::None) && ix_bits == 0;
    #[cfg(test)]
    let in_place = in_place && !IN_PLACE_COMMIT_OFF.with(std::cell::Cell::get);
    if in_place {
        #[cfg(test)]
        IN_PLACE_COMMITS.with(|c| c.set(c.get() + 1));
        let mut back: Option<(Value, Value)> = None;
        let r: Result<(u64, u64, Result<(), CollError>), CollError> = match tbl_mut::<E>(heap, h) {
            Err(e) => {
                back = Some((k, v));
                Err(e)
            }
            Ok(t) => {
                let before = t.charge();
                let out = match next_gen(t.gen) {
                    Err(e) => {
                        back = Some((k, v));
                        Err(e)
                    }
                    Ok(g) => match t.append_linked(E::from_kv(k, v), path) {
                        Ok(()) => {
                            t.gen = g;
                            Ok(())
                        }
                        Err((e, b)) => {
                            back = Some(split(b));
                            Err(e)
                        }
                    },
                };
                Ok((before, t.charge(), out))
            }
        };
        let err = match r {
            Ok((before, after, out)) => match heap.settle_charge(before, after) {
                Err(e) => e.into(),
                Ok(()) => match out {
                    Ok(()) => return Ok((Inserted::New, res)),
                    Err(e) => e,
                },
            },
            Err(e) => e,
        };
        let (k, v) = back.unwrap_or((Value::Unit, Value::Unit));
        if let Some(res) = res {
            heap.unreserve(res);
        }
        return Err((err, k, v));
    }
    #[allow(clippy::type_complexity)]
    let (adm, bufs, ni): (
        ByteAdmission,
        Option<(AccountedBuf<E>, AccountedBuf<Node>)>,
        Option<AccountedBuf<IndexSlot>>,
    ) = match p {
        Plan::Refuse => {
            rollback_res(heap, res);
            fail!(CollError::ByteLimit)
        }
        Plan::Grow(c) | Plan::GrowClipped(c) => {
            let bytes = c.saturating_mul(slot_bytes::<E>());
            // The larger direct index first (an unclipped growth only), when it is what direct mode needs now;
            // refused, the index of the former rule (refusing an admission changes nothing).
            let larger = larger_index_plan(p)
                && ix_bits > 0
                && matches!(tbl::<E>(heap, h), Ok(t) if t.wants_larger_index(ix_bits));
            let wide = larger
                .then(|| {
                    heap.admit_bytes(bytes.saturating_add(idx_bytes(ix_bits + 1)))
                        .ok()
                })
                .flatten();
            if wide.is_some() {
                ix_bits += 1;
                #[cfg(test)]
                LARGER_INDEX_GROWTHS.with(|c| c.set(c.get() + 1));
            }
            let with_ix = wide.or_else(|| {
                (ix_bits > 0)
                    .then(|| {
                        heap.admit_bytes(bytes.saturating_add(idx_bytes(ix_bits)))
                            .ok()
                    })
                    .flatten()
            });
            let adm = match with_ix {
                Some(a) => a,
                None => {
                    ix_bits = 0;
                    match heap.admit_bytes(bytes) {
                        Ok(a) => a,
                        Err(e) => {
                            rollback_res(heap, res);
                            fail!(e.into())
                        }
                    }
                }
            };
            // GIP: the new node buffer and the hash index are built first; the entry buffer then grows in
            // place (`try_reserve_exact` on the live buffer: a large buffer is remapped by the allocator, not copied,
            // so the old and new entry storage never coexist). That is the last fallible step and leaves the buffer
            // intact on refusal, so every refusal still changes nothing. The admission is unchanged: it charges the
            // new storage as if it coexisted with the old.
            let tok = heap.token_for(&adm);
            let nn = alloc_buf::<Node>(c, &tok, heap, 1);
            let ni = match &nn {
                Ok(_) => (ix_bits > 0)
                    .then(|| alloc_index(ix_bits, &tok, 4).ok())
                    .flatten(),
                Err(()) => None,
            };
            let grown = nn.is_ok() && regrow_entries::<E>(heap, h, c, &tok).is_ok();
            match nn {
                Ok(nn) if grown => (adm, Some((AccountedBuf::new(), nn)), ni),
                nn => {
                    // Drop whatever was obtained; cancel the admission and the reservation, in reverse order.
                    drop((nn, ni));
                    heap.cancel(adm);
                    rollback_res(heap, res);
                    fail!(CollError::Storage)
                }
            }
        }
        _ => {
            let with_ix = (ix_bits > 0)
                .then(|| heap.admit_bytes(idx_bytes(ix_bits)).ok())
                .flatten();
            match with_ix {
                Some(a) => {
                    let ni = alloc_index(ix_bits, &heap.token_for(&a), 4).ok();
                    (a, None, ni)
                }
                None => match heap.admit_bytes(0) {
                    Ok(a) => (a, None, None),
                    Err(e) => {
                        rollback_res(heap, res);
                        fail!(e.into())
                    }
                },
            }
        }
    };
    #[cfg(test)]
    INSTALL_COMMITS.with(|c| c.set(c.get() + 1));
    let entry_holder = std::cell::Cell::new(Some((k, v)));
    let out = heap.install(h, adm, |payload, tok| -> Result<_, CollError> {
        let t = E::body_mut(payload).ok_or(CollError::Integrity)?;
        let g = next_gen(t.gen)?;
        let old = match (p, bufs) {
            (Plan::None, _) => (None, ni.map(|ni| t.attach_index(ni, tok))),
            (Plan::Compact | Plan::FallbackCompact, _) => {
                t.compact();
                t.replay(path);
                (None, ni.map(|ni| t.attach_index(ni, tok)))
            }
            (Plan::Grow(c) | Plan::GrowClipped(c), Some((_, nn))) => {
                // Checked before any change: the entry buffer's physical capacity was raised to `c` above.
                if t.entries.physical() < c || u64::from(nn.admitted()) < c {
                    return Err(CollError::Integrity);
                }
                let old = t.rebuild_in_place(c, nn, ni, tok);
                t.replay(path);
                (Some(old), None)
            }
            _ => return Err(CollError::Integrity),
        };
        let (k, v) = entry_holder.take().expect("entry moved once");
        if let Err((e, back)) = t.append_linked(E::from_kv(k, v), path) {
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

/// GIP: raises the physical capacity of the entry buffer of the live table `h` to `c` elements under this
/// operation's admission token (test seam: refusal at stage 0, the stage of the former new entry buffer). On `Err` the
/// buffer is unchanged. The admitted capacity is not changed here (only inside `Heap::install`, by the rebuild).
fn regrow_entries<E: Kind>(
    heap: &mut Heap,
    h: &Handle,
    c: u64,
    tok: &CapacityToken,
) -> Result<(), ()> {
    #[cfg(all(test, not(pura_bench)))]
    if super::tests::refuse_stage(0) {
        return Err(());
    }
    let t = tbl_mut::<E>(heap, h).map_err(|_| ())?;
    crate::rheap::Body::try_reserve_physical(&mut t.entries, c, tok)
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
    let n = tbl::<E>(heap, h)?.live();
    remove_found::<E>(heap, h, found, path, n, m, result_bytes)
}

/// The rest of [`remove`] once the key's search is done (`found`, its `path`, the table's live count `n` before the
/// removal): the absent result's reservation, or the removal's charge, the result reservation (before any change),
/// the unlink, compaction and advisory shrink.
fn remove_found<E: Kind>(
    heap: &mut Heap,
    h: &Handle,
    found: Found,
    mut path: Path,
    n: u64,
    m: &mut Meter<'_>,
    result_bytes: Option<u64>,
) -> Result<(Option<Value>, Option<Reservation>), CollError> {
    remove_found_with::<E>(heap, h, found, n, m, result_bytes, |t| t.unlink(&mut path))
}

/// [`remove_found`] with the unlink of the found key given as `unlink` (F1: a key found in the hash index is
/// unlinked from it without a recorded path).
fn remove_found_with<E: Kind>(
    heap: &mut Heap,
    h: &Handle,
    found: Found,
    n: u64,
    m: &mut Meter<'_>,
    result_bytes: Option<u64>,
    unlink: impl FnOnce(&mut Table<E>) -> E,
) -> Result<(Option<Value>, Option<Reservation>), CollError> {
    let Found::Present(_) = found else {
        // An absent key's result is `None`: only the object, no bytes.
        let res = match result_bytes {
            Some(_) => Some(heap.reserve(0)?),
            None => None,
        };
        return Ok((None, res));
    };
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
    let e = unlink(t);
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
    let Ok(t) = tbl_mut::<E>(heap, h) else { return };
    let (cap, live) = (t.cap(), t.live());
    if cap < 16 || live > cap / 4 {
        return;
    }
    let c = (2 * live).max(4);
    let mut ix_bits = t.shrink_index_bits_for_direct(c);
    let bytes = c * slot_bytes::<E>();
    let with_ix = (ix_bits > 0)
        .then(|| heap.admit_bytes(bytes + idx_bytes(ix_bits)).ok())
        .flatten();
    let adm = match with_ix {
        Some(a) => a,
        None => {
            ix_bits = 0;
            let Ok(a) = heap.admit_bytes(bytes) else {
                #[cfg(all(test, not(pura_bench)))]
                super::tests::count(|x| x.shrink_refused += 1);
                return;
            };
            a
        }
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
    let ni = (ix_bits > 0)
        .then(|| alloc_index(ix_bits, &tok, 5).ok())
        .flatten();
    if let Ok(Some(old)) = heap.install(h, adm, |p, tok| {
        E::body_mut(p).map(|t| t.rebuild_into(ne, nn, ni, tok))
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
            index: t.index.detach(tok),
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
        for x in b.entries.into_items().into_iter().rev() {
            if !x.is_hole_entry() {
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
    let (len, live, holes, ix_bits) = {
        let t = tbl::<E>(heap, h)?;
        (t.len(), t.live(), t.holes(), t.index_bits())
    };
    let rho = if E::IS_MAP { 3 } else { 2 };
    m.units(
        7 + 2 * len
            + (2 * rho - 1) * live
            + 16 * holes
            + 14 * live.saturating_sub(holes)
            + 6 * holes.saturating_sub(live),
    )?;
    // The hash index is copied verbatim (same exponent): its bytes are part of the clone's admission.
    let bytes = len
        .checked_mul(slot_bytes::<E>())
        .and_then(|b| b.checked_add(header::<E>()))
        .and_then(|b| b.checked_add(idx_bytes(ix_bits)))
        .ok_or(CollError::ByteLimit)?;
    let r = heap.reserve(bytes)?;
    let ix = (ix_bits > 0).then_some((ix_bits, false));
    let mut body = match new_body_ix::<E>(len, ix, &heap.token_for_reservation(&r)) {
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
                    let t = tbl::<E>(heap, h)?;
                    let e = t.entries.as_slice().get(slot).ok_or(CollError::Integrity)?;
                    Ok((e.hole_like(), node))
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
            let b = &mut body[0];
            for s in t.index.as_slice() {
                assert!(b.index.push_within(*s).is_ok());
            }
            b.index.owner = t.index.owner;
            b.nodes.owner = t.nodes.owner;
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
    // A set of `Int` elements gets a hash index, best effort: without room for it the set is built as without one.
    let first_int = count > 0
        && matches!(
            heap.get(list)?,
            HObj::List { items, .. } if matches!(items.get(0), Some(Value::Int(_)))
        );
    let ix_bits = if first_int { idx_bits(count) } else { 0 };
    let (r, ix) = match (ix_bits > 0)
        .then(|| heap.reserve(bytes.saturating_add(idx_bytes(ix_bits))).ok())
        .flatten()
    {
        Some(r) => (r, Some((ix_bits, true))),
        None => (heap.reserve(bytes)?, None),
    };
    let mut body = match new_body_ix::<Value>(count, ix, &heap.token_for_reservation(&r)) {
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
                path.hpos = NOPOS;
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
        let mut ix_bits = body[0].shrink_index_bits_for_direct(c);
        let bytes = c * slot_bytes::<Value>();
        let with_ix = (ix_bits > 0)
            .then(|| heap.admit_bytes(bytes + idx_bytes(ix_bits)).ok())
            .flatten();
        let adm = match with_ix {
            Some(a) => Some(a),
            None => {
                ix_bits = 0;
                heap.admit_bytes(bytes).ok()
            }
        };
        if let Some(adm) = adm {
            let tok = heap.token_for(&adm);
            if let (Ok(ne), Ok(nn)) = (
                alloc_buf::<Value>(c, &tok, heap, 2),
                alloc_buf::<Node>(c, &tok, heap, 3),
            ) {
                let ni = (ix_bits > 0)
                    .then(|| alloc_index(ix_bits, &tok, 5).ok())
                    .flatten();
                drop(body[0].rebuild_into(ne, nn, ni, &tok));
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
