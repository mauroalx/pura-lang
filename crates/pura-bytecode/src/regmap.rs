//! A persistent sparse map from register indices to abstract values, for the verifier's dataflow states.
//!
//! The verifier analyzes a function by basic blocks: it keeps a state only at the entry of each block, processes the
//! instructions of a block on one transient working state, and stores exit states into the entries of the successor
//! blocks (the read/type pass rebuilds the state of every instruction by replaying its block). A [`RegMap`] is that
//! state: a chain of single-register changes (`Delta` nodes) over a sorted base vector; a clone is a reference-count
//! bump, so a block's entry state and its working state share their structure.
//!
//! - A **uniquely owned** base (the working state, once it no longer shares anything) is updated in place, growing by
//!   an explicit policy (half again, at least 4 entries) when full; an insertion that would move more than
//!   [`FLATTEN_AFTER`] entries is chained instead, so the cost does not depend on the order of the writes.
//! - A **shared** state is changed by chaining; after [`FLATTEN_AFTER`] changes the chain is flattened into a new,
//!   uniquely owned base (one copy, with room for the change that caused it). This bounds a lookup's length and a
//!   chain's depth (dropping one never recurses deeply).
//! - A **join** ([`RegMap::meet_into`]) materializes both sides and meets them over effective states: a register absent
//!   from a map stands for its baseline value if it has one (for the verifier, a parameter register and its declared
//!   type), and for "absent" otherwise; a register without a baseline present on one side only is dropped (an
//!   intersection). The merge is walked twice: once to count the result and compare it with the current state (no
//!   allocation), and, only if the state changes, once more into a vector allocated with exactly the counted length,
//!   which is stored as it is (no growth, no shrinking copy).
//!
//! Every cost and every allocation is known before the operation: the work ([`RegMap::insert_cost`],
//! [`RegMap::meet_cost`]), the storage an insertion allocates while it runs ([`RegMap::insert_alloc_bound`]), the
//! temporaries a join materializes ([`RegMap::meet_temp_bound`]) and the size of the state it stores (passed to the
//! caller before the allocation). The storage a map has allocated and still holds is counted as it changes
//! ([`RegMap::fresh`], [`RegMap::take_fresh`]): the capacity of every base and every node it created, in units of one
//! entry, less what a flattening frees (the chain it replaces, when no other state shares it). It never
//! underestimates what the map holds, provided the state it was cloned from stays alive while it is changed (the
//! verifier changes a working state only while the block entry state it was cloned from is held, unchanged, by the
//! table of entry states: joins replace entry states only after the block's last insertion). The map is keyed by the register numbers actually written, never by a register count or magnitude, so its size stays
//! proportional to the code.

use std::rc::Rc;

/// The most changes a chain holds before it is flattened into a new base vector.
pub(crate) const FLATTEN_AFTER: u32 = 32;

/// The size of one register entry: the unit in which retained state is counted.
pub(crate) fn entry_bytes<V>() -> usize {
    std::mem::size_of::<(u32, V)>().max(1)
}

/// One allocated node (its reference counts and the node itself), in entries (rounded up): what a delta costs, and
/// what a base costs on top of its entries.
pub(crate) fn node_entries<V>() -> usize {
    (2 * std::mem::size_of::<usize>() + std::mem::size_of::<Node<V>>()).div_ceil(entry_bytes::<V>())
}

/// The capacity a full base grows to: half again, at least four entries (an explicit policy, so the growth is known
/// before it happens).
pub(crate) fn grown(capacity: usize) -> usize {
    capacity + (capacity / 2).max(4)
}

enum Node<V> {
    /// A complete state: entries sorted by register, each register once.
    Base(Vec<(u32, V)>),
    /// `parent` with register `reg` set to `val`; `depth` counts the changes since the base (1 for the first).
    Delta {
        reg: u32,
        val: V,
        parent: Rc<Node<V>>,
        depth: u32,
    },
}

/// A persistent sparse map `register → V`. Cloning is O(1); [`RegMap::len`] is the number of registers present.
pub(crate) struct RegMap<V> {
    node: Option<Rc<Node<V>>>,
    len: usize,
    /// Storage this map has allocated since it was created, cloned or last asked ([`RegMap::take_fresh`]) and still
    /// holds, in entries: the allocated capacity of its bases and its nodes, what storing it would newly retain beyond
    /// the state it was cloned from. A flattening subtracts the chain it frees.
    fresh: usize,
}

impl<V> Clone for RegMap<V> {
    /// Shares the state; the clone has allocated nothing yet.
    fn clone(&self) -> Self {
        RegMap {
            node: self.node.clone(),
            len: self.len,
            fresh: 0,
        }
    }
}

impl<V: Copy + PartialEq> RegMap<V> {
    pub(crate) fn new() -> Self {
        RegMap {
            node: None,
            len: 0,
            fresh: 0,
        }
    }

    /// The number of changes chained over the base (0 for a base or an empty map).
    fn depth(&self) -> u32 {
        match self.node.as_deref() {
            Some(Node::Delta { depth, .. }) => *depth,
            _ => 0,
        }
    }

    /// The entries allocated since the last call (or since creation or cloning) and still held, and restarts the count.
    pub(crate) fn take_fresh(&mut self) -> usize {
        std::mem::take(&mut self.fresh)
    }

    /// The entries allocated since the last [`RegMap::take_fresh`] (or since creation or cloning) and still held, without
    /// restarting.
    pub(crate) fn fresh(&self) -> usize {
        self.fresh
    }

    /// The most storage [`RegMap::insert`] of register `r` allocates while it runs, in entries, known before it is done:
    /// a new node; a grown base (its whole new buffer, which coexists with the old one while the entries are copied);
    /// or a flattening (a node, the new base with room for the change, and the list of the chain's changes, which
    /// coexists with it). Nothing when a uniquely owned base takes the write in place without growing.
    pub(crate) fn insert_alloc_bound(&self, r: u32) -> usize {
        let node = node_entries::<V>();
        match self.node.as_ref() {
            None => node + 1,
            Some(rc) => match &**rc {
                Node::Base(entries) if Rc::strong_count(rc) == 1 && Rc::weak_count(rc) == 0 => {
                    match entries.binary_search_by_key(&r, |e| e.0) {
                        Ok(_) => 0,
                        Err(i) if entries.len() - i <= FLATTEN_AFTER as usize => {
                            if entries.len() == entries.capacity() {
                                grown(entries.capacity())
                            } else {
                                0
                            }
                        }
                        // Chained (see `insert`): one node.
                        Err(_) => node,
                    }
                }
                _ if self.depth() + 1 < FLATTEN_AFTER => node,
                // A flattening: the base and the chain copied, with room for this change, and the chain's changes.
                _ => node + self.len + self.depth() as usize + 1 + self.depth() as usize,
            },
        }
    }

    /// The entries a [`RegMap::materialize_cost`]-style traversal of this map visits: its base plus its chain.
    pub(crate) fn materialize_cost(&self) -> u64 {
        self.len as u64 + u64::from(self.depth())
    }

    /// The work [`RegMap::insert`] of register `r` will do, known before it is done: 1, plus every entry it copies (a
    /// flattening) or shifts (an in-place insertion into a uniquely owned base).
    pub(crate) fn insert_cost(&self, r: u32) -> u64 {
        match self.node.as_ref() {
            None => 1,
            Some(rc) => match &**rc {
                Node::Base(entries) if Rc::strong_count(rc) == 1 && Rc::weak_count(rc) == 0 => {
                    match entries.binary_search_by_key(&r, |e| e.0) {
                        Ok(_) => 1,
                        Err(i) if entries.len() - i <= FLATTEN_AFTER as usize => {
                            // A full base is reallocated first: every entry is copied once.
                            let regrow = if entries.len() == entries.capacity() {
                                entries.len() as u64
                            } else {
                                0
                            };
                            1 + (entries.len() - i) as u64 + regrow
                        }
                        // Chained (see `insert`): a base has no chain, so this change does not flatten.
                        Err(_) => 1,
                    }
                }
                _ if self.depth() + 1 < FLATTEN_AFTER => 1,
                // A flattening copies the base and the chain, then inserts (at most every entry shifts once more).
                _ => 1 + 2 * self.materialize_cost(),
            },
        }
    }

    /// The number of registers present.
    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// The value of register `r`, if present: the most recent change of `r` in the chain, else the base's entry.
    pub(crate) fn get(&self, r: u32) -> Option<V> {
        let mut cur = self.node.as_deref()?;
        loop {
            match cur {
                Node::Delta {
                    reg, val, parent, ..
                } => {
                    if *reg == r {
                        return Some(*val);
                    }
                    cur = parent;
                }
                Node::Base(entries) => {
                    return entries
                        .binary_search_by_key(&r, |e| e.0)
                        .ok()
                        .map(|i| entries[i].1);
                }
            }
        }
    }

    /// Sets register `r` to `v`.
    pub(crate) fn insert(&mut self, r: u32, v: V) {
        // A uniquely owned base is updated in place: no state shares it, so no earlier version needs to survive. An
        // insertion that would shift more than `FLATTEN_AFTER` entries is chained instead (one copy every
        // `FLATTEN_AFTER` changes costs less than a shift every change), so the cost does not depend on the order in
        // which registers are first written.
        if let Some(Node::Base(entries)) = self.node.as_mut().and_then(Rc::get_mut) {
            match entries.binary_search_by_key(&r, |e| e.0) {
                Ok(i) => {
                    entries[i].1 = v;
                    return;
                }
                Err(i) if entries.len() - i <= FLATTEN_AFTER as usize => {
                    if entries.len() == entries.capacity() {
                        let before = entries.capacity();
                        entries.reserve_exact(grown(before) - entries.len());
                        self.fresh += entries.capacity() - before;
                    }
                    entries.insert(i, (r, v));
                    self.len += 1;
                    return;
                }
                Err(_) => {}
            }
        }
        let present = self.get(r).is_some();
        let depth = match self.node.as_deref() {
            Some(Node::Delta { depth, .. }) => *depth,
            _ => 0,
        };
        let next = match self.node.take() {
            None => {
                let entries = vec![(r, v)];
                self.fresh += node_entries::<V>() + entries.capacity();
                Node::Base(entries)
            }
            Some(parent) if depth + 1 < FLATTEN_AFTER => {
                self.fresh += node_entries::<V>();
                Node::Delta {
                    reg: r,
                    val: v,
                    parent,
                    depth: depth + 1,
                }
            }
            Some(parent) => {
                // Room for this change is reserved with the copy, so the insertion never reallocates it.
                let mut entries = materialize(&parent, 1);
                match entries.binary_search_by_key(&r, |e| e.0) {
                    Ok(i) => entries[i].1 = v,
                    Err(i) => entries.insert(i, (r, v)),
                }
                // The replaced chain is freed (below) as far as no other state shares it: what this map created since
                // it was cloned is on top of the chain, so the storage freed is at most what it counted.
                let freed = unshared_storage(&parent);
                self.fresh =
                    self.fresh.saturating_sub(freed) + node_entries::<V>() + entries.capacity();
                Node::Base(entries)
            }
        };
        self.node = Some(Rc::new(next));
        if !present {
            self.len += 1;
        }
    }

    /// The entries, sorted by register.
    fn entries(&self) -> Vec<(u32, V)> {
        self.node
            .as_deref()
            .map_or_else(Vec::new, |n| materialize(n, 0))
    }

    /// The work [`RegMap::meet_into`] of `incoming` into a state `self` may do, known before it is done: both sides
    /// materialized, the merge walked to count the result and compare it with this side's canonical form (which walks
    /// this side once more), and walked again to build the result. Each step of a walk does at most one meet (with the
    /// other side's value or with a register's baseline), so a register met with its baseline costs no more than any
    /// other.
    pub(crate) fn meet_cost(&self, incoming: &Self) -> u64 {
        1 + 3 * (self.materialize_cost() + incoming.materialize_cost()) + self.len as u64
    }

    /// The most temporary storage [`RegMap::meet_into`] of `incoming` into `self` allocates before the result, in
    /// entries: each side materialized (at most its entries plus its chain) and the list of its chain's changes.
    pub(crate) fn meet_temp_bound(&self, incoming: &Self) -> u64 {
        let side = |m: &Self| m.materialize_cost() + u64::from(m.depth());
        side(self) + side(incoming)
    }

    /// Meets `incoming` into `slot` over **effective** states. A register absent from a map stands for its implicit
    /// baseline value `base(r)` when it has one (a parameter register: its declared type), and for "absent" otherwise.
    /// So, for every register: present on both sides → `meet` of the two values; present on one side only → `meet`
    /// with the other side's baseline value if it has one, else dropped (absent on one path); absent on both → stays
    /// absent (its baseline, unchanged). A state built by a join stores no entry equal to its baseline, and `slot` is
    /// replaced only if its effective state changes (comparing canonical forms; an unchanged slot keeps its
    /// representation, which may hold baseline-equal entries written by the code). `None` (not yet reached) adopts
    /// `incoming`. Returns whether `slot` changed and how many one-sided baseline registers were met; the result never
    /// holds more entries than both sides together.
    ///
    /// `charge` is called before anything beyond the materialized sides (bounded by [`RegMap::meet_temp_bound`]) is
    /// done, and an error from it leaves `slot` unchanged and is returned: with [`JoinCharge::BaselineMet`] after the
    /// counting walk, before the state is replaced or a result built, and with [`JoinCharge::Result`] before the
    /// result's storage is allocated.
    pub(crate) fn meet_into<E>(
        slot: &mut Option<Self>,
        incoming: &Self,
        meet: impl Fn(V, V) -> V,
        base: impl Fn(u32) -> Option<V>,
        mut charge: impl FnMut(JoinCharge) -> Result<(), E>,
    ) -> Result<(bool, usize), E> {
        let Some(cur) = slot else {
            *slot = Some(incoming.clone());
            return Ok((true, 0));
        };
        if let (Some(a), Some(b)) = (&cur.node, &incoming.node) {
            if Rc::ptr_eq(a, b) {
                return Ok((false, 0)); // the same state
            }
        }
        let mine = cur.entries();
        let theirs = incoming.entries();
        // First walk: count the result and compare it with this side's canonical form, allocating nothing.
        let mut canonical = mine.iter().copied().filter(|&(r, v)| base(r) != Some(v));
        let mut count = 0usize;
        let mut same = true;
        let one_sided = merge(&mine, &theirs, &meet, &base, |e| {
            count += 1;
            if same && canonical.next() != Some(e) {
                same = false;
            }
        });
        charge(JoinCharge::BaselineMet(one_sided))?;
        if same && canonical.next().is_none() {
            return Ok((false, one_sided));
        }
        if count == 0 {
            cur.len = 0;
            cur.node = None;
            return Ok((true, one_sided));
        }
        // Admitted before it is allocated, then built with exactly its entries: the result may be much smaller than
        // the states it was built from, and it is stored without spare capacity.
        charge(JoinCharge::Result(node_entries::<V>() + count))?;
        let mut out = Vec::with_capacity(count);
        merge(&mine, &theirs, &meet, &base, |e| out.push(e));
        debug_assert_eq!((out.len(), out.capacity()), (count, count));
        cur.len = out.len();
        cur.node = Some(Rc::new(Node::Base(out)));
        Ok((true, one_sided))
    }
}

/// The storage, in entries, that dropping `top` frees: its nodes from the top down for as long as nothing else holds
/// them (each one only by the node above it), including a base reached that way.
fn unshared_storage<V>(top: &Rc<Node<V>>) -> usize {
    let mut freed = 0usize;
    let mut cur = top;
    while Rc::strong_count(cur) == 1 && Rc::weak_count(cur) == 0 {
        match &**cur {
            Node::Delta { parent, .. } => {
                freed += node_entries::<V>();
                cur = parent;
            }
            Node::Base(entries) => {
                freed += node_entries::<V>() + entries.capacity();
                break;
            }
        }
    }
    freed
}

/// What a join asks its caller to charge, before doing it (see [`RegMap::meet_into`]).
pub(crate) enum JoinCharge {
    /// The number of registers present on one side only that were met with their baseline.
    BaselineMet(usize),
    /// The storage of the state the join stores, in entries: its node and exactly its entries.
    Result(usize),
}

/// Walks the merge of two sorted entry lists over effective states (see [`RegMap::meet_into`]), passing each entry of
/// the result to `emit` in register order, and returns how many registers present on one side only were met with
/// their baseline.
fn merge<V: Copy + PartialEq>(
    mine: &[(u32, V)],
    theirs: &[(u32, V)],
    meet: &impl Fn(V, V) -> V,
    base: &impl Fn(u32) -> Option<V>,
    mut emit: impl FnMut((u32, V)),
) -> usize {
    let mut one_sided = 0usize;
    let (mut i, mut j) = (0, 0);
    while i < mine.len() || j < theirs.len() {
        let (r, a, b) = match (mine.get(i), theirs.get(j)) {
            (Some(&(ra, va)), Some(&(rb, vb))) if ra == rb => {
                i += 1;
                j += 1;
                (ra, Some(va), Some(vb))
            }
            (Some(&(ra, va)), Some(&(rb, _))) if ra < rb => {
                i += 1;
                (ra, Some(va), None)
            }
            (Some(&(ra, va)), None) => {
                i += 1;
                (ra, Some(va), None)
            }
            (_, Some(&(rb, vb))) => {
                j += 1;
                (rb, None, Some(vb))
            }
            (None, None) => break,
        };
        let baseline = base(r);
        let met = match (a, b) {
            (Some(x), Some(y)) => Some(meet(x, y)),
            (Some(x), None) | (None, Some(x)) => baseline.map(|bv| {
                one_sided += 1;
                meet(x, bv)
            }),
            (None, None) => None,
        };
        if let Some(v) = met {
            if baseline != Some(v) {
                emit((r, v));
            }
        }
    }
    one_sided
}

#[cfg(test)]
thread_local! {
    /// How many times a state was materialized (tests observe that a rejected operation materialized nothing).
    pub(crate) static MATERIALIZED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// The complete sorted entries of `node`: its base, with the chain's changes applied oldest first.
fn materialize<V: Copy>(node: &Node<V>, spare: usize) -> Vec<(u32, V)> {
    #[cfg(test)]
    MATERIALIZED.with(|c| c.set(c.get() + 1));
    // The chain's changes, newest first; the first change of a register (the newest) wins. Allocated once, with room
    // for the whole chain.
    let depth = match node {
        Node::Delta { depth, .. } => *depth as usize,
        Node::Base(_) => 0,
    };
    let mut changes: Vec<(u32, V)> = Vec::with_capacity(depth);
    let mut cur = node;
    let base = loop {
        match cur {
            Node::Delta {
                reg, val, parent, ..
            } => {
                changes.push((*reg, *val));
                cur = parent;
            }
            Node::Base(entries) => break entries,
        }
    };
    // A stable sort keeps the newest change of each register first; the others are dropped.
    changes.sort_by_key(|c| c.0);
    changes.dedup_by_key(|c| c.0);
    // One merge of two sorted lists: linear in the base plus the chain.
    let mut entries = Vec::with_capacity(base.len() + changes.len() + spare);
    let (mut i, mut j) = (0, 0);
    while i < base.len() || j < changes.len() {
        match (base.get(i), changes.get(j)) {
            (Some(&(rb, _)), Some(&(rc, vc))) if rb == rc => {
                entries.push((rc, vc));
                i += 1;
                j += 1;
            }
            (Some(&(rb, vb)), Some(&(rc, _))) if rb < rc => {
                entries.push((rb, vb));
                i += 1;
            }
            (Some(&e), None) => {
                entries.push(e);
                i += 1;
            }
            (_, Some(&e)) => {
                entries.push(e);
                j += 1;
            }
            (None, None) => break,
        }
    }
    entries
}

#[cfg(test)]
mod tests {
    use super::{RegMap, FLATTEN_AFTER};
    use std::collections::HashMap;

    /// A deterministic xorshift generator (no dependency, reproducible).
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }
    }

    fn meet(a: u8, b: u8) -> u8 {
        if a == b {
            a
        } else {
            0
        }
    }

    /// The reference semantics: the former hash-map state and its join.
    fn model_meet(slot: &mut Option<HashMap<u32, u8>>, incoming: &HashMap<u32, u8>) -> bool {
        match slot {
            None => {
                *slot = Some(incoming.clone());
                true
            }
            Some(cur) => {
                let mut changed = false;
                cur.retain(|k, v| match incoming.get(k) {
                    None => {
                        changed = true;
                        false
                    }
                    Some(&w) => {
                        let m = meet(*v, w);
                        if m != *v {
                            *v = m;
                            changed = true;
                        }
                        true
                    }
                });
                changed
            }
        }
    }

    fn same(m: &RegMap<u8>, h: &HashMap<u32, u8>, regs: &[u32]) {
        assert_eq!(m.len(), h.len());
        for &r in regs {
            assert_eq!(m.get(r), h.get(&r).copied(), "register {r}");
        }
        let mut want: Vec<(u32, u8)> = h.iter().map(|(k, v)| (*k, *v)).collect();
        want.sort_unstable();
        assert_eq!(m.entries(), want);
    }

    #[test]
    fn inserts_and_lookups_match_a_hash_map_across_flattenings() {
        let regs: Vec<u32> = (0..40).chain([1_000, u32::MAX - 1, u32::MAX]).collect();
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        for _ in 0..50 {
            let mut m = RegMap::new();
            let mut h = HashMap::new();
            let mut versions = Vec::new();
            for step in 0..(3 * FLATTEN_AFTER as usize + 5) {
                let r = regs[rng.below(regs.len() as u64) as usize];
                let v = (rng.below(4) + 1) as u8;
                m.insert(r, v);
                h.insert(r, v);
                same(&m, &h, &regs);
                if step % 7 == 0 {
                    versions.push((m.clone(), h.clone()));
                }
            }
            // Earlier versions are unaffected by later changes (persistence).
            for (m, h) in &versions {
                same(m, h, &regs);
            }
        }
    }

    #[test]
    fn joins_match_the_hash_map_join() {
        let regs: Vec<u32> = (0..24).collect();
        let mut rng = Rng(0xD1B5_4A32_D192_ED03);
        for _ in 0..400 {
            let build = |rng: &mut Rng| {
                let mut m = RegMap::new();
                let mut h = HashMap::new();
                for _ in 0..rng.below(80) {
                    let r = regs[rng.below(regs.len() as u64) as usize];
                    let v = (rng.below(3) + 1) as u8;
                    m.insert(r, v);
                    h.insert(r, v);
                }
                (m, h)
            };
            let (a, ha) = build(&mut rng);
            let (b, hb) = build(&mut rng);
            let mut slot = if rng.below(5) == 0 { None } else { Some(a) };
            let mut hslot = if slot.is_none() { None } else { Some(ha) };
            let (changed, _) =
                RegMap::meet_into(&mut slot, &b, meet, |_| None, |_| Ok::<(), ()>(())).unwrap();
            let hchanged = model_meet(&mut hslot, &hb);
            assert_eq!(changed, hchanged);
            same(slot.as_ref().unwrap(), hslot.as_ref().unwrap(), &regs);
            // Meeting the same state again changes nothing.
            let again = slot.clone().unwrap();
            assert!(
                !RegMap::meet_into(&mut slot, &again, meet, |_| None, |_| Ok::<(), ()>(()),)
                    .unwrap()
                    .0
            );
        }
    }

    /// The dense reference model of an effective state: one slot per register `0..n`, `None` = uninitialized. It does
    /// not use the sparse representation at all: absence is resolved against the baseline when the model is built.
    fn effective(m: &RegMap<u8>, n: u32, base: &dyn Fn(u32) -> Option<u8>) -> Vec<Option<u8>> {
        (0..n).map(|r| m.get(r).or_else(|| base(r))).collect()
    }

    fn dense_meet(a: &[Option<u8>], b: &[Option<u8>]) -> Vec<Option<u8>> {
        a.iter()
            .zip(b)
            .map(|(x, y)| match (x, y) {
                (Some(x), Some(y)) => Some(meet(*x, *y)),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn baseline_joins_match_a_dense_reference_model() {
        // Registers 0..12; registers 0..p have a baseline (parameters), drawn per case. Random sparse states (inserts
        // that may equal the baseline), random first-or-later meets. The result must equal the dense model's meet of
        // the effective states; it must store no entry equal to its baseline; `changed` must report exactly an
        // effective change; and the meet must be commutative, idempotent and associative on effective states.
        const N: u32 = 12;
        let mut rng = Rng(0xA076_1D64_78BD_642F);
        for case in 0..3000 {
            let p = (case % 6) as u32;
            let bases: Vec<u8> = (0..p).map(|_| (rng.below(3) + 1) as u8).collect();
            let base = move |r: u32| bases.get(r as usize).copied();
            let build = |rng: &mut Rng| {
                let mut m = RegMap::new();
                for _ in 0..rng.below(10) {
                    m.insert(rng.below(u64::from(N)) as u32, rng.below(4) as u8);
                }
                m
            };
            let (a, b, c) = (build(&mut rng), build(&mut rng), build(&mut rng));
            let (ea, eb, ec) = (
                effective(&a, N, &base),
                effective(&b, N, &base),
                effective(&c, N, &base),
            );
            // a ⊓ b
            let mut ab = Some(a.clone());
            let (changed, _) =
                RegMap::meet_into(&mut ab, &b, meet, &base, |_| Ok::<(), ()>(())).unwrap();
            let ab = ab.unwrap();
            assert_eq!(
                effective(&ab, N, &base),
                dense_meet(&ea, &eb),
                "case {case}"
            );
            assert_eq!(changed, dense_meet(&ea, &eb) != ea, "changed, case {case}");
            if changed {
                assert!(
                    ab.entries().iter().all(|&(r, v)| base(r) != Some(v)),
                    "a joined state is canonical, case {case}"
                );
            }
            assert!(ab.len() <= a.len() + b.len());
            // Commutative.
            let mut ba = Some(b.clone());
            let _ = RegMap::meet_into(&mut ba, &a, meet, &base, |_| Ok::<(), ()>(())).unwrap();
            assert_eq!(effective(&ba.unwrap(), N, &base), effective(&ab, N, &base));
            // Idempotent: meeting the result (or its effective equal) again changes nothing.
            let mut again = Some(ab.clone());
            assert!(
                !RegMap::meet_into(&mut again, &ab, meet, &base, |_| Ok::<(), ()>(()),)
                    .unwrap()
                    .0
            );
            // Associative: (a ⊓ b) ⊓ c = a ⊓ (b ⊓ c).
            let mut left = Some(ab.clone());
            let _ = RegMap::meet_into(&mut left, &c, meet, &base, |_| Ok::<(), ()>(())).unwrap();
            let mut bc = Some(b.clone());
            let _ = RegMap::meet_into(&mut bc, &c, meet, &base, |_| Ok::<(), ()>(())).unwrap();
            let mut right = Some(a.clone());
            let _ = RegMap::meet_into(&mut right, &bc.unwrap(), meet, &base, |_| Ok::<(), ()>(()))
                .unwrap();
            assert_eq!(
                effective(&left.unwrap(), N, &base),
                effective(&right.unwrap(), N, &base)
            );
            assert_eq!(effective(&ab, N, &base).len(), ec.len());
            // The first meet into an unreached slot adopts the incoming state.
            let mut fresh = None;
            assert!(
                RegMap::meet_into(&mut fresh, &c, meet, &base, |_| Ok::<(), ()>(()),)
                    .unwrap()
                    .0
            );
            assert_eq!(effective(&fresh.unwrap(), N, &base), ec);
        }
    }

    #[test]
    fn a_one_sided_parameter_write_is_met_with_its_baseline_not_dropped() {
        // A one-sided parameter write in isolation: register 0 has baseline 1; one side writes 2, the other leaves the
        // baseline.
        // The old rule dropped the register (so it read as 1 again); the effective meet gives meet(2, 1) = 0.
        let base = |r: u32| (r == 0).then_some(1u8);
        let mut written = RegMap::new();
        written.insert(0, 2);
        for (first, second) in [
            (written.clone(), RegMap::new()),
            (RegMap::new(), written.clone()),
        ] {
            let mut slot = Some(first);
            let (changed, one_sided) =
                RegMap::meet_into(&mut slot, &second, meet, base, |_| Ok::<(), ()>(())).unwrap();
            let slot = slot.unwrap();
            assert_eq!(slot.get(0), Some(0), "the join is not the baseline");
            assert_eq!(one_sided, 1);
            let _ = changed;
        }
        // A non-parameter register written on one side only is dropped (uninitialized on the other path).
        let mut w5 = RegMap::new();
        w5.insert(5, 2);
        let mut slot = Some(w5);
        let (_, one_sided) =
            RegMap::meet_into(&mut slot, &RegMap::new(), meet, base, |_| Ok::<(), ()>(())).unwrap();
        assert_eq!(slot.unwrap().get(5), None);
        assert_eq!(one_sided, 0);
    }

    #[test]
    fn a_chain_is_flattened_exactly_at_the_limit() {
        let mut m: RegMap<u8> = RegMap::new();
        m.insert(0, 1); // a base
        let shared = m.clone(); // shared: changes are chained, not made in place
        for i in 1..FLATTEN_AFTER {
            m.insert(i, 1);
            assert!(
                matches!(m.node.as_deref(), Some(super::Node::Delta { depth, .. }) if *depth == i),
                "{i}"
            );
        }
        m.insert(FLATTEN_AFTER, 1); // the change that would make the chain FLATTEN_AFTER long flattens it
        assert!(
            matches!(m.node.as_deref(), Some(super::Node::Base(e)) if e.len() == FLATTEN_AFTER as usize + 1)
        );
        assert_eq!(m.len(), FLATTEN_AFTER as usize + 1);
        assert_eq!((shared.len(), shared.get(1)), (1, None));
    }

    #[test]
    fn a_uniquely_owned_base_is_updated_in_place_and_shared_states_never_change() {
        let mut m: RegMap<u8> = RegMap::new();
        for r in [10, 2, 30, 2, 20] {
            m.insert(r, 1);
        }
        // Unique all along: one base, no chain, updated where it is. Allocated: the node and the base's capacity (1,
        // then grown once to 1 + 4 when the second register arrived).
        let base = |m: &RegMap<u8>| match m.node.as_deref() {
            Some(super::Node::Base(e)) => e.as_ptr(),
            _ => panic!("not a base"),
        };
        assert_eq!(m.entries(), vec![(2, 1), (10, 1), (20, 1), (30, 1)]);
        assert_eq!(m.take_fresh(), super::node_entries::<u8>() + 5);
        let before = base(&m);
        m.insert(10, 7);
        assert_eq!((base(&m), m.take_fresh()), (before, 0));
        // Shared: the change is chained over the shared base, which keeps its contents.
        let snapshot = m.clone();
        m.insert(25, 3);
        assert!(matches!(m.node.as_deref(), Some(super::Node::Delta { .. })));
        assert_eq!(
            (m.get(25), snapshot.get(25), snapshot.get(10)),
            (Some(3), None, Some(7))
        );
        assert_eq!(
            (m.take_fresh(), snapshot.len()),
            (super::node_entries::<u8>(), 4)
        );
    }

    #[test]
    fn an_insertion_that_would_shift_more_than_the_flattening_interval_is_chained() {
        let mut m: RegMap<u8> = RegMap::new();
        let base = 100;
        for r in base..base + FLATTEN_AFTER {
            m.insert(r, 1);
        }
        // Exactly FLATTEN_AFTER entries move: still in place, and charged for them.
        assert_eq!(m.insert_cost(base - 1), 1 + u64::from(FLATTEN_AFTER));
        m.insert(base - 1, 1);
        assert!(matches!(m.node.as_deref(), Some(super::Node::Base(_))));
        // One more would move FLATTEN_AFTER + 1 entries: chained instead, for 1.
        assert_eq!(m.insert_cost(base - 2), 1);
        m.insert(base - 2, 1);
        assert!(matches!(
            m.node.as_deref(),
            Some(super::Node::Delta { depth: 1, .. })
        ));
        assert_eq!(
            (m.len(), m.get(base - 2), m.get(base + 5)),
            (FLATTEN_AFTER as usize + 2, Some(1), Some(1))
        );
    }

    #[test]
    fn a_join_stores_exactly_its_entries_and_is_charged_for_what_it_keeps() {
        // A large shared state met with a small one: the result is the small intersection. It must be stored without
        // the capacity of the states it was built from, and admitted for exactly what it keeps.
        let mut big: RegMap<u8> = RegMap::new();
        for r in 0..1000 {
            big.insert(r, 1);
        }
        let mut slot = Some(big.clone());
        let mut small: RegMap<u8> = RegMap::new();
        small.insert(0, 1);
        let mut admitted = None;
        let (changed, _) = RegMap::meet_into(
            &mut slot,
            &small,
            meet,
            |_| None,
            |c| {
                if let super::JoinCharge::Result(n) = c {
                    admitted = Some(n);
                }
                Ok::<(), ()>(())
            },
        )
        .unwrap();
        assert!(changed);
        let stored = slot.expect("a state");
        match stored.node.as_deref() {
            Some(super::Node::Base(e)) => assert_eq!((e.len(), e.capacity()), (1, 1)),
            _ => panic!("a base"),
        }
        assert_eq!(admitted, Some(super::node_entries::<u8>() + 1));
        // The large state is untouched.
        assert_eq!((big.len(), big.get(999)), (1000, Some(1)));
    }

    #[test]
    fn insert_costs_are_known_before_the_insertion() {
        let mut m: RegMap<u8> = RegMap::new();
        assert_eq!(m.insert_cost(5), 1);
        for r in [5, 7, 9] {
            m.insert(r, 1);
        }
        // Unique base: replacing costs 1, inserting shifts every later entry.
        assert_eq!(
            (
                m.insert_cost(7),
                m.insert_cost(1),
                m.insert_cost(8),
                m.insert_cost(99)
            ),
            (1, 4, 2, 1)
        );
        let _shared = m.clone();
        // Shared: a chained change costs 1 until the change that flattens, which copies base and chain.
        for i in 0..(FLATTEN_AFTER - 1) {
            assert_eq!(m.insert_cost(100 + i), 1);
            m.insert(100 + i, 1);
        }
        assert_eq!(
            m.insert_cost(500),
            1 + 2 * (m.len() as u64 + u64::from(FLATTEN_AFTER - 1))
        );
    }

    #[test]
    fn allocation_bounds_are_known_before_and_never_underestimate() {
        // Random writes, with the map sometimes shared: what an insertion adds to the allocation count never exceeds
        // its bound, and equals it except for a flattening (whose bound also covers the temporary list of changes) and
        // a growth (whose bound is the whole new buffer, coexisting with the old one). A join's temporaries (both
        // sides materialized, plus the lists of their changes) never exceed `meet_temp_bound`.
        let mut rng = Rng(0x2545_F491_4F6C_DD1D);
        for _ in 0..200 {
            let mut m: RegMap<u8> = RegMap::new();
            let mut keep = Vec::new();
            for _ in 0..(4 * FLATTEN_AFTER) {
                let r = rng.below(300) as u32;
                let bound = m.insert_alloc_bound(r);
                let before = m.fresh();
                m.insert(r, 1);
                // What is held after the insertion never exceeds what was held plus the bound (a flattening may
                // free more than it allocates).
                assert!(
                    m.fresh() <= before + bound,
                    "{} > {before} + {bound}",
                    m.fresh()
                );
                if rng.below(5) == 0 {
                    keep.push(m.clone());
                }
            }
            for k in &keep {
                let side = |x: &RegMap<u8>| x.entries().capacity() as u64 + u64::from(x.depth());
                assert!(side(&m) + side(k) <= m.meet_temp_bound(k));
            }
        }
    }

    #[test]
    fn a_flattening_frees_the_chain_no_other_state_shares() {
        // A uniquely owned base written in decreasing order: each write is chained, and every 32 changes the chain is
        // flattened. Unshared, the old chain and base are freed, so what the map holds stays about one base, not one
        // base per flattening.
        let mut m: RegMap<u8> = RegMap::new();
        for r in (0..2000u32).rev() {
            m.insert(r, 1);
        }
        let node = super::node_entries::<u8>();
        let held = m.fresh();
        assert!(
            held <= node * FLATTEN_AFTER as usize + node + 2 * 2000,
            "{held}"
        );
        // Shared with a clone, the base is kept alive by it: the flattening frees only the changes chained over it
        // (31 nodes, held by this map alone), so the count keeps the shared base and adds the new one.
        let keep = m.clone();
        let before = m.fresh();
        for r in 5000..5000 + FLATTEN_AFTER {
            m.insert(r, 1);
        }
        let new_base = match m.node.as_deref() {
            Some(super::Node::Base(e)) => e.capacity(),
            _ => panic!("flattened into a base"),
        };
        assert_eq!(m.fresh(), before + node + new_base);
        assert_eq!(keep.get(5000), None);
    }

    #[test]
    fn overwriting_a_register_keeps_the_count() {
        let mut m: RegMap<u8> = RegMap::new();
        m.insert(5, 1);
        m.insert(5, 2);
        m.insert(5, 3);
        assert_eq!((m.len(), m.get(5)), (1, Some(3)));
    }
}
