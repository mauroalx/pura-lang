//! A persistent sparse map from register indices to abstract values, for the verifier's dataflow states.
//!
//! The verifier keeps one abstract frame state per reachable instruction for the whole analysis of a function. On
//! straight-line code, each state is its predecessor's plus one register, so storing every state as an independent
//! map retains memory quadratic in the function's length. A [`RegMap`] shares structure instead: a state is a chain
//! of single-register changes (`Delta` nodes) over a sorted base vector, and a clone is a reference-count bump. A
//! chain is flattened into a new base after [`FLATTEN_AFTER`] changes, which bounds both the length of a lookup and the
//! depth of a chain (so dropping one never recurses deeply). Joins materialize both sides and intersect them with the
//! same semantics as before. The map is keyed by the register numbers actually written, never by a register count or
//! magnitude, so its size stays proportional to the code.

use std::rc::Rc;

/// The most changes a chain holds before it is flattened into a new base vector.
pub(crate) const FLATTEN_AFTER: u32 = 32;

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
}

impl<V> Clone for RegMap<V> {
    fn clone(&self) -> Self {
        RegMap {
            node: self.node.clone(),
            len: self.len,
        }
    }
}

impl<V: Copy + PartialEq> RegMap<V> {
    pub(crate) fn new() -> Self {
        RegMap { node: None, len: 0 }
    }

    /// The number of registers present.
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
        let present = self.get(r).is_some();
        let depth = match self.node.as_deref() {
            Some(Node::Delta { depth, .. }) => *depth,
            _ => 0,
        };
        let next = match self.node.take() {
            None => Node::Base(vec![(r, v)]),
            Some(parent) if depth + 1 < FLATTEN_AFTER => Node::Delta {
                reg: r,
                val: v,
                parent,
                depth: depth + 1,
            },
            Some(parent) => {
                let mut entries = materialize(&parent);
                match entries.binary_search_by_key(&r, |e| e.0) {
                    Ok(i) => entries[i].1 = v,
                    Err(i) => entries.insert(i, (r, v)),
                }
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
        self.node.as_deref().map_or_else(Vec::new, materialize)
    }

    /// Meets `incoming` into `slot`: `None` (not yet reached) adopts `incoming`; otherwise a register stays only if
    /// present in both, with `meet` of the two values. Returns whether `slot` changed.
    pub(crate) fn meet_into(
        slot: &mut Option<Self>,
        incoming: &Self,
        meet: impl Fn(V, V) -> V,
    ) -> bool {
        let Some(cur) = slot else {
            *slot = Some(incoming.clone());
            return true;
        };
        if let (Some(a), Some(b)) = (&cur.node, &incoming.node) {
            if Rc::ptr_eq(a, b) {
                return false; // the same state
            }
        }
        let mine = cur.entries();
        let theirs = incoming.entries();
        let mut out = Vec::with_capacity(mine.len().min(theirs.len()));
        let mut j = 0;
        for &(r, a) in &mine {
            while j < theirs.len() && theirs[j].0 < r {
                j += 1;
            }
            if j < theirs.len() && theirs[j].0 == r {
                out.push((r, meet(a, theirs[j].1)));
            }
        }
        if out == mine {
            return false;
        }
        cur.len = out.len();
        cur.node = if out.is_empty() {
            None
        } else {
            Some(Rc::new(Node::Base(out)))
        };
        true
    }
}

/// The complete sorted entries of `node`: its base, with the chain's changes applied oldest first.
fn materialize<V: Copy>(node: &Node<V>) -> Vec<(u32, V)> {
    let mut changes: Vec<(u32, V)> = Vec::new();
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
    let mut entries = base.clone();
    for &(r, v) in changes.iter().rev() {
        match entries.binary_search_by_key(&r, |e| e.0) {
            Ok(i) => entries[i].1 = v,
            Err(i) => entries.insert(i, (r, v)),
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
    fn inserts_and_lookups_match_a_hash_map_across_checkpoints() {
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
            let changed = RegMap::meet_into(&mut slot, &b, meet);
            let hchanged = model_meet(&mut hslot, &hb);
            assert_eq!(changed, hchanged);
            same(slot.as_ref().unwrap(), hslot.as_ref().unwrap(), &regs);
            // Meeting the same state again changes nothing.
            let again = slot.clone().unwrap();
            assert!(!RegMap::meet_into(&mut slot, &again, meet));
        }
    }

    #[test]
    fn a_chain_is_flattened_exactly_at_the_limit() {
        let mut m: RegMap<u8> = RegMap::new();
        m.insert(0, 1); // a base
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
