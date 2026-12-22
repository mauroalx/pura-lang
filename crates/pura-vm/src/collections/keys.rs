//! Keys of `Map` and `Set`: the per-operation key-work budget, the key pre-walk and the canonical internal order.
//!
//! **Key work.** One keyed operation has one [`KeyBudget`]: the pre-walk charges the key's unfolded structural size
//! `H(k) = N(k) + S(k)` (one unit per node of the key's tree unfolding, shared sub-objects once per path, plus the byte
//! length of every string), and every comparison then charges its own units from the same budget, before each pair is
//! compared. The budget applies in every execution mode. Exhaustion is [`CollError::KeyWork`], raised before the
//! operation changes anything.
//!
//! **Order.** Keys are values of one Hashable type, so every node of a key is an `Int`, a `Bool`, a string or a
//! record/enum value (no `Float`). [`cmp`] is a strict total order on such values with `cmp(a, b) == Equal` exactly when
//! `a == b`: `Int` numerically, `Bool` with `false < true`, strings bytewise, records and enums by type, variant, then
//! fields left to right (a shorter field list first). The order is internal and never observable. Any other pair is
//! an integrity fault, never `Equal`.
//!
//! Both walks are iterative; their stacks grow by depth only and are reserved fallibly.

use std::cmp::Ordering;

use super::{CollError, Meter};
use crate::rheap::Heap as RHeap;
use crate::value::{HObj, Value};

type Heap = RHeap<HObj>;

/// The initial per-operation key-work limit (units), the same ceiling as one structural equality.
pub(crate) const MAX_KEY_WORK: u64 = 1 << 20;

/// The key work of one keyed operation: cumulative, charged before each unit of work.
#[derive(Debug)]
pub(crate) struct KeyBudget {
    used: u64,
    max: u64,
}

impl KeyBudget {
    pub(crate) fn new(max: u64) -> KeyBudget {
        KeyBudget { used: 0, max }
    }

    pub(crate) fn used(&self) -> u64 {
        self.used
    }

    /// Charges `n` units; refuses (charging nothing) if the total would exceed the limit.
    #[inline]
    pub(crate) fn charge(&mut self, n: u64) -> Result<(), CollError> {
        let used = self
            .used
            .checked_add(n)
            .filter(|&u| u <= self.max)
            .ok_or(CollError::KeyWork)?;
        self.used = used;
        Ok(())
    }
}

fn push_frame<T>(stack: &mut Vec<T>, f: T) -> Result<(), CollError> {
    if stack.len() == stack.capacity() {
        stack.try_reserve(1).map_err(|_| CollError::Storage)?;
    }
    stack.push(f);
    Ok(())
}

/// The unfolded size `H(k)` of a key (one unit per value node plus string bytes), each part passed to `charge` before the
/// node it pays for is visited; `charge` refusing stops the walk with its error. Iterative (an explicit stack bounded by
/// the key's nesting depth). Used where the work is charged to another budget than key work (collection equality).
pub(crate) fn walk_charged<F, X>(
    k: &Value,
    heap: &Heap,
    charge: &mut F,
) -> Result<Result<u64, X>, CollError>
where
    F: FnMut(u64) -> Result<(), X>,
{
    let mut total = 0u64;
    let mut stack: Vec<&Value> = vec![k];
    while let Some(v) = stack.pop() {
        if let Err(x) = charge(1) {
            return Ok(Err(x));
        }
        total = total.saturating_add(1);
        match v {
            Value::Int(_) | Value::Bool(_) => {}
            Value::Obj(h) => match heap.get(h).map_err(|_| CollError::Integrity)? {
                HObj::Str(s) => {
                    if let Err(x) = charge(s.len() as u64) {
                        return Ok(Err(x));
                    }
                    total = total.saturating_add(s.len() as u64);
                }
                HObj::Comp { fields, .. } => {
                    stack
                        .try_reserve(fields.len())
                        .map_err(|_| CollError::Storage)?;
                    stack.extend(fields.iter());
                }
                _ => return Err(CollError::Integrity),
            },
            _ => return Err(CollError::Integrity),
        }
    }
    Ok(Ok(total))
}

/// Charges `n` units of the key walk to the key budget and (finite mode) to the operation's step room, before the
/// work they pay for. The key budget is charged first, so a charge exceeding both ceilings reports key work.
#[inline]
fn charge_walk(budget: &mut KeyBudget, m: &mut Meter<'_>, n: u64) -> Result<(), CollError> {
    budget.charge(n)?;
    m.units(n)
}

/// The pre-walk of the argument key (phase 1): visits the unfolded key depth-first, charging each node's unit (and a
/// string's length) to the key budget and to the step room before visiting it, and returns `H(k)`, the units walked.
/// It stops at the first charge that exceeds either ceiling, so it never does more than `max_key_work` units of work.
pub(crate) fn prewalk(
    k: &Value,
    heap: &Heap,
    budget: &mut KeyBudget,
    m: &mut Meter<'_>,
) -> Result<u64, CollError> {
    let start = budget.used();
    // Scalar keys (the common case): the same charges, without a traversal stack.
    match k {
        Value::Int(_) | Value::Bool(_) => {
            charge_walk(budget, m, 1)?;
            #[cfg(all(test, not(pura_bench)))]
            super::tests::count(|c| c.prewalk_nodes += 1);
            return Ok(1);
        }
        Value::Obj(h) => {
            if let HObj::Str(s) = heap.get(h).map_err(|_| CollError::Integrity)? {
                charge_walk(budget, m, 1)?;
                charge_walk(budget, m, s.len() as u64)?;
                #[cfg(all(test, not(pura_bench)))]
                super::tests::count(|c| c.prewalk_nodes += 1);
                return Ok(budget.used() - start);
            }
        }
        _ => return Err(CollError::Integrity),
    }
    let mut stack: Vec<(&[Value], usize)> = Vec::new();
    let mut visit = |v: &Value, budget: &mut KeyBudget| -> Result<Option<&[Value]>, CollError> {
        charge_walk(budget, m, 1)?;
        #[cfg(all(test, not(pura_bench)))]
        super::tests::count(|c| c.prewalk_nodes += 1);
        match v {
            Value::Int(_) | Value::Bool(_) => Ok(None),
            Value::Obj(h) => match heap.get(h).map_err(|_| CollError::Integrity)? {
                HObj::Str(s) => {
                    charge_walk(budget, m, s.len() as u64)?;
                    Ok(None)
                }
                HObj::Comp { fields, .. } => Ok(Some(fields.as_slice())),
                _ => Err(CollError::Integrity),
            },
            _ => Err(CollError::Integrity),
        }
    };
    if let Some(fields) = visit(k, budget)? {
        push_frame(&mut stack, (fields, 0))?;
    }
    while let Some((fields, i)) = stack.pop() {
        if let Some(v) = fields.get(i) {
            push_frame(&mut stack, (fields, i + 1))?;
            if let Some(inner) = visit(v, budget)? {
                push_frame(&mut stack, (inner, 0))?;
            }
        }
    }
    Ok(budget.used() - start)
}

/// Compares two keys of one Hashable type, charging one unit per visited pair and `min(len)` per string pair, each
/// before the pair is compared.
pub(crate) fn cmp(
    a: &Value,
    b: &Value,
    heap: &Heap,
    budget: &mut KeyBudget,
) -> Result<Ordering, CollError> {
    // Scalar keys (the common case): the same charges, without a traversal stack.
    match (a, b) {
        (Value::Int(p), Value::Int(q)) => {
            budget.charge(1)?;
            return Ok(p.cmp(q));
        }
        (Value::Bool(p), Value::Bool(q)) => {
            budget.charge(1)?;
            return Ok(p.cmp(q));
        }
        (Value::Obj(x), Value::Obj(y)) => {
            let (ox, oy) = (
                heap.get(x).map_err(|_| CollError::Integrity)?,
                heap.get(y).map_err(|_| CollError::Integrity)?,
            );
            if let (HObj::Str(s), HObj::Str(t)) = (ox, oy) {
                budget.charge(1)?;
                budget.charge(s.len().min(t.len()) as u64)?;
                return Ok(s.as_bytes().cmp(t.as_bytes()));
            }
        }
        _ => {}
    }
    let mut stack: Vec<(&[Value], &[Value], usize)> = Vec::new();
    push_frame(
        &mut stack,
        (std::slice::from_ref(a), std::slice::from_ref(b), 0),
    )?;
    while let Some((fa, fb, i)) = stack.pop() {
        let (x, y) = match (fa.get(i), fb.get(i)) {
            (Some(x), Some(y)) => (x, y),
            // One list ended: the shorter is smaller (equal lengths: this frame is equal, continue below it).
            (None, Some(_)) => return Ok(Ordering::Less),
            (Some(_), None) => return Ok(Ordering::Greater),
            (None, None) => continue,
        };
        push_frame(&mut stack, (fa, fb, i + 1))?;
        budget.charge(1)?;
        let o = match (x, y) {
            (Value::Int(p), Value::Int(q)) => p.cmp(q),
            (Value::Bool(p), Value::Bool(q)) => p.cmp(q),
            (Value::Obj(hx), Value::Obj(hy)) => {
                let ox = heap.get(hx).map_err(|_| CollError::Integrity)?;
                let oy = heap.get(hy).map_err(|_| CollError::Integrity)?;
                match (ox, oy) {
                    (HObj::Str(s), HObj::Str(t)) => {
                        budget.charge(s.len().min(t.len()) as u64)?;
                        s.as_bytes().cmp(t.as_bytes())
                    }
                    (
                        HObj::Comp {
                            type_idx: ta,
                            variant: va,
                            fields: xs,
                        },
                        HObj::Comp {
                            type_idx: tb,
                            variant: vb,
                            fields: ys,
                        },
                    ) => match ta.cmp(tb).then(va.cmp(vb)) {
                        Ordering::Equal => {
                            push_frame(&mut stack, (xs.as_slice(), ys.as_slice(), 0))?;
                            Ordering::Equal
                        }
                        o => o,
                    },
                    _ => return Err(CollError::Integrity),
                }
            }
            _ => return Err(CollError::Integrity),
        };
        if o != Ordering::Equal {
            return Ok(o);
        }
    }
    Ok(Ordering::Equal)
}

/// `h(n)`: the largest height of an AVL tree with `n` nodes (minimum node count of height `h` is `F(h+2) − 1`).
pub(crate) fn avl_height_bound(n: u64) -> u64 {
    let (mut a, mut b) = (1u64, 1u64); // F(1), F(2)
    let mut h = 0u64;
    loop {
        // min nodes for height h+1 is F(h+3) − 1.
        let next = a + b; // F(h+3)
        if next - 1 > n {
            return h;
        }
        a = b;
        b = next;
        h += 1;
    }
}
