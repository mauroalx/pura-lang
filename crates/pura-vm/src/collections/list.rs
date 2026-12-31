//! `List` operations. The body is the object variant `HObj::List { items, gen_hi }`: an accounted buffer of values
//! and the high half of the 64-bit structural generation (the low half is the buffer's owner word, so the object stays
//! 40 bytes). The stored charge is `admitted capacity × 16` bytes.
//!
//! **Structural generation.** Advances exactly once per successful structural operation (`push`, `remove`, `clear`
//! of a non-empty list); never for growth, shrink, element replacement, reads or failed operations.
//!
//! **Charges** (base step at the meter's start, then work units): `get`, `set`, `len`, `is_empty`: base only;
//! `push`: base, plus `len` units for the moves of a growth, before it; `remove(i)`: base plus `len − i` units of shifts;
//! `clear` and `clone`: base plus `n` steps.

use super::{next_gen, CollError, Meter};
use crate::rheap::{AccountedBuf, Body, Grow, Handle, Heap as RHeap, MAX_ELEMENTS};
use crate::value::{HObj, Value};

type Heap = RHeap<HObj>;

const ELEM: u64 = std::mem::size_of::<Value>() as u64;

fn gen_of(items: &AccountedBuf<Value>, gen_hi: u32) -> u64 {
    (u64::from(gen_hi) << 32) | u64::from(items.owner)
}

fn set_gen(items: &mut AccountedBuf<Value>, gen_hi: &mut u32, g: u64) {
    items.owner = g as u32;
    *gen_hi = (g >> 32) as u32;
}

fn pick(p: &mut HObj) -> Option<&mut dyn Body> {
    match p {
        HObj::List { items, .. } => Some(items),
        _ => None,
    }
}

fn body<'h>(heap: &'h Heap, h: &Handle) -> Result<&'h AccountedBuf<Value>, CollError> {
    match heap.get(h)? {
        HObj::List { items, .. } => Ok(items),
        _ => Err(CollError::Integrity),
    }
}

fn body_mut<'h>(
    heap: &'h mut Heap,
    h: &Handle,
) -> Result<(&'h mut AccountedBuf<Value>, &'h mut u32), CollError> {
    match heap.get_mut_shared(h)? {
        HObj::List { items, gen_hi } => Ok((items, gen_hi)),
        _ => Err(CollError::Integrity),
    }
}

/// The structural generation of the list `h`.
pub(crate) fn generation(heap: &Heap, h: &Handle) -> Result<u64, CollError> {
    match heap.get(h)? {
        HObj::List { items, gen_hi } => Ok(gen_of(items, *gen_hi)),
        _ => Err(CollError::Integrity),
    }
}

/// A new list with storage admitted and allocated for `n` elements (construction: before any element is evaluated).
/// Atomic: on refusal no object exists and nothing changed.
// Forced inline: list construction is on the instruction dispatch path (`CollNew`), and it also has a second caller
// (typed native results). With two call sites the compiler moved it out of line, which made each constructed list pay a
// call, a return and a register save/restore; measured slower on loops that build small lists.
#[inline(always)]
pub(crate) fn new(heap: &mut Heap, n: u64, m: &mut Meter<'_>) -> Result<Handle, CollError> {
    if n > MAX_ELEMENTS {
        return Err(CollError::LengthExceeded);
    }
    m.units(n)?;
    let bytes = n.checked_mul(ELEM).ok_or(CollError::ByteLimit)?;
    let r = heap.reserve(bytes)?;
    let items = match AccountedBuf::try_with_capacity(n, &heap.token_for_reservation(&r)) {
        Ok(b) => b,
        Err(()) => {
            heap.unreserve(r);
            return Err(CollError::Storage);
        }
    };
    heap.alloc(r, HObj::List { items, gen_hi: 0 })
        .map_err(|(e, _empty)| CollError::from(e))
}

pub(crate) fn len(heap: &Heap, h: &Handle) -> Result<u64, CollError> {
    Ok(body(heap, h)?.len() as u64)
}

pub(crate) fn is_empty(heap: &Heap, h: &Handle) -> Result<bool, CollError> {
    Ok(body(heap, h)?.is_empty())
}

/// Appends `v` within the admitted capacity, never growing (a `CollExtend` entry into a list that is not full, see
/// [`extend_entry`]): a full list is an integrity fault, with `v` handed back. Structural (the generation advances
/// once).
pub(crate) fn push_within(heap: &mut Heap, h: &Handle, v: Value) -> Result<(), (CollError, Value)> {
    let (items, gen_hi) = match body_mut(heap, h) {
        Ok(x) => x,
        Err(e) => return Err((e, v)),
    };
    if items.len() as u64 >= u64::from(items.admitted()) {
        return Err((CollError::Integrity, v));
    }
    let g = match next_gen(gen_of(items, *gen_hi)) {
        Ok(g) => g,
        Err(e) => return Err((e, v)),
    };
    match items.push_within(v) {
        Ok(()) => {
            set_gen(items, gen_hi, g);
            Ok(())
        }
        Err(v) => Err((CollError::Integrity, v)),
    }
}

/// Appends `v` as one `CollExtend` entry: within the admitted capacity it never grows the storage ([`push_within`], the
/// construction protocol: a literal's `CollNew` admitted every entry). The verifier accepts an extension of any list
/// of the right type, so an entry past the admitted capacity (only hand-written bytecode does that: an extension
/// after the list was read, iterated or shared, or more entries than `CollNew` admitted) appends exactly as [`push`]
/// does, growth included and prepaid by the entry's own step, instead of reaching an integrity fault.
pub(crate) fn extend_entry(
    heap: &mut Heap,
    h: &Handle,
    v: Value,
    m: &mut Meter<'_>,
) -> Result<(), (CollError, Value)> {
    let full = match body(heap, h) {
        Ok(b) => b.len() as u64 >= u64::from(b.admitted()),
        Err(e) => return Err((e, v)),
    };
    if full {
        push(heap, h, v, m)
    } else {
        push_within(heap, h, v)
    }
}

/// Appends `v` (owned by the caller, moved in on success; handed back on refusal so the caller can release it).
///
/// Charges exactly the operation's base step (already charged by the meter's start), also when the storage grows: the
/// growth copy is prepaid by that step. Every growth from `L` adds at least `⌈L/4⌉` slots, so the pushes that fill
/// them pay for at most 4 copied elements each, plus their own write: at most 5 units per push, within one step
/// (64 units).
pub(crate) fn push(
    heap: &mut Heap,
    h: &Handle,
    v: Value,
    _m: &mut Meter<'_>,
) -> Result<(), (CollError, Value)> {
    let n = match body(heap, h) {
        Ok(b) => b.len() as u64,
        Err(e) => return Err((e, v)),
    };
    if n >= MAX_ELEMENTS {
        return Err((CollError::LengthExceeded, v));
    }
    match heap.grow(h, n + 1, pick) {
        Ok(Grow::Kept | Grow::Grown { .. }) => {}
        Err(e) => return Err((e.into(), v)),
    }
    let (items, gen_hi) = match body_mut(heap, h) {
        Ok(x) => x,
        Err(e) => return Err((e, v)),
    };
    let g = match next_gen(gen_of(items, *gen_hi)) {
        Ok(g) => g,
        Err(e) => return Err((e, v)),
    };
    match items.push_within(v) {
        Ok(()) => {
            set_gen(items, gen_hi, g);
            Ok(())
        }
        Err(v) => Err((CollError::Integrity, v)),
    }
}

/// A new reference to element `k` of the list `h` (inline values by copy, heap values by a validated +1).
fn dup_elem(heap: &mut Heap, h: &Handle, k: usize) -> Result<Value, CollError> {
    let inline = match body(heap, h)?.get(k) {
        None => return Err(CollError::IndexOutOfBounds),
        Some(v) => v.inline_copy(),
    };
    match inline {
        Some(x) => Ok(x),
        None => heap
            .dup_child(h, |p| match p {
                HObj::List { items, .. } => match items.get(k) {
                    Some(Value::Obj(c)) => Some(c),
                    _ => None,
                },
                _ => None,
            })
            .map(Value::Obj)
            .map_err(CollError::from),
    }
}

/// A new reference to element `i`.
pub(crate) fn get(heap: &mut Heap, h: &Handle, i: u64) -> Result<Value, CollError> {
    dup_elem(
        heap,
        h,
        usize::try_from(i).map_err(|_| CollError::IndexOutOfBounds)?,
    )
}

/// Replaces element `i` by `v` (moved in); the previous element is released after the list is consistent. Not a
/// structural change. On refusal `v` is handed back.
pub(crate) fn set(heap: &mut Heap, h: &Handle, i: u64, v: Value) -> Result<(), (CollError, Value)> {
    let old = {
        let (items, _) = match body_mut(heap, h) {
            Ok(x) => x,
            Err(e) => return Err((e, v)),
        };
        match usize::try_from(i).ok().and_then(|i| items.get_mut(i)) {
            Some(slot) => std::mem::replace(slot, v),
            None => return Err((CollError::IndexOutOfBounds, v)),
        }
    };
    old.release(heap);
    Ok(())
}

/// Removes element `i` and transfers it to the caller (it is not released). Charges `1 + (n − i)` steps before the
/// shift (the meter's base step plus one per shifted position); the advisory shrink that may follow copies at most
/// `n/4` elements and is prepaid by the removals since the last resize.
pub(crate) fn remove(
    heap: &mut Heap,
    h: &Handle,
    i: u64,
    m: &mut Meter<'_>,
) -> Result<Value, CollError> {
    let n = len(heap, h)?;
    if i >= n {
        return Err(CollError::IndexOutOfBounds);
    }
    m.steps(n - i)?;
    let (items, gen_hi) = body_mut(heap, h)?;
    let g = next_gen(gen_of(items, *gen_hi))?;
    let slice = items.as_mut_slice();
    let k = i as usize;
    slice[k..].rotate_left(1);
    let last = slice.len() - 1;
    let out = std::mem::replace(&mut slice[last], Value::Unit);
    items.truncate(last);
    set_gen(items, gen_hi, g);
    // Advisory: a refusal keeps the storage and is not an error.
    let _ = heap.shrink(h, pick);
    Ok(out)
}

/// Removes every element: charges `n` steps first; then the list becomes an empty, consistent list with no storage
/// (capacity released, charge reconciled, generation advanced iff it held elements), and only then are the former
/// elements released, in order. Allocates nothing.
pub(crate) fn clear(heap: &mut Heap, h: &Handle, m: &mut Meter<'_>) -> Result<(), CollError> {
    let n = len(heap, h)?;
    m.steps(n)?;
    let adm = heap.admit_bytes(0)?;
    let detached = heap.install(h, adm, |p, tok| match p {
        HObj::List { items, gen_hi } => {
            let g = gen_of(items, *gen_hi);
            let g = if items.is_empty() { Ok(g) } else { next_gen(g) };
            g.map(|g| {
                let old = items.detach(tok);
                set_gen(items, gen_hi, g);
                old
            })
        }
        _ => Err(CollError::Integrity),
    });
    let detached = match detached {
        Ok(r) => r?,
        Err((e, r)) => {
            if let Some(Ok(d)) = r {
                for v in d.into_items() {
                    v.release(heap);
                }
            }
            return Err(e.into());
        }
    };
    for v in detached.into_items() {
        v.release(heap);
    }
    Ok(())
}

/// A new list holding new references to the same elements, in order, with a fresh identity and generation 0.
/// Storage for exactly `n` elements. Atomic: on any refusal (including a count overflow) no object exists and every
/// count is as before.
pub(crate) fn clone(heap: &mut Heap, h: &Handle, m: &mut Meter<'_>) -> Result<Handle, CollError> {
    let n = len(heap, h)?;
    m.steps(n)?;
    let r = heap.reserve(n * ELEM)?;
    let mut items = match AccountedBuf::try_with_capacity(n, &heap.token_for_reservation(&r)) {
        Ok(b) => b,
        Err(()) => {
            heap.unreserve(r);
            return Err(CollError::Storage);
        }
    };
    for k in 0..n as usize {
        match dup_elem(heap, h, k) {
            Ok(x) => {
                if items.push_within(x).is_err() {
                    unreachable!("capacity reserved for n elements")
                }
            }
            Err(e) => {
                // Undo the increments in reverse order (none reaches zero: each was made from a live reference).
                for v in items.into_items().into_iter().rev() {
                    v.release(heap);
                }
                heap.unreserve(r);
                return Err(e);
            }
        }
    }
    // A refused allocation (an integrity fault; the reservation is already settled) hands the list back: release its
    // references in reverse order.
    heap.alloc(r, HObj::List { items, gen_hi: 0 })
        .map_err(|(e, p)| {
            if let HObj::List { items, .. } = p {
                for v in items.into_items().into_iter().rev() {
                    v.release(heap);
                }
            }
            CollError::from(e)
        })
}
