//! Execution of the collection and weak-reference instructions (bytecode v8). Every instruction runs through the
//! general dispatch as a single out-of-line call into this module, which drives the collection backend
//! ([`crate::collections`]): the dispatch has already charged the instruction's base step, so each operation continues
//! with [`Meter::after_base`]; key work is bounded by `Limits::max_key_work` in every execution mode.
//!
//! The verifier has established every operand's exact type (collection values carry no runtime type identity), so the
//! kind of a collection object is read from the heap, and a kind other than the verified one is an integrity fault.
//!
//! **Ownership.** A value read from a register is duplicated before it enters a collection; a value a refused
//! operation hands back is released; a value read out of a collection is a new reference, written to its destination
//! (the write releases the destination's previous value). An operation computes its result before any register is
//! written, so a refused operation changes no register.
//!
//! **Iteration state** (hidden registers `[s, s + 3)`, readable only by `IterNext`): a new reference to the
//! collection; the position and the mode, packed as `mode << 48 | position` (positions are below `2^32`); and the
//! structural-generation snapshot, bit-cast to `Int`.

use pura_bytecode::{CollCtor, Instr, IterMode, Reg};

use crate::collections::keys::KeyBudget;
use crate::collections::table::{self, Inserted, MapEntry};
use crate::collections::{list, CollError, Meter};
use crate::error::VmError;
use crate::frame::ExecState;
use crate::limits::{Limits, StepPolicy};
use crate::rheap::Handle;
use crate::value::{HObj, Heap, Value};

const MODE_SHIFT: u32 = 48;
const POS_MASK: u64 = (1 << MODE_SHIFT) - 1;

/// The controlled error of a refused collection operation.
fn vm_err(e: CollError, func: u32, pc: u32, limits: &Limits) -> VmError {
    use crate::value::HeapError as H;
    match e {
        CollError::StepBudget => VmError::StepBudgetExceeded {
            max: match limits.steps {
                StepPolicy::Finite(b) => b.get(),
                StepPolicy::Ordinary => u64::MAX,
            },
        },
        CollError::KeyWork => VmError::KeyWorkLimitExceeded {
            func,
            pc,
            max: limits.max_key_work,
        },
        CollError::KeyNotFound => VmError::KeyNotFound { func, pc },
        CollError::Modified => VmError::CollectionModifiedDuringIteration { func, pc },
        CollError::LengthExceeded => VmError::CollectionLengthExceeded { func, pc },
        CollError::ObjectLimit => VmError::from_heap(H::ObjectLimit, limits),
        CollError::ByteLimit => VmError::from_heap(H::ByteLimit, limits),
        CollError::Storage => VmError::from_heap(H::Storage, limits),
        // An index is checked here before the backend runs (with the index and length reported); a backend index
        // refusal is a broken invariant, like a count overflow or an integrity fault.
        CollError::IndexOutOfBounds | CollError::CountOverflow | CollError::Integrity => {
            VmError::HeapIntegrity
        }
    }
}

/// The kind of the collection object behind `h`.
fn kind_of(heap: &Heap, h: &Handle) -> Result<CollCtor, VmError> {
    match heap.get(h).map_err(|_| VmError::HeapIntegrity)? {
        HObj::List { .. } => Ok(CollCtor::List),
        HObj::Map(_) => Ok(CollCtor::Map),
        HObj::Set(_) => Ok(CollCtor::Set),
        _ => Err(VmError::HeapIntegrity),
    }
}

/// The list index `i` as a position below `len`, or the controlled `IndexOutOfBounds` (a negative index is out of
/// range; no wrapping).
fn list_index(i: i64, len: u64, func: u32, pc: u32) -> Result<u64, VmError> {
    u64::try_from(i)
        .ok()
        .filter(|&x| x < len)
        .ok_or(VmError::IndexOutOfBounds {
            func,
            pc,
            index: i,
            len,
        })
}

/// `CollNew`: an empty collection of kind `ctor` with storage for `reserve` entries, admitted and allocated before
/// anything else.
#[inline(never)]
pub(crate) fn coll_new(
    state: &mut ExecState,
    dst: Reg,
    ctor: CollCtor,
    reserve: u32,
    func: u32,
    pc: u32,
    limits: &Limits,
) -> Result<(), VmError> {
    let (mut f, steps) = state.top_mut_and_steps();
    let mut m = Meter::after_base(steps, limits);
    let n = u64::from(reserve);
    let h = match ctor {
        CollCtor::List => list::new(f.heap, n, &mut m),
        CollCtor::Map => table::new::<MapEntry>(f.heap, n, &mut m),
        CollCtor::Set => table::new::<Value>(f.heap, n, &mut m),
        CollCtor::Weak => return Err(VmError::HeapIntegrity),
    }
    .map_err(|e| vm_err(e, func, pc, limits))?;
    f.write(dst, Value::Obj(h));
    f.pc += 1;
    Ok(())
}

/// `Upgrade`: `Some(collection)` (variant 1 of the `Option` instance `option`) when the weak reference names a live
/// object of this heap, `None` (variant 0) when its target was destroyed; a foreign reference is a latched integrity
/// fault. The `Option` object is admitted like any construction.
#[inline(never)]
pub(crate) fn upgrade(
    state: &mut ExecState,
    dst: Reg,
    src: Reg,
    option: u32,
    pc: u32,
    limits: &Limits,
) -> Result<(), VmError> {
    let (mut f, _) = state.top_mut_and_steps();
    let w = match f.read(src, pc)? {
        Value::Weak(w) => *w,
        _ => return Err(VmError::HeapIntegrity),
    };
    let payload = match f
        .heap
        .upgrade(&w)
        .map_err(|e| VmError::from_heap(e, limits))?
    {
        Some(h) => HObj::Comp {
            type_idx: option,
            variant: 1,
            fields: vec![Value::Obj(h)],
        },
        None => HObj::Comp {
            type_idx: option,
            variant: 0,
            fields: Vec::new(),
        },
    };
    f.alloc_into(dst, payload, limits)?;
    f.pc += 1;
    Ok(())
}

/// Executes `CollExtend`, `IndexGet`, `IndexSet`, `Len`, `IterInit`, `IterNext` and `MakeWeak`.
#[inline(never)]
pub(crate) fn exec(
    state: &mut ExecState,
    instr: &Instr,
    func: u32,
    pc: u32,
    limits: &Limits,
) -> Result<(), VmError> {
    let (mut f, steps) = state.top_mut_and_steps();
    exec_on(&mut f, steps, instr, func, pc, limits)
}

/// The single semantic implementation of the collection instructions, on the top frame's view and the step counter: run
/// by the general dispatch (through [`exec`]) and by the extension tier (`ext`, for `IndexGet`, `IndexSet` and `Len`).
/// Advances the frame's pc (or jumps, for `IterNext`) exactly as the general dispatch expects; a caller that keeps its
/// own pc (the simple loop) overwrites it.
#[inline(never)]
pub(crate) fn exec_on(
    f: &mut crate::frame::FrameMut<'_>,
    steps: &mut u64,
    instr: &Instr,
    func: u32,
    pc: u32,
    limits: &Limits,
) -> Result<(), VmError> {
    let err = |e| vm_err(e, func, pc, limits);
    match *instr {
        Instr::CollExtend { coll, base, count } => {
            let kind = {
                let (h, heap) = f.obj_and_heap(coll, pc)?;
                kind_of(heap, h)?
            };
            let per = if kind == CollCtor::Map { 2 } else { 1 };
            for i in 0..u32::from(count) {
                // Each entry is one insertion with its own charges and key-work budget (so the outcome does not
                // depend on chunk width), within the capacity admitted at construction when it suffices and as an
                // ordinary insertion past it; the first entry's base step is the dispatch step. Entries are not
                // batched: a refused entry changes nothing and returns, the entries before it stay committed and
                // the entries after it do not run (no rollback; see the instruction's documentation).
                let r0 = Reg(base.0 + per * i);
                let k = f.dup_reg(r0, pc)?;
                let v = if kind == CollCtor::Map {
                    match f.dup_reg(Reg(r0.0 + 1), pc) {
                        Ok(v) => v,
                        Err(e) => {
                            k.release(f.heap);
                            return Err(e);
                        }
                    }
                } else {
                    Value::Unit
                };
                let mut m = if i == 0 {
                    Ok(Meter::after_base(steps, limits))
                } else {
                    Meter::start(steps, limits)
                };
                let (h, heap) = match (f.obj_and_heap(coll, pc), &mut m) {
                    (Ok(x), Ok(_)) => x,
                    (Ok((_, heap)), Err(e)) => {
                        let e = err(*e);
                        k.release(heap);
                        v.release(heap);
                        return Err(e);
                    }
                    (Err(e), _) => {
                        k.release(f.heap);
                        v.release(f.heap);
                        return Err(e);
                    }
                };
                let m = m.as_mut().map_err(|_| VmError::HeapIntegrity)?;
                let mut kb = KeyBudget::new(limits.max_key_work);
                let r = match kind {
                    CollCtor::List => list::extend_entry(heap, h, k, m)
                        .map(|()| (Inserted::New, None))
                        .map_err(|(e, k)| (e, k, Value::Unit)),
                    // An ordinary insertion: within the capacity its `CollNew` admitted (every entry of a
                    // construction) it needs no maintenance; past it, it grows or compacts as any insertion does,
                    // charged before the work.
                    CollCtor::Map => table::insert::<MapEntry>(heap, h, k, v, &mut kb, m, None),
                    CollCtor::Set => table::insert::<Value>(heap, h, k, v, &mut kb, m, None),
                    CollCtor::Weak => Err((CollError::Integrity, k, v)),
                };
                match r {
                    Ok((Inserted::New, _)) => {}
                    // A repeated key: a map takes the later value and releases the replaced one; a set keeps its
                    // element (and its argument key is released by the insertion).
                    Ok((Inserted::Present(old), _)) => {
                        if let Some(old) = old {
                            old.release(heap);
                        }
                    }
                    Err((e, k, v)) => {
                        k.release(heap);
                        v.release(heap);
                        return Err(err(e));
                    }
                }
            }
            f.pc += 1;
        }
        Instr::IndexGet { dst, coll, key } => {
            index_get(
                &mut crate::ext::OpCtx::new(f, steps, limits, func, pc),
                dst,
                coll,
                key,
            )?;
            f.pc += 1;
        }
        Instr::IndexSet { coll, key, src } => {
            index_set(
                &mut crate::ext::OpCtx::new(f, steps, limits, func, pc),
                coll,
                key,
                src,
            )?;
            f.pc += 1;
        }
        Instr::MapSetInt { map, key, src, .. } => {
            map_set_int(
                &mut crate::ext::OpCtx::new(f, steps, limits, func, pc),
                map,
                key,
                src,
            )?;
            f.pc += 1;
        }
        Instr::Len { dst, coll } => {
            len(
                &mut crate::ext::OpCtx::new(f, steps, limits, func, pc),
                dst,
                coll,
            )?;
            f.pc += 1;
        }
        Instr::CollKey { op, dst, coll, key } => {
            crate::exec::coll_key_entry(
                &mut crate::ext::OpCtx::new(f, steps, limits, func, pc),
                crate::ext::key_member_code(op),
                dst,
                coll,
                key,
            )?;
            f.pc += 1;
        }
        Instr::IterInit {
            state: s,
            coll,
            mode,
        } => {
            let gen = {
                let (h, heap) = f.obj_and_heap(coll, pc)?;
                match kind_of(heap, h)? {
                    CollCtor::List => list::generation(heap, h).map_err(err)?,
                    CollCtor::Map => table::body::<MapEntry>(heap, h).map_err(err)?.generation(),
                    CollCtor::Set => table::body::<Value>(heap, h).map_err(err)?.generation(),
                    CollCtor::Weak => return Err(VmError::HeapIntegrity),
                }
            };
            let held = f.dup_reg(coll, pc)?;
            f.write(s, held);
            f.write_int(Reg(s.0 + 1), i64::from(mode.to_byte()) << MODE_SHIFT);
            f.write_int(Reg(s.0 + 2), gen as i64); // bit-cast; compared bit for bit
            f.pc += 1;
        }
        // Format 11: the general-dispatch form of a compiled map match (registers above 2^16); the same
        // implementation as the simple loop's arm.
        Instr::MapMatch {
            op,
            map,
            key,
            dst,
            val,
            none,
        } => {
            let flags =
                crate::compact::map_match_flags(op, dst, val).ok_or(VmError::HeapIntegrity)?;
            let next = crate::exec::map_match(
                f,
                steps,
                limits,
                func,
                pc as usize,
                &crate::exec::MapMatchOps {
                    map,
                    key,
                    dst: dst.unwrap_or(Reg(0)),
                    flags,
                    none: none.0,
                },
            )?;
            f.pc = next;
        }
        Instr::IterNext {
            state: s,
            dst,
            dst2,
            exit,
        } => {
            let packed = f.read_int(Reg(s.0 + 1), pc)? as u64;
            let snap = f.read_int(Reg(s.0 + 2), pc)? as u64;
            let mode = u8::try_from(packed >> MODE_SHIFT)
                .ok()
                .and_then(IterMode::from_byte)
                .ok_or(VmError::HeapIntegrity)?;
            let pos = packed & POS_MASK;
            let next = {
                let (h, heap) = f.obj_and_heap(s, pc)?;
                step(heap, h, mode, pos, snap).map_err(err)?
            };
            match next {
                Some((p, a, b)) => {
                    f.write(dst, a);
                    match (dst2, b) {
                        (Some(d2), Some(b)) => f.write(d2, b),
                        (None, None) => {}
                        (_, b) => {
                            if let Some(b) = b {
                                b.release(f.heap);
                            }
                            return Err(VmError::HeapIntegrity);
                        }
                    }
                    f.write_int(
                        Reg(s.0 + 1),
                        ((u64::from(mode.to_byte()) << MODE_SHIFT) | p) as i64,
                    );
                    f.pc += 1;
                }
                None => {
                    // Exhausted: the hidden reference is released by writing `Unit` over the state window.
                    for i in 0..3 {
                        f.write(Reg(s.0 + i), Value::Unit);
                    }
                    f.pc = exit.0 as usize;
                }
            }
        }
        Instr::MakeWeak { dst, src } => {
            let w = {
                let (h, heap) = f.obj_and_heap(src, pc)?;
                kind_of(heap, h)?;
                heap.downgrade(h)
                    .map_err(|e| VmError::from_heap(e, limits))?
            };
            f.write(dst, Value::Weak(w));
            f.pc += 1;
        }
        _ => return Err(VmError::HeapIntegrity),
    }
    Ok(())
}

/// One iteration step from position `pos` (O(1) work: a run of removed slots is skipped in one jump): the next
/// position and the yielded value(s), or `None` at the end. A structural change since the snapshot is refused first.
fn step(
    heap: &mut Heap,
    h: &Handle,
    mode: IterMode,
    pos: u64,
    snap: u64,
) -> Result<Option<(u64, Value, Option<Value>)>, CollError> {
    match kind_of(heap, h).map_err(|_| CollError::Integrity)? {
        CollCtor::List => {
            if list::generation(heap, h)? != snap {
                return Err(CollError::Modified);
            }
            if pos >= list::len(heap, h)? {
                return Ok(None);
            }
            let v = list::get(heap, h, pos)?;
            Ok(Some(match mode {
                IterMode::Enumerate => (pos + 1, Value::Int(pos as i64), Some(v)),
                _ => (pos + 1, v, None),
            }))
        }
        CollCtor::Map => match table::iter_next::<MapEntry>(heap, h, pos, snap)? {
            None => Ok(None),
            Some(q) => {
                let slot = usize::try_from(q).map_err(|_| CollError::Integrity)?;
                Ok(Some(match mode {
                    IterMode::Keys => (
                        q + 1,
                        table::dup_slot_part::<MapEntry>(heap, h, slot, false)?,
                        None,
                    ),
                    IterMode::Values => (
                        q + 1,
                        table::dup_slot_part::<MapEntry>(heap, h, slot, true)?,
                        None,
                    ),
                    _ => {
                        let k = table::dup_slot_part::<MapEntry>(heap, h, slot, false)?;
                        match table::dup_slot_part::<MapEntry>(heap, h, slot, true) {
                            Ok(v) => (q + 1, k, Some(v)),
                            Err(e) => {
                                k.release(heap);
                                return Err(e);
                            }
                        }
                    }
                }))
            }
        },
        CollCtor::Set => match table::iter_next::<Value>(heap, h, pos, snap)? {
            None => Ok(None),
            Some(q) => {
                let slot = usize::try_from(q).map_err(|_| CollError::Integrity)?;
                Ok(Some((
                    q + 1,
                    table::dup_slot_part::<Value>(heap, h, slot, false)?,
                    None,
                )))
            }
        },
        CollCtor::Weak => Err(CollError::Integrity),
    }
}

/// The single semantic owner of `index_get` (run by the general dispatch through [`exec_on`] and by the extension tier).
/// Does not advance the pc.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn index_get(
    cx: &mut crate::ext::OpCtx<'_, '_>,
    dst: Reg,
    coll: Reg,
    key: Reg,
) -> Result<(), VmError> {
    // The common case first: an in-range `Int` index into a `List` holding an inline element (no charge beyond the
    // instruction's own step, as in the full path below; any other case runs the full path).
    if let Some(v) = cx.f.list_get_inline(coll, key) {
        cx.f.write(dst, v);
        return Ok(());
    }
    let (f, steps, func, pc, limits) = (&mut *cx.f, &mut *cx.steps, cx.func, cx.pc, cx.limits);
    let err = |e| vm_err(e, func, pc, limits);
    let _ = (&steps, &err);
    // One resolution of the collection handle; the key is borrowed (a read needs no owned key). An inline
    // result is copied from the resolved body; a heap-valued one is duplicated through the heap afterwards.
    // Flat locals only (no enum carrying a `Value` between the phases).
    let i = f.read_int(key, pc);
    let (h, k, heap) = f.coll_key_and_heap(coll, key, pc)?;
    let mut v = Value::Unit;
    let mut dup_list = u64::MAX;
    let mut dup_map = u32::MAX;
    match heap.get(h).map_err(|_| VmError::HeapIntegrity)? {
        HObj::List { items, .. } => {
            let idx = list_index(i?, items.len() as u64, func, pc)?;
            match items.get(idx as usize).and_then(Value::inline_copy) {
                Some(x) => v = x,
                None => dup_list = idx,
            }
        }
        obj @ HObj::Map(_) => {
            let t = <MapEntry as table::Kind>::body(obj).ok_or(VmError::HeapIntegrity)?;
            let mut m = Meter::after_base(steps, limits);
            let mut kb = KeyBudget::new(limits.max_key_work);
            let r = table::find_in(t, heap, k, &mut kb, &mut m)
                .map_err(err)?
                .ok_or(VmError::KeyNotFound { func, pc })?;
            match table::value_at(t, r).map_err(err)?.inline_copy() {
                Some(x) => v = x,
                None => dup_map = r,
            }
        }
        _ => return Err(VmError::HeapIntegrity),
    }
    if dup_list != u64::MAX {
        v = list::get(heap, h, dup_list).map_err(err)?;
    } else if dup_map != u32::MAX {
        v = table::dup_value(heap, h, dup_map as usize).map_err(err)?;
    }
    f.write(dst, v);
    Ok(())
}

/// The single semantic owner of `index_set` (run by the general dispatch through [`exec_on`] and by the extension tier).
/// Does not advance the pc.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn index_set(
    cx: &mut crate::ext::OpCtx<'_, '_>,
    coll: Reg,
    key: Reg,
    src: Reg,
) -> Result<(), VmError> {
    let (f, steps, func, pc, limits) = (&mut *cx.f, &mut *cx.steps, cx.func, cx.pc, cx.limits);
    let err = |e| vm_err(e, func, pc, limits);
    let _ = (&steps, &err);
    let i = f.read_int(key, pc);
    let k = f.dup_reg(key, pc)?;
    let v = match f.dup_reg(src, pc) {
        Ok(v) => v,
        Err(e) => {
            k.release(f.heap);
            return Err(e);
        }
    };
    let (h, heap) = match f.obj_and_heap(coll, pc) {
        Ok(x) => x,
        Err(e) => {
            k.release(f.heap);
            v.release(f.heap);
            return Err(e);
        }
    };
    // An `Int` key resolves the receiver once (`table::map_set_int_flat`: the kind check, then for a map
    // the whole index write); a list hands the value back and continues below without a second kind check.
    let (v, kind) = if let (&Value::Int(key), true) = (&k, table::map_flat_on()) {
        let mut m = Meter::after_base(steps, limits);
        let mut kb = KeyBudget::new(limits.max_key_work);
        match table::map_set_int_flat(heap, h, key, v, &mut kb, &mut m) {
            table::MapSetInt::Done(Ok(old)) => {
                // Replacement: the old value is released after the map is consistent.
                if let Some(old) = old {
                    old.release(heap);
                }
                return Ok(());
            }
            table::MapSetInt::Done(Err((e, k, v))) => {
                k.release(heap);
                v.release(heap);
                return Err(err(e));
            }
            table::MapSetInt::NotColl(v) => (v, Err(VmError::HeapIntegrity)),
            table::MapSetInt::List(v) => (v, Ok(CollCtor::List)),
        }
    } else {
        (v, kind_of(heap, h))
    };
    let r = match kind {
        Ok(CollCtor::List) => {
            k.release(heap);
            match i.and_then(|i| {
                list::len(heap, h)
                    .map_err(err)
                    .and_then(|len| list_index(i, len, func, pc))
            }) {
                Ok(idx) => list::set(heap, h, idx, v).map_err(|(e, v)| {
                    v.release(heap);
                    err(e)
                }),
                Err(e) => {
                    v.release(heap);
                    Err(e)
                }
            }
        }
        Ok(CollCtor::Map) => {
            let mut m = Meter::after_base(steps, limits);
            let mut kb = KeyBudget::new(limits.max_key_work);
            // An `Int` key took `table::map_set_int_flat` above.
            let r = table::insert::<MapEntry>(heap, h, k, v, &mut kb, &mut m, None);
            match r {
                Ok((Inserted::New, _)) => Ok(()),
                // Replacement: the old value is released after the map is consistent.
                Ok((Inserted::Present(old), _)) => {
                    if let Some(old) = old {
                        old.release(heap);
                    }
                    Ok(())
                }
                Err((e, k, v)) => {
                    k.release(heap);
                    v.release(heap);
                    Err(err(e))
                }
            }
        }
        Ok(CollCtor::Set | CollCtor::Weak) | Err(_) => {
            k.release(heap);
            v.release(heap);
            Err(VmError::HeapIntegrity)
        }
    };
    r?;
    Ok(())
}

/// Format 12: the single semantic owner of `MapSetInt map, key, src` (run by the general dispatch through
/// [`exec_on`] and by the extension tier): exactly [`index_set`] on a map with an `Int` key, without the list arm, the
/// kind dispatch and the duplications that case does not need. In [`index_set`]'s order: the key register (an
/// uninitialized register is the controlled fault), the value register (likewise), the map register (likewise; not a
/// heap reference: an integrity fault); then `table::map_set_int_flat` (receiver resolution and kind check, key
/// pre-walk, units, search, replacement or insertion, every charge and refusal in its order). The verifier admits it
/// only on a `Map<Int, V>` receiver with an `Int` key and a `V` source (`V` an inline scalar), so a key that is not an
/// `Int`, a value that is not inline and a receiver that is not a map are integrity faults (unreachable for verified
/// code). Does not advance the pc.
#[inline(never)]
pub(crate) fn map_set_int(
    cx: &mut crate::ext::OpCtx<'_, '_>,
    map: Reg,
    key: Reg,
    src: Reg,
) -> Result<(), VmError> {
    // Test seam: with the flattened `Int`-key paths off, the generic index write (the same semantics).
    #[cfg(test)]
    if !table::map_flat_on() {
        return index_set(cx, map, key, src);
    }
    #[cfg(test)]
    MAP_SET_INT_RUNS.with(|c| c.set(c.get() + 1));
    let (f, steps, func, pc, limits) = (&mut *cx.f, &mut *cx.steps, cx.func, cx.pc, cx.limits);
    let k = match *f.read(key, pc)? {
        Value::Int(k) => k,
        _ => return Err(VmError::HeapIntegrity),
    };
    let v = f
        .read(src, pc)?
        .inline_copy()
        .ok_or(VmError::HeapIntegrity)?;
    let (h, heap) = f.obj_and_heap(map, pc)?;
    let mut m = Meter::after_base(steps, limits);
    let mut kb = KeyBudget::new(limits.max_key_work);
    match table::map_set_int_flat(heap, h, k, v, &mut kb, &mut m) {
        table::MapSetInt::Done(Ok(old)) => {
            // Replacement: the old value is released after the map is consistent.
            if let Some(old) = old {
                old.release(heap);
            }
            // Test seam: an integrity fault latched by this write (defect injection; the next instruction's check point
            // must refuse).
            #[cfg(test)]
            if LATCH_AFTER_MAP_SET.with(|c| c.replace(false)) {
                heap.latch_for_test();
            }
            Ok(())
        }
        table::MapSetInt::Done(Err((e, k, v))) => {
            k.release(heap);
            v.release(heap);
            Err(vm_err(e, func, pc, limits))
        }
        table::MapSetInt::NotColl(v) | table::MapSetInt::List(v) => {
            v.release(heap);
            Err(VmError::HeapIntegrity)
        }
    }
}

#[cfg(test)]
thread_local! {
    /// Typed map index writes run by [`map_set_int`]'s own path (path probe).
    pub(crate) static MAP_SET_INT_RUNS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// With it set, the next completed typed map index write latches an integrity fault (defect injection).
    pub(crate) static LATCH_AFTER_MAP_SET: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// The single semantic owner of `len` (run by the general dispatch through [`exec_on`] and by the extension tier).
/// Does not advance the pc.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn len(cx: &mut crate::ext::OpCtx<'_, '_>, dst: Reg, coll: Reg) -> Result<(), VmError> {
    let (f, steps, func, pc, limits) = (&mut *cx.f, &mut *cx.steps, cx.func, cx.pc, cx.limits);
    let err = |e| vm_err(e, func, pc, limits);
    let _ = (&steps, &err);
    // One resolution of the collection handle.
    let n = {
        let (h, heap) = f.obj_and_heap(coll, pc)?;
        match heap.get(h).map_err(|_| VmError::HeapIntegrity)? {
            HObj::List { items, .. } => items.len() as u64,
            obj @ HObj::Map(_) => <MapEntry as table::Kind>::body(obj)
                .ok_or(VmError::HeapIntegrity)?
                .live(),
            obj @ HObj::Set(_) => <Value as table::Kind>::body(obj)
                .ok_or(VmError::HeapIntegrity)?
                .live(),
            _ => return Err(VmError::HeapIntegrity),
        }
    };
    f.write_int(dst, i64::try_from(n).map_err(|_| VmError::HeapIntegrity)?);
    Ok(())
}
