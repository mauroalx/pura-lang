//! The collection operations of the native context (format v8): the only way a native reads or mutates a list, map
//! or set. Each is a thin wrapper over the collection backend's boundary functions (the same ones the instructions
//! use), so every mutation goes through the accounting and generation choke points: steps and key work are charged
//! before the work, storage grows only through admission, and no native holds raw mutable access to a collection.
//!
//! **Ownership.** A native's arguments are borrowed (the interpreter releases them after the call): a value stored
//! into a collection is duplicated first; a value read out is a new reference. An `Option` result is the call site's
//! declared intrinsic `Option` instance; for a mutation, its object and bytes (and the field storage) are reserved
//! before the collection changes, so no refusal can follow an irreversible change.

use crate::collections::keys::KeyBudget;
use crate::collections::table::{self, Inserted, MapEntry};
use crate::collections::{list, CollError, Meter};
use crate::limits::Limits;
use crate::native::NativeFailure;
use crate::rheap::{Handle as ObjHandle, Reservation};
use crate::value::{HObj, Heap, Value};

use super::NativeCtx;

/// The bytes of an `Option` result object: `Some(x)` holds one value (`None`, none).
const OPTION_BYTES: u64 = std::mem::size_of::<Value>() as u64;

fn fail(e: CollError) -> NativeFailure {
    match e {
        CollError::StepBudget => NativeFailure::StepBudget,
        CollError::KeyWork => NativeFailure::KeyWork,
        CollError::LengthExceeded => NativeFailure::CollectionLength,
        CollError::ObjectLimit => NativeFailure::HeapObjectLimit,
        CollError::ByteLimit => NativeFailure::HeapBytes,
        CollError::Storage => NativeFailure::HeapStorage,
        CollError::KeyNotFound
        | CollError::IndexOutOfBounds
        | CollError::Modified
        | CollError::CountOverflow
        | CollError::Integrity => NativeFailure::HeapIntegrity,
    }
}

fn int(v: &Value) -> Result<i64, NativeFailure> {
    match v {
        Value::Int(i) => Ok(*i),
        _ => Err(NativeFailure::ArgumentContract),
    }
}

/// A collection kind an argument must have (verified; anything else is an integrity fault).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Kind {
    List,
    Map,
    Set,
}

/// The collection handle of an argument of kind `k` (verified; anything else is a contract or integrity fault).
fn coll_handle<'v>(heap: &Heap, v: &'v Value, k: Kind) -> Result<&'v ObjHandle, NativeFailure> {
    let Value::Obj(h) = v else {
        return Err(NativeFailure::ArgumentContract);
    };
    let found = match heap.get(h).map_err(|_| NativeFailure::HeapIntegrity)? {
        HObj::List { .. } => Kind::List,
        HObj::Map(_) => Kind::Map,
        HObj::Set(_) => Kind::Set,
        _ => return Err(NativeFailure::HeapIntegrity),
    };
    if found != k {
        return Err(NativeFailure::HeapIntegrity);
    }
    Ok(h)
}

/// The collection members whose result is an inline `Bool` or `Unit` and that need nothing of the native context but
/// the heap, the step counter and the limits. They have one implementation, [`member`], used by the registered native
/// (through its context) and by the VM's load-time specialized call of the same native (no context): the same
/// checks, charges and effects in the same order.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub(crate) enum Member {
    ListPush = 0,
    ListIsEmpty,
    MapIsEmpty,
    SetIsEmpty,
    MapContainsKey,
    SetInsert,
    SetRemove,
    SetContains,
}

impl Member {
    /// The number of members (codes are `0..COUNT`).
    pub(crate) const COUNT: u8 = 8;

    /// The member with this code, if any. An exhaustive mapping checked at compile time against the discriminants
    /// (see the assertion below): it cannot drift from the enum.
    pub(crate) const fn from_code(c: u8) -> Option<Member> {
        Some(match c {
            0 => Member::ListPush,
            1 => Member::ListIsEmpty,
            2 => Member::MapIsEmpty,
            3 => Member::SetIsEmpty,
            4 => Member::MapContainsKey,
            5 => Member::SetInsert,
            6 => Member::SetRemove,
            7 => Member::SetContains,
            _ => return None,
        })
    }

    /// The native of the catalog this member implements.
    pub(crate) const fn native(self) -> pura_natives::Native {
        use pura_natives::Native as N;
        match self {
            Member::ListPush => N::ListPush,
            Member::ListIsEmpty => N::ListIsEmpty,
            Member::MapIsEmpty => N::MapIsEmpty,
            Member::SetIsEmpty => N::SetIsEmpty,
            Member::MapContainsKey => N::MapContainsKey,
            Member::SetInsert => N::SetInsert,
            Member::SetRemove => N::SetRemove,
            Member::SetContains => N::SetContains,
        }
    }

    /// The catalog name of the native this member implements.
    #[cfg(test)]
    pub(crate) const fn name(self) -> &'static str {
        self.native().name()
    }

    /// Its argument count (the receiver included).
    pub(crate) const fn arity(self) -> u16 {
        match self {
            Member::ListIsEmpty | Member::MapIsEmpty | Member::SetIsEmpty => 1,
            _ => 2,
        }
    }

    /// The type of its result.
    pub(crate) const fn result(self) -> pura_bytecode::ValTy {
        match self {
            Member::ListPush => pura_bytecode::ValTy::Unit,
            _ => pura_bytecode::ValTy::Bool,
        }
    }
}

// Every code maps to the member whose discriminant it is, and nothing lies beyond `COUNT`.
const _: () = {
    let mut c = 0u8;
    while c < Member::COUNT {
        match Member::from_code(c) {
            Some(m) => assert!(m as u8 == c),
            None => panic!("a member code below COUNT has no member"),
        }
        c += 1;
    }
    assert!(Member::from_code(Member::COUNT).is_none());
};

// What a member's implementation assumes about its call is what the catalog declares for its native: the argument
// count, and an inline `Bool` or `Unit` result. A catalog signature that disagrees does not compile.
const _: () = {
    use pura_natives::{Arity, Leaf, Pat, Signature};
    let mut c = 0u8;
    while c < Member::COUNT {
        let Some(m) = Member::from_code(c) else {
            panic!("a member code below COUNT has no member");
        };
        match m.native().arity() {
            Arity::Exactly(n) => assert!(n == m.arity() && (n == 1 || n == 2)),
            Arity::AtLeast(_) => panic!("a member has a fixed arity"),
        }
        let Signature::Generic { ret, .. } = m.native().signature() else {
            panic!("a member's native is generic");
        };
        match (ret, m.result()) {
            (Pat::Leaf(Leaf::Bool), pura_bytecode::ValTy::Bool)
            | (Pat::Leaf(Leaf::Unit), pura_bytecode::ValTy::Unit) => {}
            _ => panic!("a member's result is the catalog's"),
        }
        c += 1;
    }
};

/// Executes `m` on `a` (the receiver) and `b` (the second argument; `Value::Unit` for a one-argument member).
pub(crate) fn member(
    m: Member,
    heap: &mut Heap,
    steps: &mut u64,
    limits: &Limits,
    a: &Value,
    b: &Value,
) -> Result<Value, NativeFailure> {
    match m {
        Member::ListPush => {
            let h = coll_handle(heap, a, Kind::List)?;
            let mut mt = Meter::start(steps, limits).map_err(fail)?;
            let v = b.dup(heap).map_err(NativeFailure::from_heap)?;
            list::push(heap, h, v, &mut mt).map_err(|(e, v)| {
                v.release(heap);
                fail(e)
            })?;
            Ok(Value::Unit)
        }
        Member::ListIsEmpty | Member::MapIsEmpty | Member::SetIsEmpty => {
            let k = match m {
                Member::ListIsEmpty => Kind::List,
                Member::MapIsEmpty => Kind::Map,
                _ => Kind::Set,
            };
            let h = coll_handle(heap, a, k)?;
            Meter::start(steps, limits).map_err(fail)?;
            let n = match k {
                Kind::List => list::len(heap, h),
                Kind::Map => table::body::<MapEntry>(heap, h).map(|t| t.live()),
                Kind::Set => table::body::<Value>(heap, h).map(|t| t.live()),
            }
            .map_err(fail)?;
            Ok(Value::Bool(n == 0))
        }
        Member::MapContainsKey => {
            let h = coll_handle(heap, a, Kind::Map)?;
            let mut kb = KeyBudget::new(limits.max_key_work);
            let mut mt = Meter::start(steps, limits).map_err(fail)?;
            table::contains::<MapEntry>(heap, h, b, &mut kb, &mut mt)
                .map(Value::Bool)
                .map_err(fail)
        }
        Member::SetInsert => {
            let h = coll_handle(heap, a, Kind::Set)?;
            let mut kb = KeyBudget::new(limits.max_key_work);
            let mut mt = Meter::start(steps, limits).map_err(fail)?;
            let key = b.dup(heap).map_err(NativeFailure::from_heap)?;
            match table::insert::<Value>(heap, h, key, Value::Unit, &mut kb, &mut mt, None) {
                Ok((Inserted::New, _)) => Ok(Value::Bool(true)),
                Ok((Inserted::Present(_), _)) => Ok(Value::Bool(false)),
                Err((e, x, y)) => {
                    x.release(heap);
                    y.release(heap);
                    Err(fail(e))
                }
            }
        }
        Member::SetRemove => {
            let h = coll_handle(heap, a, Kind::Set)?;
            let mut kb = KeyBudget::new(limits.max_key_work);
            let mut mt = Meter::start(steps, limits).map_err(fail)?;
            let (out, _) =
                table::remove::<Value>(heap, h, b, &mut kb, &mut mt, None).map_err(fail)?;
            Ok(Value::Bool(out.is_some()))
        }
        Member::SetContains => {
            let h = coll_handle(heap, a, Kind::Set)?;
            let mut kb = KeyBudget::new(limits.max_key_work);
            let mut mt = Meter::start(steps, limits).map_err(fail)?;
            table::contains::<Value>(heap, h, b, &mut kb, &mut mt)
                .map(Value::Bool)
                .map_err(fail)
        }
    }
}

impl<'a> NativeCtx<'a> {
    /// The collection handle of an argument of kind `k`.
    fn coll<'v>(&self, v: &'v Value, k: Kind) -> Result<&'v ObjHandle, NativeFailure> {
        coll_handle(self.heap, v, k)
    }

    /// A member with one implementation shared with the VM's specialized call (see [`member`]).
    pub(crate) fn member(
        &mut self,
        m: Member,
        a: &Value,
        b: &Value,
    ) -> Result<Value, NativeFailure> {
        member(m, self.heap, self.steps, self.limits, a, b)
    }

    fn key_budget(&self) -> KeyBudget {
        KeyBudget::new(self.limits.max_key_work)
    }

    /// The declared `Option` instance, checked before any effect.
    fn option_target(&self) -> Result<u32, NativeFailure> {
        self.wrap_target(0, None)
            .ok_or(NativeFailure::HeapIntegrity)
    }

    /// Field storage for an `Option` result, allocated before any effect (`None` needs none).
    fn option_fields() -> Result<Vec<Value>, NativeFailure> {
        let mut f = Vec::new();
        f.try_reserve_exact(1)
            .map_err(|_| NativeFailure::HeapStorage)?;
        Ok(f)
    }

    /// Builds the `Option` result under a reservation made before the operation's effects. A refusal here is an
    /// integrity fault (the reservation covers the object); the payload is released.
    fn option_reserved(
        &mut self,
        r: Reservation,
        type_idx: u32,
        payload: Option<Value>,
        mut fields: Vec<Value>,
    ) -> Result<Value, NativeFailure> {
        let variant = u32::from(payload.is_some());
        fields.extend(payload);
        if variant == 0 {
            fields = Vec::new();
        }
        match self.heap.alloc(
            r,
            HObj::Comp {
                type_idx,
                variant,
                fields,
            },
        ) {
            Ok(h) => Ok(Value::Obj(h)),
            Err((e, p)) => {
                if let HObj::Comp { fields, .. } = p {
                    for f in fields {
                        f.release(self.heap);
                    }
                }
                Err(NativeFailure::from_heap(e))
            }
        }
    }

    // ---- shared members ----------------------------------------------------------------------------------------

    /// `c.is_empty()`: one step.
    #[cfg(test)]
    pub(crate) fn coll_is_empty(&mut self, c: &Value, k: Kind) -> Result<Value, NativeFailure> {
        let m = match k {
            Kind::List => Member::ListIsEmpty,
            Kind::Map => Member::MapIsEmpty,
            Kind::Set => Member::SetIsEmpty,
        };
        self.member(m, c, &Value::Unit)
    }

    /// `c.clear()`: `1 + n` steps first; entries released after the collection is consistent.
    pub(crate) fn coll_clear(&mut self, c: &Value, k: Kind) -> Result<Value, NativeFailure> {
        let h = self.coll(c, k)?;
        let mut m = Meter::start(&mut *self.steps, self.limits).map_err(fail)?;
        match k {
            Kind::List => list::clear(self.heap, h, &mut m),
            Kind::Map => table::clear::<MapEntry>(self.heap, h, &mut m),
            Kind::Set => table::clear::<Value>(self.heap, h, &mut m),
        }
        .map_err(fail)?;
        Ok(Value::Unit)
    }

    /// `c.clone()`: a shallow, order-preserving copy with a fresh identity (admitted before any entry is shared).
    pub(crate) fn coll_clone(&mut self, c: &Value, k: Kind) -> Result<Value, NativeFailure> {
        let h = self.coll(c, k)?;
        let mut m = Meter::start(&mut *self.steps, self.limits).map_err(fail)?;
        match k {
            Kind::List => list::clone(self.heap, h, &mut m),
            Kind::Map => table::clone::<MapEntry>(self.heap, h, &mut m),
            Kind::Set => table::clone::<Value>(self.heap, h, &mut m),
        }
        .map(Value::Obj)
        .map_err(fail)
    }

    // ---- List ---------------------------------------------------------------------------------------------------

    /// `xs.remove(i)`: the element, transferred to the caller; out of range is the controlled `IndexOutOfBounds`.
    pub(crate) fn list_remove(&mut self, xs: &Value, i: &Value) -> Result<Value, NativeFailure> {
        let h = self.coll(xs, Kind::List)?;
        let i = int(i)?;
        let len = list::len(self.heap, h).map_err(fail)?;
        let idx = u64::try_from(i)
            .ok()
            .filter(|&x| x < len)
            .ok_or(NativeFailure::IndexOutOfBounds { index: i, len })?;
        let mut m = Meter::start(&mut *self.steps, self.limits).map_err(fail)?;
        list::remove(self.heap, h, idx, &mut m).map_err(fail)
    }

    /// `xs.get(i)`: `Some(element)` or `None` (out of range is an expected miss, not an error).
    pub(crate) fn list_get(&mut self, xs: &Value, i: &Value) -> Result<Value, NativeFailure> {
        let h = self.coll(xs, Kind::List)?;
        let i = int(i)?;
        Meter::start(&mut *self.steps, self.limits).map_err(fail)?;
        let len = list::len(self.heap, h).map_err(fail)?;
        match u64::try_from(i).ok().filter(|&x| x < len) {
            Some(idx) => {
                let v = list::get(self.heap, h, idx).map_err(fail)?;
                self.wrap(1, Some(v))
            }
            None => self.wrap(0, None),
        }
    }

    // ---- Map ----------------------------------------------------------------------------------------------------

    /// `m.get(k)`: `Some(value)` or `None`.
    pub(crate) fn map_get(&mut self, mv: &Value, k: &Value) -> Result<Value, NativeFailure> {
        let h = self.coll(mv, Kind::Map)?;
        let mut kb = self.key_budget();
        let mut m = Meter::start(&mut *self.steps, self.limits).map_err(fail)?;
        match table::get(self.heap, h, k, &mut kb, &mut m).map_err(fail)? {
            Some(v) => self.wrap(1, Some(v)),
            None => self.wrap(0, None),
        }
    }

    /// `m.insert(k, v)`: the previous value (`Some`) or `None`; the result is reserved before the map changes.
    pub(crate) fn map_insert(
        &mut self,
        mv: &Value,
        k: &Value,
        v: &Value,
    ) -> Result<Value, NativeFailure> {
        let h = self.coll(mv, Kind::Map)?;
        let ty = self.option_target()?;
        let fields = Self::option_fields()?;
        let mut kb = self.key_budget();
        let mut m = Meter::start(&mut *self.steps, self.limits).map_err(fail)?;
        let key = k.dup(self.heap).map_err(NativeFailure::from_heap)?;
        let val = match v.dup(self.heap) {
            Ok(x) => x,
            Err(e) => {
                key.release(self.heap);
                return Err(NativeFailure::from_heap(e));
            }
        };
        let (ins, res) =
            table::insert::<MapEntry>(self.heap, h, key, val, &mut kb, &mut m, Some(OPTION_BYTES))
                .map_err(|(e, a, b)| {
                    a.release(self.heap);
                    b.release(self.heap);
                    fail(e)
                })?;
        let res = res.ok_or(NativeFailure::HeapIntegrity)?;
        let old = match ins {
            Inserted::New => None,
            Inserted::Present(Some(old)) => Some(old),
            Inserted::Present(None) => {
                self.heap.unreserve(res);
                return Err(NativeFailure::HeapIntegrity);
            }
        };
        self.option_reserved(res, ty, old, fields)
    }

    /// `m.remove(k)`: the removed value (`Some`, transferred) or `None`; the result is reserved before the map changes.
    pub(crate) fn map_remove(&mut self, mv: &Value, k: &Value) -> Result<Value, NativeFailure> {
        let h = self.coll(mv, Kind::Map)?;
        let ty = self.option_target()?;
        let fields = Self::option_fields()?;
        let mut kb = self.key_budget();
        let mut m = Meter::start(&mut *self.steps, self.limits).map_err(fail)?;
        let (out, res) =
            table::remove::<MapEntry>(self.heap, h, k, &mut kb, &mut m, Some(OPTION_BYTES))
                .map_err(fail)?;
        let res = res.ok_or(NativeFailure::HeapIntegrity)?;
        self.option_reserved(res, ty, out, fields)
    }

    // ---- Set ----------------------------------------------------------------------------------------------------

    /// `Set::from(xs)`: a new set of the list's elements in list order, the first occurrence kept.
    pub(crate) fn set_from(&mut self, xs: &Value) -> Result<Value, NativeFailure> {
        let h = self.coll(xs, Kind::List)?;
        let kw = self.limits.max_key_work;
        let mut m = Meter::start(&mut *self.steps, self.limits).map_err(fail)?;
        table::set_from_list(self.heap, h, kw, &mut m)
            .map(Value::Obj)
            .map_err(fail)
    }
}
