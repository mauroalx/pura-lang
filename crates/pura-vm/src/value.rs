//! Runtime values (compact representation).
//!
//! A [`Value`] is a 16-byte datum with **no destructor** that is neither `Copy` nor `Clone`. Scalars (`Int`, `Float`,
//! `Bool`, `Unit`), plain function values ([`PlainFunc`]: function, signature identity and an interned type-environment
//! id) and native resource handles are stored inline. Everything that is reference counted — strings, records/enums,
//! cells, closures and `Error` values — lives in the run's object heap (`crate::rheap`) and is reached through a
//! private, branded, linear `Handle`: a second reference is obtained only through the heap's validated `dup` and a
//! reference ends only through the heap's `release` (ownership transitions are explicit and auditable).
//!
//! Semantics are unchanged by the representation: records/enums are **values** with **structural** equality and
//! copy-on-write field stores; cells and closures have identity; plain function values compare by function and type
//! arguments; strings are immutable. See `docs/internals/vm-type-safety.md` for the type-safety argument.

use std::collections::HashMap;
use std::rc::Rc;

use pura_bytecode::{ClosedArg, Const, ValTy};

use crate::resources::ErrorObj;
pub(crate) use crate::rheap::{Handle, HeapError};
use crate::rheap::{HeapLimits, Payload};

/// The run's object heap.
pub(crate) type Heap = crate::rheap::Heap<HObj>;

/// One heap object.
#[derive(Debug)]
pub(crate) enum HObj {
    /// An immutable UTF-8 string (no handles inside; export is an `Rc` clone).
    Str(Rc<str>),
    /// A record or enum value: nominal type, variant and owned fields (value semantics, copy-on-write).
    Comp {
        type_idx: u32,
        variant: u32,
        fields: Vec<Value>,
    },
    /// A cell: an identity-bearing reference to one mutable content value.
    /// (Format v9: also the **closed** state of an upvalue; see [`HObj::OpenCell`].)
    Cell(Value),
    /// An **open** upvalue (format v9): the cell of a captured variable that still lives in its declaring frame, at
    /// this absolute index of the run's register storage. It owns nothing: the variable's value is owned by that
    /// register. It is closed — replaced in place by [`HObj::Cell`] holding the register's value — before the
    /// declaring frame's registers are released (by every frame-exit path, see `ExecState::close_upvals_from`), so the
    /// index always designates a register of a live frame while the object is open.
    OpenCell(u32),
    /// A closure instance: its body function, signature identity, interned type environment and captured values.
    Closure {
        func: u32,
        sig: u32,
        tenv: u32,
        caps: Vec<Value>,
    },
    /// An immutable `Error` value (no handles inside; export is an `Rc` clone).
    Error(Rc<ErrorObj>),
    /// A list: accounted element storage and the high half of its structural generation (the low half is the
    /// storage's owner word, keeping this variant within the object size).
    List {
        items: crate::rheap::AccountedBuf<Value>,
        gen_hi: u32,
    },
    /// A map: its body (slots and key index) in a one-element vector.
    Map(Vec<crate::collections::table::Table<crate::collections::table::MapEntry>>),
    /// A set: its body in a one-element vector.
    Set(Vec<crate::collections::table::Table<Value>>),
    /// An opaque value of the native catalog's value type `ty`: immutable, built only by a native of that type, with no
    /// handle or other object inside.
    Opaque {
        ty: OpaqueTy,
        payload: OpaquePayload,
    },
}

/// The type of an opaque value: its id in the run's catalog (the verifier's `ValTy::Opaque` identity) and its catalog
/// key (whose definition declares the type's capabilities). Built only from a catalog, so the two always agree.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct OpaqueTy {
    id: u16,
    key: pura_natives::ValueType,
    /// Aligns the type to 4 bytes, so the `HObj::Opaque` fields start at offset 4 like every other variant's and the
    /// object's discriminant keeps its 4-byte encoding (a 2-aligned field at offset 2 narrowed it to 2 bytes, which
    /// changed the code of every `match` on a heap object).
    _align: [u32; 0],
}

impl OpaqueTy {
    /// The type of value type `key` in `catalog`, or `None` when the catalog does not have it.
    pub(crate) const fn in_catalog(
        catalog: pura_natives::Catalog,
        key: pura_natives::ValueType,
    ) -> Option<OpaqueTy> {
        match catalog.value_type_id(key) {
            Some(id) => Some(OpaqueTy {
                id,
                key,
                _align: [],
            }),
            None => None,
        }
    }

    /// The value-type id in the run's catalog.
    pub(crate) const fn id(self) -> u16 {
        self.id
    }

    /// Whether the type declares capability `c` (its catalog definition; never inferred from a value).
    pub(crate) const fn declares(self, c: pura_natives::Caps) -> bool {
        self.key.def().caps.contains(c)
    }

    /// The representation every value of the type has (its catalog definition).
    pub(crate) const fn repr(self) -> pura_natives::ValueRepr {
        self.key.def().repr
    }
}

/// The payload of an opaque value: a closed set of representations (no type-erased payload). The representation is
/// the one the value's type declares (`OpaqueTy::repr`): the typed constructors refuse any other, so every value of a
/// type has the same representation. The value's type is the object's `ty`, never inferred from the payload.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum OpaquePayload {
    /// A text (`ValueRepr::Text`).
    Text(Rc<str>),
    /// A byte string (`ValueRepr::Bytes`).
    Bytes(Rc<[u8]>),
}

impl OpaquePayload {
    /// The bytes the payload retains (charged to the heap).
    pub(crate) fn bytes(&self) -> u64 {
        match self {
            OpaquePayload::Text(s) => s.len() as u64,
            OpaquePayload::Bytes(b) => b.len() as u64,
        }
    }

    /// The representation of the payload.
    pub(crate) fn repr(&self) -> pura_natives::ValueRepr {
        match self {
            OpaquePayload::Text(_) => pura_natives::ValueRepr::Text,
            OpaquePayload::Bytes(_) => pura_natives::ValueRepr::Bytes,
        }
    }

    /// The payload's bytes (a text's UTF-8 encoding).
    pub(crate) fn as_bytes(&self) -> &[u8] {
        match self {
            OpaquePayload::Text(s) => s.as_bytes(),
            OpaquePayload::Bytes(b) => b,
        }
    }
}

impl Payload for HObj {
    fn charged_bytes(&self) -> u64 {
        let v = std::mem::size_of::<Value>() as u64;
        match self {
            HObj::Str(s) => s.len() as u64,
            HObj::Comp { fields, .. } => fields.capacity() as u64 * v,
            HObj::Cell(_) => 0,     // the content is inline in the slot payload
            HObj::OpenCell(_) => 0, // the content is the declaring frame's register
            // An error's message text and nodes, counted with multiplicity (a conservative upper bound for shared
            // subtrees; the `max_error_weight`/text bounds already cap both).
            HObj::Error(e) => e.text_bytes().saturating_add(
                e.weight()
                    .saturating_mul(std::mem::size_of::<crate::resources::ErrorObj>() as u64),
            ),
            HObj::Closure { caps, .. } => caps.capacity() as u64 * v,
            // Collections: the stored charge of their accounted storage (and the body header).
            HObj::List { items, .. } => items.charge(),
            HObj::Map(b) => b
                .first()
                .map_or(0, crate::collections::table::Table::charge),
            HObj::Set(b) => b
                .first()
                .map_or(0, crate::collections::table::Table::charge),
            HObj::Opaque { payload, .. } => payload.bytes(),
        }
    }
    fn release_children(self, sink: &mut dyn FnMut(Handle)) {
        // Children are released right to left (the order is unobservable).
        let mut give = |v: Value| {
            if let Value::Obj(h) = v {
                sink(h);
            }
        };
        match self {
            // Leaf payloads own no handle. Each is dropped as itself, so releasing a string (the most frequent
            // release) runs only its own reference-count decrement, not the whole object's drop glue (which also
            // holds the collection bodies' drops and the prologue they need).
            HObj::Str(s) => drop(s),
            HObj::Error(e) => drop(e),
            HObj::OpenCell(_) => {}
            HObj::Opaque { payload, .. } => drop(payload),
            HObj::Comp { fields, .. } => fields.into_iter().rev().for_each(&mut give),
            HObj::Closure { caps, .. } => caps.into_iter().rev().for_each(&mut give),
            HObj::Cell(v) => give(v),
            HObj::List { items, .. } => items.into_items().into_iter().rev().for_each(&mut give),
            HObj::Map(b) => b.into_iter().for_each(|t| t.into_values(&mut give)),
            HObj::Set(b) => b.into_iter().for_each(|t| t.into_values(&mut give)),
        }
    }
}

/// A plain function value: a plain function, its signature identity and its interned closed type arguments
/// (`tenv == 0`: non-generic). Identity equality by function and type arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PlainFunc {
    pub func: u32,
    pub sig: u32,
    pub tenv: u32,
}

/// A runtime value. 16 bytes; no drop glue; neither `Copy` nor `Clone` (see the module documentation).
#[derive(Debug)]
pub enum Value {
    // Variant order: owning variant first, so "owns nothing" is one tag comparison.
    /// A heap object: string, record/enum, cell, closure or `Error`.
    Obj(Handle),
    /// A plain function value.
    Func(PlainFunc),
    /// An opaque native handle (v6), confined by verification to registers, native boundaries and disposal entries.
    Handle(crate::resources::Handle),
    /// A weak reference to a collection (format v8): its identity `(index, generation, brand)`. Owns no count and
    /// keeps nothing alive.
    Weak(crate::rheap::WeakRef),
    Int(i64),
    Float(f64),
    Bool(bool),
    Unit,
}

/// A register: uninitialized or holding a value.
#[derive(Debug)]
pub enum Slot {
    Uninitialized,
    Value(Value),
}

impl Slot {
    /// True when overwriting this slot needs no release (uninitialized or an inline value): one tag comparison.
    #[inline(always)]
    pub(crate) fn owns_nothing(&self) -> bool {
        !matches!(self, Slot::Value(Value::Obj(_)))
    }
    #[must_use]
    pub fn is_initialized(&self) -> bool {
        matches!(self, Slot::Value(_))
    }
}

impl Value {
    /// The inline (handle-free) copy of a value, or `None` for a heap object.
    #[inline(always)]
    pub(crate) fn inline_copy(&self) -> Option<Value> {
        Some(match self {
            Value::Obj(_) => return None,
            Value::Func(f) => Value::Func(*f),
            Value::Handle(h) => Value::Handle(*h),
            Value::Weak(w) => Value::Weak(*w),
            Value::Int(x) => Value::Int(*x),
            Value::Float(x) => Value::Float(*x),
            Value::Bool(b) => Value::Bool(*b),
            Value::Unit => Value::Unit,
        })
    }

    /// Duplicates a value: inline values by copy, heap objects through the heap's validated increment.
    #[inline]
    pub(crate) fn dup(&self, heap: &mut Heap) -> Result<Value, HeapError> {
        match self {
            Value::Obj(h) => Ok(Value::Obj(heap.dup(h)?)),
            other => Ok(other.inline_copy().expect("inline value")),
        }
    }

    /// Ends this value: a heap object is released (validated −1, iterative destruction); inline values need nothing.
    #[inline]
    pub(crate) fn release(self, heap: &mut Heap) {
        if let Value::Obj(h) = self {
            heap.release(h);
        }
    }

    /// Storage-only teardown of a value whose heap is being discarded (after an integrity fault, or at run end once the
    /// heap itself is dropped): consumes the handle without touching any count.
    #[inline]
    pub(crate) fn discard(self) {
        if let Value::Obj(h) = self {
            crate::rheap::discard_handle(h);
        }
    }

    /// The value's runtime type identity. A heap object's identity is frozen in its slot (one validated read); a stale
    /// or foreign handle is a heap integrity error, never a type.
    /// The value's runtime type identity; a stale or foreign handle is a heap integrity error.
    #[inline]
    pub(crate) fn vty(&self, heap: &Heap) -> Result<ValTy, crate::error::VmError> {
        self.ty(heap)
            .map_err(|_| crate::error::VmError::HeapIntegrity)
    }

    /// [`Value::vty`] with the inline cases decided without a call (the heap is read only for a heap reference): the
    /// same result and the same error.
    #[inline(always)]
    pub(crate) fn vty_fast(&self, heap: &Heap) -> Result<ValTy, crate::error::VmError> {
        match self {
            Value::Int(_) => Ok(ValTy::Int),
            Value::Float(_) => Ok(ValTy::Float),
            Value::Bool(_) => Ok(ValTy::Bool),
            Value::Unit => Ok(ValTy::Unit),
            _ => self.vty(heap),
        }
    }

    /// The type identity of an inline value (`None` for a heap reference), needing no heap.
    pub(crate) fn inline_ty(&self) -> Option<ValTy> {
        Some(match self {
            Value::Int(_) => ValTy::Int,
            Value::Float(_) => ValTy::Float,
            Value::Bool(_) => ValTy::Bool,
            Value::Unit => ValTy::Unit,
            Value::Func(f) => ValTy::Func(f.sig),
            Value::Handle(h) => ValTy::Handle(h.ty),
            Value::Weak(_) => ValTy::CollKind(pura_bytecode::CollCtor::Weak),
            Value::Obj(_) => return None,
        })
    }

    pub(crate) fn ty(&self, heap: &Heap) -> Result<ValTy, HeapError> {
        Ok(match self {
            Value::Int(_) => ValTy::Int,
            Value::Float(_) => ValTy::Float,
            Value::Bool(_) => ValTy::Bool,
            Value::Unit => ValTy::Unit,
            Value::Func(f) => ValTy::Func(f.sig),
            Value::Handle(h) => ValTy::Handle(h.ty),
            Value::Weak(_) => ValTy::CollKind(pura_bytecode::CollCtor::Weak),
            Value::Obj(h) => match heap.get(h)? {
                HObj::Str(_) => ValTy::Str,
                HObj::Comp { type_idx, .. } => ValTy::Composite(*type_idx),
                HObj::Cell(_) | HObj::OpenCell(_) => ValTy::Cell,
                HObj::Closure { sig, .. } => ValTy::Func(*sig),
                HObj::Error(_) => ValTy::Error,
                // A collection carries its kind only: its element types are proven by verification.
                HObj::List { .. } => ValTy::CollKind(pura_bytecode::CollCtor::List),
                HObj::Map(_) => ValTy::CollKind(pura_bytecode::CollCtor::Map),
                HObj::Set(_) => ValTy::CollKind(pura_bytecode::CollCtor::Set),
                HObj::Opaque { ty, .. } => ValTy::Opaque(ty.id()),
            },
        })
    }

    #[must_use]
    pub fn as_int(&self) -> Option<i64> {
        if let Value::Int(v) = self {
            Some(*v)
        } else {
            None
        }
    }
    #[must_use]
    pub fn as_float(&self) -> Option<f64> {
        if let Value::Float(v) = self {
            Some(*v)
        } else {
            None
        }
    }
    #[must_use]
    pub fn as_bool(&self) -> Option<bool> {
        if let Value::Bool(v) = self {
            Some(*v)
        } else {
            None
        }
    }
    /// The string behind a value, if it is a string object.
    pub(crate) fn as_str<'h>(&self, heap: &'h Heap) -> Option<&'h Rc<str>> {
        match self {
            Value::Obj(h) => match heap.get(h).ok()? {
                HObj::Str(s) => Some(s),
                _ => None,
            },
            _ => None,
        }
    }
    /// `(type_idx, variant, fields)` of a record/enum value.
    pub(crate) fn as_composite<'h>(&self, heap: &'h Heap) -> Option<(u32, u32, &'h [Value])> {
        match self {
            Value::Obj(h) => match heap.get(h).ok()? {
                HObj::Comp {
                    type_idx,
                    variant,
                    fields,
                } => Some((*type_idx, *variant, fields)),
                _ => None,
            },
            _ => None,
        }
    }
}

/// Heap-free equality for host-side and test-side comparisons of **exported** values (results of `execute`, which are
/// always inline): inline values compare exactly as the language's structural equality does for them (`Float` by IEEE `==`; plain
/// function values by function, signature and interned type-argument identity). Two heap references compare by object
/// identity only — the language's structural equality of heap objects needs the heap and is
/// `structural_eq_metered`; this impl is never used by the interpreter.
impl PartialEq for Value {
    fn eq(&self, other: &Value) -> bool {
        match (self, other) {
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::Float(a), Value::Float(b)) => a == b,
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::Unit, Value::Unit) => true,
            (Value::Func(a), Value::Func(b)) => a == b,
            (Value::Handle(a), Value::Handle(b)) => a == b,
            (Value::Weak(a), Value::Weak(b)) => a == b,
            (Value::Obj(a), Value::Obj(b)) => a.same_object(b),
            _ => false,
        }
    }
}

/// The callable identity of a function value: a plain function value, or a closure instance. `None`: not a function
/// value (or an invalid handle).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Callee {
    pub func: u32,
    pub sig: u32,
    pub tenv: u32,
    /// A closure instance, even with zero captures.
    pub closure: bool,
}

impl Value {
    pub(crate) fn callee(&self, heap: &Heap) -> Option<Callee> {
        match self {
            Value::Func(f) => Some(Callee {
                func: f.func,
                sig: f.sig,
                tenv: f.tenv,
                closure: false,
            }),
            Value::Obj(h) => match heap.get(h).ok()? {
                HObj::Closure {
                    func, sig, tenv, ..
                } => Some(Callee {
                    func: *func,
                    sig: *sig,
                    tenv: *tenv,
                    closure: true,
                }),
                _ => None,
            },
            _ => None,
        }
    }
}

impl Value {
    /// The `Error` object behind this value, shared (`None`: not an error value).
    pub(crate) fn as_error(&self, heap: &Heap) -> Option<Rc<crate::resources::ErrorObj>> {
        match self {
            Value::Obj(h) => match heap.get(h).ok()? {
                HObj::Error(e) => Some(Rc::clone(e)),
                _ => None,
            },
            _ => None,
        }
    }
}

/// A new owned reference to the content of the cell `cell` (`None`: not a cell).
/// (Format v9: used by tests only — the VM reads cells through `FrameMut::cell_get`, which also reads open
/// upvalues.)
#[cfg(test)]
pub(crate) fn cell_get(cell: &Value, heap: &mut Heap) -> Option<Result<Value, HeapError>> {
    let Value::Obj(h) = cell else { return None };
    match heap.get(h) {
        Ok(HObj::Cell(c)) => {
            if let Some(x) = c.inline_copy() {
                return Some(Ok(x));
            }
        }
        Ok(_) => return None,
        Err(e) => return Some(Err(e)),
    }
    Some(
        heap.dup_child(h, |p| match p {
            HObj::Cell(Value::Obj(c)) => Some(c),
            _ => None,
        })
        .map(Value::Obj),
    )
}

/// A new owned reference to capture `i` of the closure `clo` (`None`: not a closure or out of range).
pub(crate) fn capture_get(
    clo: &Value,
    i: usize,
    heap: &mut Heap,
) -> Option<Result<Value, HeapError>> {
    let Value::Obj(h) = clo else { return None };
    match heap.get(h) {
        Ok(HObj::Closure { caps, .. }) => {
            if let Some(x) = caps.get(i)?.inline_copy() {
                return Some(Ok(x));
            }
        }
        Ok(_) => return None,
        Err(e) => return Some(Err(e)),
    }
    Some(
        heap.dup_child(h, |p| match p {
            HObj::Closure { caps, .. } => match caps.get(i) {
                Some(Value::Obj(c)) => Some(c),
                _ => None,
            },
            _ => None,
        })
        .map(Value::Obj),
    )
}

/// Replaces the content of the cell `cell` with `v` (a cell is an identity-bearing mutable object: shared cells see
/// the write). Returns the previous content for the caller to release, or gives `v` back if `cell` is not a
/// live cell.
pub(crate) fn cell_set(cell: &Value, v: Value, heap: &mut Heap) -> Result<Value, Value> {
    let Value::Obj(h) = cell else { return Err(v) };
    match heap.get_mut_shared(h) {
        Ok(HObj::Cell(c)) => Ok(std::mem::replace(c, v)),
        _ => Err(v),
    }
}

/// A new owned reference to field `i` of the composite `v` (`None`: not a composite or index out of range;
/// `Some(Err)`: a heap integrity fault or count overflow).
pub(crate) fn dup_field(v: &Value, i: usize, heap: &mut Heap) -> Option<Result<Value, HeapError>> {
    let Value::Obj(h) = v else { return None };
    match heap.get(h) {
        Ok(HObj::Comp { fields, .. }) => {
            let f = fields.get(i)?;
            if let Some(x) = f.inline_copy() {
                return Some(Ok(x));
            }
        }
        Ok(_) => return None,
        Err(e) => return Some(Err(e)),
    }
    // A heap-valued field: the heap duplicates the child reference held inside `h`'s payload (validated +1).
    Some(
        heap.dup_child(h, |p| match p {
            HObj::Comp { fields, .. } => match fields.get(i) {
                Some(Value::Obj(c)) => Some(c),
                _ => None,
            },
            _ => None,
        })
        .map(Value::Obj),
    )
}

/// Allocates one heap object: reserve (object/byte limits; slot and payload backing), then commit. Atomic: on refusal
/// nothing was allocated and the payload is returned to the caller so it can release any handles it owns.
pub(crate) fn alloc(heap: &mut Heap, payload: HObj) -> Result<Value, (HeapError, HObj)> {
    let r = match heap.reserve(payload.charged_bytes()) {
        Ok(r) => r,
        Err(e) => return Err((e, payload)),
    };
    heap.alloc(r, payload).map(Value::Obj)
}

/// Allocates one heap object, releasing the payload's owned children if the allocation is refused (an instruction that
/// built `payload` from duplicated operands uses this so a refusal leaves every count unchanged).
pub(crate) fn alloc_or_release(heap: &mut Heap, payload: HObj) -> Result<Value, HeapError> {
    alloc(heap, payload).map_err(|(e, p)| {
        p.release_children(&mut |h| heap.release(h));
        e
    })
}

/// A constant materialized as a value (strings allocate in the heap).
pub(crate) fn from_const(c: &Const, heap: &mut Heap) -> Result<Value, HeapError> {
    Ok(match c {
        Const::Int(v) => Value::Int(*v),
        Const::Float(bits) => Value::Float(bits.to_f64()),
        Const::Str(s) => alloc(heap, HObj::Str(Rc::from(s.as_str()))).map_err(|(e, _)| e)?,
        Const::Bool(b) => Value::Bool(*b),
        Const::Unit => Value::Unit,
    })
}

/// Creates the run's heap with the given limits.
pub(crate) fn new_heap(max_objects: u32, max_bytes: u64) -> Result<Heap, HeapError> {
    Heap::new(HeapLimits {
        max_objects,
        max_bytes,
    })
}

/// The run's interned closed type environments: content-interned, so two plain function values have
/// equal type arguments iff they have equal ids. Id 0 is "no type arguments". Bounded by the frozen closed universe.
#[derive(Debug, Default)]
pub(crate) struct TypeEnvs {
    envs: Vec<Rc<Vec<ClosedArg>>>,
    index: HashMap<Rc<Vec<ClosedArg>>, u32>,
}

impl TypeEnvs {
    /// The id of `targs` (`None` → 0), interning it on first use.
    pub(crate) fn intern(&mut self, targs: Option<&Rc<Vec<ClosedArg>>>) -> Result<u32, HeapError> {
        let Some(t) = targs else { return Ok(0) };
        if let Some(&id) = self.index.get(t) {
            return Ok(id);
        }
        let id = u32::try_from(self.envs.len() + 1).map_err(|_| HeapError::Storage)?;
        self.envs.try_reserve(1).map_err(|_| HeapError::Storage)?;
        self.index.try_reserve(1).map_err(|_| HeapError::Storage)?;
        self.envs.push(t.clone());
        self.index.insert(t.clone(), id);
        Ok(id)
    }
    /// The type arguments of an id (`0` → `None`).
    pub(crate) fn get(&self, id: u32) -> Option<&Rc<Vec<ClosedArg>>> {
        if id == 0 {
            None
        } else {
            self.envs.get(id as usize - 1)
        }
    }
    /// The number of type arguments of an id.
    pub(crate) fn n_targs(&self, id: u32) -> usize {
        self.get(id).map_or(0, |t| t.len())
    }
}

/// Maximum work (comparisons + worklist pushes + per-char string cost) one structural-equality call may perform.
/// Exceeding it is [`EqError::LimitExceeded`], never a wrong result.
pub const MAX_EQ_WORK: u64 = 1 << 20;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EqError {
    LimitExceeded,
}

/// Comparison units per execution step (a comparison of `U` units costs `max(1, ceil(U / 64))` steps).
pub(crate) const CMP_UNITS_PER_STEP: u64 = 64;

/// The largest unit count whose extra steps fit in `room`.
pub(crate) fn max_units_for_room(room: u64) -> u64 {
    room.saturating_add(1).saturating_mul(CMP_UNITS_PER_STEP)
}

/// Steps beyond the instruction's base step for a comparison of `units` units.
pub(crate) fn extra_steps(units: u64) -> u64 {
    units.saturating_sub(1) / CMP_UNITS_PER_STEP
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CmpFail {
    EqWork,
    Steps,
    /// A stale or foreign handle was met during the comparison (heap integrity fault).
    Integrity,
}

pub(crate) struct CmpBudget {
    remaining: u64,
    initial: u64,
    eq_max: u64,
}

impl CmpBudget {
    pub(crate) fn new(eq_max: u64, step_room: Option<u64>) -> Self {
        let initial = step_room.map_or(eq_max, |room| eq_max.min(max_units_for_room(room)));
        Self {
            remaining: initial,
            initial,
            eq_max,
        }
    }

    #[inline]
    fn charge(&mut self, n: u64) -> Result<(), CmpFail> {
        match self.remaining.checked_sub(n) {
            Some(r) => {
                self.remaining = r;
                Ok(())
            }
            None if self.consumed().saturating_add(n) > self.eq_max => Err(CmpFail::EqWork),
            None => Err(CmpFail::Steps),
        }
    }

    pub(crate) fn consumed(&self) -> u64 {
        self.initial - self.remaining // remaining <= initial always
    }
}

/// Iterative structural equality (the language's algorithm and unit accounting, unchanged): every visited pair costs 1 unit, strings their
/// shorter length, plain function values their type-argument count; composite pairs go on an explicit worklist of
/// borrowed field slices (stack-safe; no handle duplication).
pub(crate) fn structural_eq_metered(
    a: &Value,
    b: &Value,
    heap: &Heap,
    tenvs: &TypeEnvs,
    budget: &mut CmpBudget,
) -> Result<bool, CmpFail> {
    let mut work: Vec<(&[Value], &[Value])> = Vec::new();
    if !eq_pair(a, b, heap, tenvs, budget, &mut work)? {
        return Ok(false);
    }
    while let Some((pf, qf)) = work.pop() {
        if pf.len() != qf.len() {
            return Ok(false);
        }
        for (cx, cy) in pf.iter().zip(qf.iter()) {
            if !eq_pair(cx, cy, heap, tenvs, budget, &mut work)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn eq_pair<'h>(
    x: &'h Value,
    y: &'h Value,
    heap: &'h Heap,
    tenvs: &TypeEnvs,
    budget: &mut CmpBudget,
    work: &mut Vec<(&'h [Value], &'h [Value])>,
) -> Result<bool, CmpFail> {
    budget.charge(1)?; // every visited value pair is charged before its comparison
    let obj = |h: &'h Handle| heap.get(h).map_err(|_| CmpFail::Integrity);
    match (x, y) {
        (Value::Int(p), Value::Int(q)) => Ok(p == q),
        (Value::Float(p), Value::Float(q)) => Ok(p == q),
        (Value::Bool(p), Value::Bool(q)) => Ok(p == q),
        (Value::Unit, Value::Unit) => Ok(true),
        (Value::Func(p), Value::Func(q)) => {
            budget.charge(tenvs.n_targs(p.tenv) as u64)?;
            Ok(p.func == q.func && p.tenv == q.tenv)
        }
        (Value::Obj(p), Value::Obj(q)) => match (obj(p)?, obj(q)?) {
            (HObj::Str(s), HObj::Str(t)) => {
                budget.charge(s.len().min(t.len()) as u64)?;
                Ok(s == t)
            }
            // Opaque values (declared `Equatable`, checked statically): equal when of the same type with equal
            // payloads, compared byte by byte and charged like a string (a type has one representation, so equal
            // types have payloads of the same kind).
            (
                HObj::Opaque {
                    ty: ta,
                    payload: pa,
                },
                HObj::Opaque {
                    ty: tb,
                    payload: pb,
                },
            ) => {
                let (s, t) = (pa.as_bytes(), pb.as_bytes());
                budget.charge(s.len().min(t.len()) as u64)?;
                Ok(ta == tb && pa.repr() == pb.repr() && s == t)
            }
            (
                HObj::Comp {
                    type_idx: ta,
                    variant: va,
                    fields: fa,
                },
                HObj::Comp {
                    type_idx: tb,
                    variant: vb,
                    fields: fb,
                },
            ) => {
                if ta != tb || va != vb {
                    return Ok(false);
                }
                work.push((fa, fb));
                Ok(true)
            }
            // Closures and cells have identity: the same object.
            (HObj::Closure { .. }, HObj::Closure { .. })
            | (HObj::Cell(_) | HObj::OpenCell(_), HObj::Cell(_) | HObj::OpenCell(_)) => {
                Ok(p.same_object(q))
            }
            // Collections: no identity shortcut. A list compares element-wise in index order.
            (HObj::List { items: a, .. }, HObj::List { items: b, .. }) => {
                if a.len() != b.len() {
                    return Ok(false);
                }
                work.push((a.as_slice(), b.as_slice()));
                Ok(true)
            }
            // A map or set compares order-independently: equal sizes, and every key of one found in the other (then, for
            // a map, the values compared). Each lookup is charged to this comparison's budget, never to key work.
            (HObj::Map(a), HObj::Map(b)) => {
                let (ta, tb) = (first(a)?, first(b)?);
                if ta.live() != tb.live() {
                    return Ok(false);
                }
                let mut pos = ta.next_live(0);
                while let Some(i) = pos {
                    let e = ta.entry(i).ok_or(CmpFail::Integrity)?;
                    match lookup_charged(tb, &e.key, heap, budget)? {
                        Some(j) => {
                            let f = tb.entry(u64::from(j)).ok_or(CmpFail::Integrity)?;
                            work.push((
                                std::slice::from_ref(&e.value),
                                std::slice::from_ref(&f.value),
                            ));
                        }
                        None => return Ok(false),
                    }
                    pos = ta.next_live(i + 1);
                }
                Ok(true)
            }
            (HObj::Set(a), HObj::Set(b)) => {
                let (ta, tb) = (first(a)?, first(b)?);
                if ta.live() != tb.live() {
                    return Ok(false);
                }
                let mut pos = ta.next_live(0);
                while let Some(i) = pos {
                    let e = ta.entry(i).ok_or(CmpFail::Integrity)?;
                    if lookup_charged(tb, e, heap, budget)?.is_none() {
                        return Ok(false);
                    }
                    pos = ta.next_live(i + 1);
                }
                Ok(true)
            }
            _ => Ok(false),
        },
        // A weak reference is equal to another naming the same object (identity, stable after the target's death).
        (Value::Weak(p), Value::Weak(q)) => Ok(p == q),
        _ => Ok(false),
    }
}

/// The single table of a map or set body.
fn first<E>(
    body: &[crate::collections::table::Table<E>],
) -> Result<&crate::collections::table::Table<E>, CmpFail> {
    body.first().ok_or(CmpFail::Integrity)
}

/// The slot of key `k` in `t`, its work charged to the comparison budget before it is done: the key's unfolded size
/// (walked, unit by unit), then `h(live) · (H(k) + 1)` for the search, which bounds every comparison it makes.
fn lookup_charged<E: crate::collections::table::Entry>(
    t: &crate::collections::table::Table<E>,
    k: &Value,
    heap: &Heap,
    budget: &mut CmpBudget,
) -> Result<Option<u32>, CmpFail> {
    let h = crate::collections::keys::walk_charged(k, heap, &mut |n| budget.charge(n))
        .map_err(|_| CmpFail::Integrity)??;
    let search =
        crate::collections::keys::avl_height_bound(t.live()).saturating_mul(h.saturating_add(1));
    budget.charge(search)?;
    crate::collections::table::find_slot(t, k, heap).map_err(|_| CmpFail::Integrity)
}

#[cfg(test)]
mod tests;
