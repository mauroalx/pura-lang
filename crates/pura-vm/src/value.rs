//! Runtime values and register slots (M0.4 Batch 1, step 2).
//!
//! The runtime [`Value`] is **distinct** from the serialized [`Const`](pura_bytecode::Const): it is
//! the tagged union the VM operates on. Every value carries its **intrinsic type tag** (its enum
//! variant) — the trusted source of type information checked at each typed instruction (see
//! `docs/internals/vm-type-safety.md`). Strings reuse `Rc<str>` (Reuse First): immutable, shared by
//! reference count (single-threaded M0 — `Rc`, not `Arc`). A [`Slot`] distinguishes an
//! **uninitialized** register from any valid value, including `Unit`.

use std::rc::Rc;

use pura_bytecode::{ClosedArg, Const, ValTy};

use crate::heap::Obj;

/// A runtime **composite value** (record or enum; bytecode v3 / A1.1–A1.2). Records and enums share
/// one representation: the field values (record) or the selected variant's payload values
/// (enum) live in a heap [`Obj`], in declaration order. `type_idx` is the **module-local**
/// type-definition index (the nominal type → [`ValTy::Composite`]); `variant` is the enum variant
/// tag (records use `0`, a single shape). **Allocation identity ([`Obj::id`]) is NOT the value's
/// identity:** records/enums are **values** with **structural** equality (see [`Value`]'s `PartialEq`),
/// never pointer identity. A COW mutation produces a **new** `Obj` with a fresh stamp.
#[derive(Clone, Debug)]
pub struct Composite {
    pub type_idx: u32,
    pub variant: u32,
    pub obj: Obj,
}

/// A runtime **function value** (A2): a function named by its index, with the canonical closed type-argument ids
/// it was instantiated with, and its signature identity `Sig` (the frozen function-type id that is the value's
/// type).
///
/// - A **plain function value** (`env` is `None`) holds **no heap value**: the type-argument vector carries type
///   ids only (reference-counted and shared, never traversed for values), so it has no strong edge to any object.
///   Its identity is (`func`, `targs`).
/// - A **closure instance** (`env` is `Some`) is a heap object created by one evaluation of a closure literal:
///   its fields are the captured values, fixed at creation. Its identity is that allocation, so two evaluations
///   are distinct instances even with no captures and equal captured values. Its captured values are the only
///   strong edges it adds; they are released by the iterative destruction engine.
///
/// Equality never traverses an environment.
#[derive(Clone, Debug)]
pub struct FuncValue {
    pub func: u32,
    pub sig: u32,
    /// The canonical closed type arguments (`None` for a non-generic function).
    pub targs: Option<Rc<Vec<ClosedArg>>>,
    /// The closure instance (`None` for a plain function value).
    pub env: Option<Obj>,
}

impl FuncValue {
    /// The number of type arguments (0 for a non-generic function).
    #[must_use]
    pub fn n_targs(&self) -> usize {
        self.targs.as_ref().map_or(0, |t| t.len())
    }
}

/// A runtime value of the Milestone-0 subset, plus composite values (records/enums, A1.1–A1.2) and plain
/// function values (A2).
#[derive(Clone, Debug)]
pub enum Value {
    Int(i64),
    Float(f64),
    Bool(bool),
    /// Immutable UTF-8 string, shared by reference count.
    Str(Rc<str>),
    Unit,
    /// A record or enum value (nominal, value semantics, structural equality).
    Composite(Composite),
    /// A plain function value (identity equality by function and type arguments).
    Func(FuncValue),
    /// A cell: an internal, identity-bearing reference to one mutable content value (a heap object with one field),
    /// shared by the closures that capture a mutable binding. Verification guarantees it is only ever read by the cell
    /// instructions, moved, or captured — never used as a value.
    Cell(Obj),
    /// An immutable `Error` value (v6).
    Error(Rc<crate::resources::ErrorObj>),
    /// An opaque native handle (v6), confined by verification to registers, native boundaries and disposal entries.
    Handle(crate::resources::Handle),
}

/// Maximum work (comparisons + worklist pushes + per-char string cost) one structural-equality call may
/// spend (A1.2). Mirrors `MAX_PRINT_WORK = 1 << 20`. Exceeding it is a controlled
/// [`EqError::LimitExceeded`], never a wrong result. Because every worklist push is charged, the worklist
/// length (hence auxiliary memory) is bounded by this value too.
pub const MAX_EQ_WORK: u64 = 1 << 20;

/// A structural-equality comparison exceeded its resource budget. Controlled — the caller turns this into a
/// VM error for **both** `==` and `!=`; it is never silently treated as equal or unequal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EqError {
    LimitExceeded,
}

/// The resource budget for one [`structural_eq`] call: a single countdown bounding **both** total
/// comparison work and auxiliary (worklist) memory. Overflow-safe (`checked_sub`).
pub struct EqBudget {
    remaining: u64,
}

impl EqBudget {
    #[must_use]
    pub fn new(max: u64) -> Self {
        Self { remaining: max }
    }
}

/// The single authoritative **structural** equality engine for runtime values. Returns
/// `Ok(true)`/`Ok(false)` for equal/unequal, or `Err(EqError::LimitExceeded)` when the budget is exhausted
/// — the three outcomes are distinct, so resource exhaustion is never confused with inequality.
///
/// Properties: **iterative** explicit-stack worklist (no native recursion over value depth — stack-safe);
/// **resource-bounded** via [`EqBudget`] — see the charging model below — so time and auxiliary memory are
/// both O(budget); **no allocation-identity shortcut and no memoization** — distinct allocations with
/// equal contents are equal, and a value containing `NaN` is unequal even to itself (IEEE preserved).
///
/// **Charging model (exact, no double-counting):** [`eq_pair`] charges **1 for every visited value pair**,
/// before comparing it — this covers *all* leaf comparisons (`Int`/`Float`/`Bool`/`Unit`, string, and
/// type-mismatched pairs) and the visit of each composite pair. A string pair additionally charges
/// `min(len_a, len_b)` (so its cost is proportional to length). A composite pair is seeded onto the worklist
/// and its fields are later visited as their own `eq_pair` calls (each charged 1) — the composite is **not**
/// charged again on pop, so nothing is double-counted. Because every push is preceded by a charge, the
/// worklist length is ≤ the budget spent, bounding auxiliary memory.
pub fn structural_eq(a: &Value, b: &Value, budget: &mut EqBudget) -> Result<bool, EqError> {
    // No step meter here (no step room, as in ordinary execution): only the per-operation budget can fail.
    let mut cmp = CmpBudget::new(budget.remaining, None);
    let r = structural_eq_metered(a, b, &mut cmp).map_err(|_| EqError::LimitExceeded);
    budget.remaining = budget.remaining.saturating_sub(cmp.consumed());
    r
}

/// Comparison work units per global VM step (D-CMP): a comparison instruction of `U` work units costs
/// `max(1, ceil(U / 64))` steps in total, its base step included, so comparisons of at most 64 units (and a
/// zero-work comparison) cost one step.
pub(crate) const CMP_UNITS_PER_STEP: u64 = 64;

/// The largest unit total `U` of one comparison whose additional steps `floor((U - 1) / 64)` fit in
/// `room` steps of a finite step budget: exactly `U <= 64 * (room + 1)` (saturating, so a huge room never wraps).
pub(crate) fn max_units_for_room(room: u64) -> u64 {
    room.saturating_add(1).saturating_mul(CMP_UNITS_PER_STEP)
}

/// Additional steps of a comparison (charged under a finite step policy) of `units` work units: `max(1, ceil(U / 64)) - 1`, i.e.
/// `floor((U - 1) / 64)` for `U >= 1` and 0 for `U = 0`.
pub(crate) fn extra_steps(units: u64) -> u64 {
    units.saturating_sub(1) / CMP_UNITS_PER_STEP
}

/// Why a metered comparison stopped without a result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CmpFail {
    /// The per-operation equality budget (`max_eq_work`) was exhausted.
    EqWork,
    /// The finite step budget could not cover the work.
    Steps,
}

/// The per-operation budget of one metered structural comparison (D-CMP): a single countdown of
/// `min(max_eq_work, units the step room allows)` (the step room exists only under a finite step policy), charged before the work it accounts for (one
/// checked subtraction per charge, as the equality budget alone). A failing charge is attributed to the
/// equality budget whenever it alone would have failed (the per-operation limit is checked first),
/// otherwise to the step budget.
pub(crate) struct CmpBudget {
    remaining: u64,
    initial: u64,
    eq_max: u64,
}

impl CmpBudget {
    /// `step_room` is the finite step budget still available (`None` in ordinary mode: the equality budget alone).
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

    /// The work units consumed so far.
    pub(crate) fn consumed(&self) -> u64 {
        self.initial - self.remaining // remaining <= initial always
    }
}

/// [`structural_eq`] with every work unit also charged to the step room of a finite step policy (D-CMP).
pub(crate) fn structural_eq_metered(
    a: &Value,
    b: &Value,
    budget: &mut CmpBudget,
) -> Result<bool, CmpFail> {
    // The worklist holds pairs of composite heap objects still to compare. Each entry is two `Obj`
    // (reference-counted handles, 2 × 8 bytes) — a shallow clone that shares the allocation, never a deep
    // copy. The field guards (`fields_ref`) are borrowed only transiently per iteration, so no borrow
    // escapes onto the worklist.
    let mut work: Vec<(Obj, Obj)> = Vec::new();
    if !eq_pair(a, b, budget, &mut work)? {
        return Ok(false);
    }
    while let Some((pa, pb)) = work.pop() {
        let pf = pa.fields_ref();
        let qf = pb.fields_ref();
        if pf.len() != qf.len() {
            return Ok(false);
        }
        for (cx, cy) in pf.iter().zip(qf.iter()) {
            if !eq_pair(cx, cy, budget, &mut work)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Compares one value pair, **charging 1 for the visit before comparing** (every pair — scalars, strings,
/// composites, and type-mismatched pairs — so aggregate work is fully accounted). Scalars decide
/// immediately; a string additionally charges `min(len)`; a matching composite pair is **seeded** onto the
/// worklist (its fields compared later) after checking nominal type + variant. No allocation-identity
/// shortcut; floats use IEEE equality (`NaN != NaN`).
fn eq_pair(
    x: &Value,
    y: &Value,
    budget: &mut CmpBudget,
    work: &mut Vec<(Obj, Obj)>,
) -> Result<bool, CmpFail> {
    budget.charge(1)?; // every visited value pair is charged before its comparison
    match (x, y) {
        (Value::Int(p), Value::Int(q)) => Ok(p == q),
        (Value::Float(p), Value::Float(q)) => Ok(p == q),
        (Value::Bool(p), Value::Bool(q)) => Ok(p == q),
        (Value::Unit, Value::Unit) => Ok(true),
        (Value::Str(p), Value::Str(q)) => {
            // String comparison cost is proportional to length: charge the length on top of the visit.
            budget.charge(p.len().min(q.len()) as u64)?;
            Ok(p == q)
        }
        (Value::Composite(p), Value::Composite(q)) => {
            if p.type_idx != q.type_idx || p.variant != q.variant {
                return Ok(false);
            }
            // Seed the fields for later comparison; each field is itself a charged `eq_pair` visit, and the
            // push is already covered by this pair's visit charge above (no separate push charge).
            work.push((p.obj.clone(), q.obj.clone()));
            Ok(true)
        }
        (Value::Func(p), Value::Func(q)) => match (&p.env, &q.env) {
            // Closure instances: allocation identity, one comparison (the pair visit charged above).
            (Some(a), Some(b)) => Ok(a == b),
            // A plain function value never equals a closure instance.
            (Some(_), None) | (None, Some(_)) => Ok(false),
            // Plain values: the function index, then the type-argument id vectors element by element. The
            // pair visit is charged above; the element comparisons are charged on top (`1 + n_targs` in
            // total), before they are made. No environment is ever traversed.
            (None, None) => {
                budget.charge(p.n_targs() as u64)?;
                Ok(p.func == q.func && p.targs.as_deref() == q.targs.as_deref())
            }
        },
        // Cells are never compared (verified); defensively, by identity.
        (Value::Cell(p), Value::Cell(q)) => Ok(p == q),
        // Different runtime variants are unequal (verified operands share a type; defensive otherwise).
        _ => Ok(false),
    }
}

/// Test-only value equality for ergonomic assertions. **Production code has no `PartialEq` for `Value`**
/// (the authoritative engine is the fallible [`structural_eq`]); this `#[cfg(test)]` impl routes
/// composites through that one engine under a generous test budget, so a test never has a second equality
/// path. A budget-exceed here is a controlled test failure (`expect`), never a production path.
#[cfg(test)]
impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        structural_eq(self, other, &mut EqBudget::new(MAX_EQ_WORK))
            .expect("composite equality within the test budget")
    }
}

impl Value {
    /// The value's intrinsic type tag — the trusted type used for runtime type checks.
    #[must_use]
    pub fn ty(&self) -> ValTy {
        match self {
            Value::Int(_) => ValTy::Int,
            Value::Float(_) => ValTy::Float,
            Value::Bool(_) => ValTy::Bool,
            Value::Str(_) => ValTy::Str,
            Value::Unit => ValTy::Unit,
            Value::Composite(c) => ValTy::Composite(c.type_idx),
            Value::Func(f) => ValTy::Func(f.sig),
            Value::Cell(_) => ValTy::Cell,
            Value::Error(_) => ValTy::Error,
            Value::Handle(h) => ValTy::Handle(h.ty),
        }
    }

    /// Borrow the composite view, if this value is a record/enum.
    #[must_use]
    pub fn as_composite(&self) -> Option<&Composite> {
        if let Value::Composite(c) = self {
            Some(c)
        } else {
            None
        }
    }

    /// Materializes a runtime value from a constant-pool entry (the `LoadConst` operation).
    #[must_use]
    pub fn from_const(c: &Const) -> Value {
        match c {
            Const::Int(v) => Value::Int(*v),
            Const::Float(bits) => Value::Float(bits.to_f64()),
            Const::Str(s) => Value::Str(Rc::from(s.as_str())),
            Const::Bool(b) => Value::Bool(*b),
            Const::Unit => Value::Unit,
        }
    }

    // Typed extractors (used by the dispatcher in Batch 2; the tag is the guard).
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
    #[must_use]
    pub fn as_str(&self) -> Option<&Rc<str>> {
        if let Value::Str(s) = self {
            Some(s)
        } else {
            None
        }
    }
}

/// A register slot: either definitely **uninitialized** (distinct from every valid value, including
/// `Unit`) or holding a [`Value`]. The verifier guarantees no reachable read of an uninitialized
/// register; the VM keeps the distinction as runtime defense in depth.
#[derive(Clone, Debug)]
pub enum Slot {
    Uninitialized,
    Value(Value),
}

/// Test-only `Slot` equality (production has none, since `Value` has none). Routes held values
/// through the single structural-equality engine via `Value`'s `#[cfg(test)]` `PartialEq`.
#[cfg(test)]
impl PartialEq for Slot {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Slot::Uninitialized, Slot::Uninitialized) => true,
            (Slot::Value(a), Slot::Value(b)) => a == b,
            _ => false,
        }
    }
}

impl Slot {
    #[must_use]
    pub fn is_initialized(&self) -> bool {
        matches!(self, Slot::Value(_))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn comparison_step_conversion_is_max_one_ceil_units_over_64() {
        // Total steps = max(1, ceil(U / 64)); the additional charge is that minus the base step.
        let total = |u: u64| 1 + extra_steps(u);
        for (u, steps) in [
            (0u64, 1u64),
            (1, 1),
            (63, 1),
            (64, 1),
            (65, 2),
            (128, 2),
            (129, 3),
        ] {
            assert_eq!(total(u), steps, "U = {u}");
            assert_eq!(total(u), 1.max(u.div_ceil(64)), "formula at U = {u}");
        }
        assert_eq!(extra_steps(u64::MAX), (u64::MAX - 1) / 64, "no overflow");
        // The unit cap for a step room: floor((U - 1) / 64) <= room exactly when U <= 64 * (room + 1).
        for room in [0u64, 1, 7] {
            let cap = max_units_for_room(room);
            assert!(
                extra_steps(cap) <= room && extra_steps(cap + 1) > room,
                "room {room}"
            );
        }
        assert_eq!(max_units_for_room(u64::MAX), u64::MAX, "saturates");
    }

    #[test]
    fn metered_budget_attributes_exhaustion_by_priority() {
        // Equality budget 10, step room 0 (cap 64 units): the equality budget binds first.
        let mut b = CmpBudget::new(10, Some(0));
        assert_eq!(b.charge(10), Ok(()));
        assert_eq!(b.charge(1), Err(CmpFail::EqWork));
        // Equality budget 1000, step room 0 (cap 64): the step room binds at unit 65.
        let mut b = CmpBudget::new(1000, Some(0));
        assert_eq!(b.charge(64), Ok(()));
        assert_eq!(b.consumed(), 64);
        assert_eq!(b.charge(1), Err(CmpFail::Steps));
        // One charge exceeding both: the equality budget is reported.
        let mut b = CmpBudget::new(100, Some(0));
        assert_eq!(b.charge(101), Err(CmpFail::EqWork));
    }
    use pura_bytecode::FloatBits;

    #[test]
    fn tag_reflects_variant() {
        assert_eq!(Value::Int(1).ty(), ValTy::Int);
        assert_eq!(Value::Float(1.0).ty(), ValTy::Float);
        assert_eq!(Value::Bool(true).ty(), ValTy::Bool);
        assert_eq!(Value::Str(Rc::from("x")).ty(), ValTy::Str);
        assert_eq!(Value::Unit.ty(), ValTy::Unit);
    }

    #[test]
    fn materialization_from_const() {
        assert_eq!(Value::from_const(&Const::Int(7)), Value::Int(7));
        assert_eq!(
            Value::from_const(&Const::Float(FloatBits::from_f64(2.5))),
            Value::Float(2.5)
        );
        assert_eq!(Value::from_const(&Const::Bool(false)), Value::Bool(false));
        assert_eq!(Value::from_const(&Const::Unit), Value::Unit);
        match Value::from_const(&Const::Str("áé".to_string())) {
            Value::Str(s) => assert_eq!(&*s, "áé"),
            other => panic!("expected Str, got {other:?}"),
        }
    }

    #[test]
    fn negative_zero_and_nan_materialize_by_bits() {
        let nz = Value::from_const(&Const::Float(FloatBits::from_f64(-0.0)));
        if let Value::Float(f) = nz {
            assert_eq!(f.to_bits(), (-0.0_f64).to_bits());
        } else {
            panic!("expected Float");
        }
    }

    #[test]
    fn string_sharing_is_by_reference_count() {
        let a = Value::Str(Rc::from("shared"));
        if let Value::Str(s) = &a {
            assert_eq!(Rc::strong_count(s), 1);
            let b = a.clone(); // Move = copy/share, not ownership transfer
            if let Value::Str(s2) = &b {
                assert_eq!(Rc::strong_count(s2), 2, "clone shares the Rc, no deep copy");
                assert!(Rc::ptr_eq(s, s2), "same backing allocation");
            }
            drop(b);
            assert_eq!(Rc::strong_count(s), 1, "drop releases the reference");
        }
    }

    #[test]
    fn uninitialized_is_distinct_from_unit() {
        assert_ne!(Slot::Uninitialized, Slot::Value(Value::Unit));
        assert!(!Slot::Uninitialized.is_initialized());
        assert!(Slot::Value(Value::Unit).is_initialized());
    }

    #[test]
    fn composite_equality_is_structural_not_allocation() {
        use crate::heap::Obj;
        let mk = |ti: u32, var: u32, fields: Vec<Value>| {
            Value::Composite(Composite {
                type_idx: ti,
                variant: var,
                obj: Obj::new(fields),
            })
        };
        // Distinct allocations with equal fields are structurally equal (no pointer identity).
        assert_eq!(
            mk(0, 0, vec![Value::Int(10), Value::Int(20)]),
            mk(0, 0, vec![Value::Int(10), Value::Int(20)])
        );
        // Different nominal type or variant ⇒ not equal.
        assert_ne!(mk(0, 0, vec![Value::Int(1)]), mk(1, 0, vec![Value::Int(1)]));
        assert_ne!(mk(0, 0, vec![Value::Int(1)]), mk(0, 1, vec![Value::Int(1)]));
        // A NaN field ⇒ not equal (structural equality preserves IEEE NaN != NaN).
        assert_ne!(
            mk(0, 0, vec![Value::Float(f64::NAN)]),
            mk(0, 0, vec![Value::Float(f64::NAN)])
        );
        // Sharing the SAME allocation must still compare field-wise (no allocation-identity shortcut):
        // equal fields ⇒ equal; a NaN in the shared allocation ⇒ still NOT equal.
        let shared = Obj::new(vec![Value::Int(1)]);
        assert_eq!(
            Value::Composite(Composite {
                type_idx: 0,
                variant: 0,
                obj: shared.clone()
            }),
            Value::Composite(Composite {
                type_idx: 0,
                variant: 0,
                obj: shared
            })
        );
        let shared_nan = Obj::new(vec![Value::Float(f64::NAN)]);
        assert_ne!(
            Value::Composite(Composite {
                type_idx: 0,
                variant: 0,
                obj: shared_nan.clone()
            }),
            Value::Composite(Composite {
                type_idx: 0,
                variant: 0,
                obj: shared_nan
            }),
            "shared allocation must NOT short-circuit == to true; NaN field stays unequal"
        );
    }

    // ---- structural_eq engine: synthetic internal stress fixtures ----

    fn comp(ti: u32, var: u32, fields: Vec<Value>) -> Value {
        Value::Composite(Composite {
            type_idx: ti,
            variant: var,
            obj: crate::heap::Obj::new(fields),
        })
    }

    /// A left-nested composite of `depth` levels wrapping an `Int` leaf (type_idx 0, one field each).
    fn deep(depth: usize) -> Value {
        let mut v = Value::Int(0);
        for _ in 0..depth {
            v = comp(0, 0, vec![v]);
        }
        v
    }

    #[test]
    fn structural_eq_is_stack_safe_on_deep_values() {
        // A deeply nested pair compares without host stack overflow (iterative engine). **Depth choice:**
        // 100k levels is already far beyond any native-recursion limit (a recursive comparator overflows a
        // default stack at tens of thousands of frames), so it demonstrates stack-safety; it is chosen over
        // the amendment's 1M *example* purely for test speed. Both are within the ratified budget: a 1M-deep
        // value costs ~1_000_001 units < MAX_EQ_WORK (1_048_576); 100k costs ~100_001.
        let a = deep(100_000);
        let b = deep(100_000);
        let mut budget = EqBudget::new(MAX_EQ_WORK);
        assert_eq!(structural_eq(&a, &b, &mut budget), Ok(true));
        // Unequal deep values (differing leaf) are detected, also stack-safe.
        let mut c = Value::Int(1);
        for _ in 0..100_000 {
            c = comp(0, 0, vec![c]);
        }
        assert_eq!(
            structural_eq(&a, &c, &mut EqBudget::new(MAX_EQ_WORK)),
            Ok(false)
        );
    }

    #[test]
    fn structural_eq_exact_work_boundary() {
        // Charging model: 1 per visited value pair. `comp(0,0,[Int,Int,Int])` costs 1 (the composite) + 3
        // (each Int) = 4. Exact ±1 boundary: required-1 fails, required and required+1 succeed.
        let a = comp(0, 0, vec![Value::Int(1), Value::Int(2), Value::Int(3)]);
        let b = comp(0, 0, vec![Value::Int(1), Value::Int(2), Value::Int(3)]);
        let required = 4;
        assert_eq!(
            structural_eq(&a, &b, &mut EqBudget::new(required - 1)),
            Err(EqError::LimitExceeded),
            "required-1 must fail closed"
        );
        assert_eq!(
            structural_eq(&a, &b, &mut EqBudget::new(required)),
            Ok(true),
            "exactly required must succeed"
        );
        assert_eq!(
            structural_eq(&a, &b, &mut EqBudget::new(required + 1)),
            Ok(true),
            "required+1 must succeed"
        );
    }

    #[test]
    fn structural_eq_wide_primitive_exhausts_small_budget() {
        // Regression for the under-accounting finding (F1): a wide **scalar-only** composite must charge
        // every primitive comparison. 1000 Int fields cost 1 (composite) + 1000 = 1001; a budget below that
        // fails closed. (Before the fix, scalar comparisons were uncharged and this would wrongly succeed.)
        let wide = || comp(0, 0, (0..1000).map(Value::Int).collect::<Vec<_>>());
        let (a, b) = (wide(), wide());
        assert_eq!(
            structural_eq(&a, &b, &mut EqBudget::new(500)),
            Err(EqError::LimitExceeded),
            "a wide scalar composite must consume budget per field"
        );
        assert_eq!(
            structural_eq(&a, &b, &mut EqBudget::new(1001)),
            Ok(true),
            "exactly the required work (1 + 1000) succeeds"
        );
        assert_eq!(
            structural_eq(&a, &b, &mut EqBudget::new(1000)),
            Err(EqError::LimitExceeded),
            "one unit short fails closed"
        );
    }

    #[test]
    fn structural_eq_charges_string_length() {
        // A string pair costs 1 (the visit) + min(len) (the length). `comp[Str(L)]` costs 1 + 1 + L.
        let len = 10_000u64;
        let s: String = "a".repeat(len as usize);
        let a = comp(0, 0, vec![Value::Str(Rc::from(s.as_str()))]);
        let b = comp(0, 0, vec![Value::Str(Rc::from(s.as_str()))]);
        let required = 1 + 1 + len; // composite visit + string visit + length
        assert_eq!(
            structural_eq(&a, &b, &mut EqBudget::new(required - 1)),
            Err(EqError::LimitExceeded),
            "string length is charged: one short fails closed"
        );
        assert_eq!(
            structural_eq(&a, &b, &mut EqBudget::new(required)),
            Ok(true)
        );
    }

    #[test]
    fn structural_eq_empty_and_mixed_composites() {
        // Empty composite: one visit (the composite), no fields → required 1.
        let ea = comp(0, 0, vec![]);
        let eb = comp(0, 0, vec![]);
        assert_eq!(
            structural_eq(&ea, &eb, &mut EqBudget::new(0)),
            Err(EqError::LimitExceeded)
        );
        assert_eq!(structural_eq(&ea, &eb, &mut EqBudget::new(1)), Ok(true));
        // Mixed primitive + nested composite: [Int, comp(1,0,[Bool]), Int] costs 1 (outer) + 1 (Int) + 1
        // (inner comp) + 1 (Bool) + 1 (Int) = 5.
        let mk = || {
            comp(
                0,
                0,
                vec![
                    Value::Int(7),
                    comp(1, 0, vec![Value::Bool(true)]),
                    Value::Int(9),
                ],
            )
        };
        let (a, b) = (mk(), mk());
        assert_eq!(
            structural_eq(&a, &b, &mut EqBudget::new(4)),
            Err(EqError::LimitExceeded)
        );
        assert_eq!(structural_eq(&a, &b, &mut EqBudget::new(5)), Ok(true));
    }

    #[test]
    fn structural_eq_wide_and_shared_graph() {
        // Wide composite (many fields) compares correctly under budget.
        let wide_a = comp(0, 0, (0..1000).map(Value::Int).collect());
        let wide_b = comp(0, 0, (0..1000).map(Value::Int).collect());
        assert_eq!(
            structural_eq(&wide_a, &wide_b, &mut EqBudget::new(MAX_EQ_WORK)),
            Ok(true)
        );
        // Shared child reached by two paths: equal, and re-traversal is budget-bounded (not identity-based).
        let child = crate::heap::Obj::new(vec![Value::Int(7)]);
        let inner = |o: crate::heap::Obj| {
            Value::Composite(Composite {
                type_idx: 1,
                variant: 0,
                obj: o,
            })
        };
        let a = comp(0, 0, vec![inner(child.clone()), inner(child.clone())]);
        let b = comp(0, 0, vec![inner(child.clone()), inner(child.clone())]);
        assert_eq!(
            structural_eq(&a, &b, &mut EqBudget::new(MAX_EQ_WORK)),
            Ok(true)
        );
        // Shared graph containing NaN: the shared child's NaN field makes every path unequal (no
        // allocation-identity shortcut, even though both sides reference the same `Obj`).
        let nan_child = crate::heap::Obj::new(vec![Value::Float(f64::NAN)]);
        let na = comp(
            0,
            0,
            vec![inner(nan_child.clone()), inner(nan_child.clone())],
        );
        let nb = comp(
            0,
            0,
            vec![inner(nan_child.clone()), inner(nan_child.clone())],
        );
        assert_eq!(
            structural_eq(&na, &nb, &mut EqBudget::new(MAX_EQ_WORK)),
            Ok(false),
            "a shared NaN-bearing subgraph is unequal (IEEE), not shortcut to equal"
        );
    }

    #[test]
    fn structural_eq_self_comparison_respects_nan() {
        // Self-comparison (same value) is true for a NaN-free value, but false when a NaN is present — no
        // register/allocation identity shortcut.
        let ok = comp(0, 0, vec![Value::Int(1), Value::Bool(true)]);
        assert_eq!(
            structural_eq(&ok, &ok, &mut EqBudget::new(MAX_EQ_WORK)),
            Ok(true)
        );
        let nan = comp(0, 0, vec![Value::Float(f64::NAN)]);
        assert_eq!(
            structural_eq(&nan, &nan, &mut EqBudget::new(MAX_EQ_WORK)),
            Ok(false)
        );
    }

    #[test]
    fn typed_extractors_guard_by_tag() {
        assert_eq!(Value::Int(3).as_int(), Some(3));
        assert_eq!(Value::Str(Rc::from("x")).as_int(), None);
        assert_eq!(Value::Bool(true).as_bool(), Some(true));
        assert_eq!(Value::Float(1.0).as_bool(), None);
    }

    #[test]
    fn value_and_slot_sizes_are_small_and_bounded() {
        // Report the real sizes in the test environment (64-bit). `Str(Rc<str>)` is a fat
        // pointer (16 bytes) + discriminant; `Slot` adds at most a niche-free discriminant.
        let v = std::mem::size_of::<Value>();
        let s = std::mem::size_of::<Slot>();
        // Observed on x86-64: Value = 32 bytes, Slot = 32 bytes (the larger variants added since the first VM).
        assert!(v <= 32, "size_of::<Value>() = {v}");
        assert!(s <= 32, "size_of::<Slot>() = {s}");
    }
}
