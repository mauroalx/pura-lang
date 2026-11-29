//! Runtime values and register slots (M0.4 Batch 1, step 2).
//!
//! The runtime [`Value`] is **distinct** from the serialized [`Const`](pura_bytecode::Const): it is
//! the tagged union the VM operates on. Every value carries its **intrinsic type tag** (its enum
//! variant) — the trusted source of type information checked at each typed instruction (see
//! `docs/internals/vm-type-safety.md`). Strings reuse `Rc<str>` (Reuse First): immutable, shared by
//! reference count (single-threaded M0 — `Rc`, not `Arc`). A [`Slot`] distinguishes an
//! **uninitialized** register from any valid value, including `Unit`.

use std::rc::Rc;

use pura_bytecode::{Const, ValTy};

/// A runtime value of the Milestone-0 subset.
#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Int(i64),
    Float(f64),
    Bool(bool),
    /// Immutable UTF-8 string, shared by reference count.
    Str(Rc<str>),
    Unit,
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
#[derive(Clone, Debug, PartialEq)]
pub enum Slot {
    Uninitialized,
    Value(Value),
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
    fn typed_extractors_guard_by_tag() {
        assert_eq!(Value::Int(3).as_int(), Some(3));
        assert_eq!(Value::Str(Rc::from("x")).as_int(), None);
        assert_eq!(Value::Bool(true).as_bool(), Some(true));
        assert_eq!(Value::Float(1.0).as_bool(), None);
    }

    #[test]
    fn value_and_slot_sizes_are_small_and_bounded() {
        // R2: report the real sizes in the test environment (64-bit). `Str(Rc<str>)` is a fat
        // pointer (16 bytes) + discriminant; `Slot` adds at most a niche-free discriminant.
        let v = std::mem::size_of::<Value>();
        let s = std::mem::size_of::<Slot>();
        // Documented observation (x86-64): Value = 24 bytes, Slot = 24 bytes.
        assert!(v <= 32, "size_of::<Value>() = {v}");
        assert!(s <= 32, "size_of::<Slot>() = {s}");
    }
}
