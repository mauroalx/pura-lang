//! Value representation tests: layout, materialization, and preserved equality semantics.

use super::*;
use pura_bytecode::FloatBits;

fn heap() -> Heap {
    new_heap(u32::MAX, u64::MAX).unwrap()
}
fn s(h: &mut Heap, x: &str) -> Value {
    alloc_or_release(h, HObj::Str(Rc::from(x))).unwrap()
}
fn comp(h: &mut Heap, ti: u32, var: u32, fields: Vec<Value>) -> Value {
    alloc_or_release(
        h,
        HObj::Comp {
            type_idx: ti,
            variant: var,
            fields,
        },
    )
    .unwrap()
}
fn eq(a: &Value, b: &Value, h: &Heap) -> bool {
    let envs = TypeEnvs::default();
    structural_eq_metered(a, b, h, &envs, &mut CmpBudget::new(MAX_EQ_WORK, None)).unwrap()
}

#[test]
fn value_is_16_bytes_and_carries_no_drop_glue_in_release() {
    assert_eq!(std::mem::size_of::<Value>(), 16);
    assert_eq!(std::mem::size_of::<Slot>(), 16);
    #[cfg(not(debug_assertions))]
    assert!(!std::mem::needs_drop::<Value>());
}

#[test]
fn constants_materialize_exactly_including_negative_zero_and_nan() {
    let mut h = heap();
    let nz = from_const(&Const::Float(FloatBits::from_f64(-0.0)), &mut h).unwrap();
    assert!(matches!(nz, Value::Float(x) if x.to_bits() == (-0.0f64).to_bits()));
    let nan = from_const(&Const::Float(FloatBits::from_f64(f64::NAN)), &mut h).unwrap();
    assert!(matches!(nan, Value::Float(x) if x.is_nan()));
    let i = from_const(&Const::Int(i64::MIN), &mut h).unwrap();
    assert!(matches!(i, Value::Int(i64::MIN)));
    let st = from_const(&Const::Str("héllo".into()), &mut h).unwrap();
    assert_eq!(st.as_str(&h).map(|x| &**x), Some("héllo"));
    st.release(&mut h);
    assert_eq!(h.live(), 0);
}

#[test]
fn equality_is_structural_and_float_equality_is_ieee() {
    let mut h = heap();
    let (a1, a2) = (s(&mut h, "x"), s(&mut h, "x"));
    let r1 = comp(&mut h, 3, 0, vec![Value::Int(1), a1]);
    let r2 = comp(&mut h, 3, 0, vec![Value::Int(1), a2]);
    assert!(
        eq(&r1, &r2, &h),
        "distinct allocations with equal contents are equal"
    );
    let b = s(&mut h, "y");
    let r3 = comp(&mut h, 3, 0, vec![Value::Int(1), b]);
    assert!(!eq(&r1, &r3, &h));
    assert!(
        !eq(&Value::Float(f64::NAN), &Value::Float(f64::NAN), &h),
        "NaN != NaN"
    );
    assert!(
        eq(&Value::Float(0.0), &Value::Float(-0.0), &h),
        "0.0 == -0.0"
    );
    for v in [r1, r2, r3] {
        v.release(&mut h);
    }
    assert_eq!(h.live(), 0);
}

#[test]
fn structural_equality_is_stack_safe_and_teardown_is_iterative_on_deep_values() {
    let mut h = heap();
    let build = |h: &mut Heap| {
        let mut v = Value::Int(7);
        for _ in 0..100_000 {
            v = comp(h, 0, 0, vec![v]);
        }
        v
    };
    let (a, b) = (build(&mut h), build(&mut h));
    let envs = TypeEnvs::default();
    let r = structural_eq_metered(&a, &b, &h, &envs, &mut CmpBudget::new(u64::MAX, None));
    assert_eq!(r, Ok(true));
    a.release(&mut h);
    b.release(&mut h);
    assert_eq!(
        h.live(),
        0,
        "iterative, allocation-free cascade released 200k objects"
    );
}

#[test]
fn duplication_counts_and_release_reclaims() {
    let mut h = heap();
    let v = s(&mut h, "z");
    let d = v.dup(&mut h).unwrap();
    let Value::Obj(x) = &v else { unreachable!() };
    assert_eq!(h.rc(x), Ok(2));
    d.release(&mut h);
    assert_eq!(h.rc(x), Ok(1));
    v.release(&mut h);
    assert_eq!(h.live(), 0);
}

// ---- value unit tests of the earlier representation, adapted to the heap ------------------------------------------

fn seq(a: &Value, b: &Value, h: &Heap, budget: u64) -> Result<bool, CmpFail> {
    let envs = TypeEnvs::default();
    structural_eq_metered(a, b, h, &envs, &mut CmpBudget::new(budget, None))
}

#[test]
fn comparison_step_conversion_is_max_one_ceil_units_over_64() {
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
    let mut b = CmpBudget::new(10, Some(0));
    assert_eq!(b.charge(10), Ok(()));
    assert_eq!(b.charge(1), Err(CmpFail::EqWork));
    let mut b = CmpBudget::new(1000, Some(0));
    assert_eq!(b.charge(64), Ok(()));
    assert_eq!(b.consumed(), 64);
    assert_eq!(b.charge(1), Err(CmpFail::Steps));
    let mut b = CmpBudget::new(100, Some(0));
    assert_eq!(b.charge(101), Err(CmpFail::EqWork));
}

#[test]
fn tag_reflects_variant_and_typed_extractors_guard_by_tag() {
    let mut h = heap();
    let st = s(&mut h, "x");
    assert_eq!(Value::Int(1).ty(&h), Ok(ValTy::Int));
    assert_eq!(Value::Float(1.0).ty(&h), Ok(ValTy::Float));
    assert_eq!(Value::Bool(true).ty(&h), Ok(ValTy::Bool));
    assert_eq!(st.ty(&h), Ok(ValTy::Str));
    assert_eq!(Value::Unit.ty(&h), Ok(ValTy::Unit));
    assert_eq!(Value::Int(3).as_int(), Some(3));
    assert_eq!(st.as_int(), None);
    assert_eq!(Value::Bool(true).as_bool(), Some(true));
    assert_eq!(Value::Float(1.0).as_bool(), None);
    st.release(&mut h);
}

#[test]
fn uninitialized_is_distinct_from_unit() {
    assert!(!Slot::Uninitialized.is_initialized());
    assert!(Slot::Value(Value::Unit).is_initialized());
    assert!(Slot::Uninitialized.owns_nothing() && Slot::Value(Value::Unit).owns_nothing());
}

#[test]
fn composite_equality_is_structural_not_allocation() {
    let mut h = heap();
    let mk = |h: &mut Heap, ti, var, f: Vec<Value>| comp(h, ti, var, f);
    let (a, b) = (
        mk(&mut h, 0, 0, vec![Value::Int(10), Value::Int(20)]),
        mk(&mut h, 0, 0, vec![Value::Int(10), Value::Int(20)]),
    );
    assert!(eq(&a, &b, &h));
    let (c, d) = (
        mk(&mut h, 0, 0, vec![Value::Int(1)]),
        mk(&mut h, 1, 0, vec![Value::Int(1)]),
    );
    assert!(!eq(&c, &d, &h), "different nominal type");
    let e = mk(&mut h, 0, 1, vec![Value::Int(1)]);
    assert!(!eq(&c, &e, &h), "different variant");
    let (n1, n2) = (
        mk(&mut h, 0, 0, vec![Value::Float(f64::NAN)]),
        mk(&mut h, 0, 0, vec![Value::Float(f64::NAN)]),
    );
    assert!(!eq(&n1, &n2, &h), "NaN field ⇒ not equal");
    // The SAME object compared with itself: field-wise (no identity shortcut).
    assert!(eq(&c, &c, &h));
    assert!(
        !eq(&n1, &n1, &h),
        "a shared NaN object is not equal to itself"
    );
    for v in [a, b, c, d, e, n1, n2] {
        v.release(&mut h);
    }
    assert_eq!(h.live(), 0);
}

#[test]
fn structural_eq_exact_work_boundary() {
    let mut h = heap();
    let a = comp(
        &mut h,
        0,
        0,
        vec![Value::Int(1), Value::Int(2), Value::Int(3)],
    );
    let b = comp(
        &mut h,
        0,
        0,
        vec![Value::Int(1), Value::Int(2), Value::Int(3)],
    );
    assert_eq!(
        seq(&a, &b, &h, 3),
        Err(CmpFail::EqWork),
        "required-1 must fail closed"
    );
    assert_eq!(seq(&a, &b, &h, 4), Ok(true), "exactly required");
    assert_eq!(seq(&a, &b, &h, 5), Ok(true), "required+1");
    a.release(&mut h);
    b.release(&mut h);
}

#[test]
fn structural_eq_wide_primitive_exhausts_small_budget() {
    let mut h = heap();
    let a = comp(&mut h, 0, 0, (0..1000).map(Value::Int).collect());
    let b = comp(&mut h, 0, 0, (0..1000).map(Value::Int).collect());
    assert_eq!(seq(&a, &b, &h, 500), Err(CmpFail::EqWork));
    assert_eq!(seq(&a, &b, &h, 1001), Ok(true));
    assert_eq!(seq(&a, &b, &h, 1000), Err(CmpFail::EqWork));
    a.release(&mut h);
    b.release(&mut h);
}

#[test]
fn structural_eq_charges_string_length() {
    let mut h = heap();
    let len = 10_000u64;
    let t = "a".repeat(len as usize);
    let (sa, sb) = (s(&mut h, &t), s(&mut h, &t));
    let a = comp(&mut h, 0, 0, vec![sa]);
    let b = comp(&mut h, 0, 0, vec![sb]);
    let required = 1 + 1 + len;
    assert_eq!(seq(&a, &b, &h, required - 1), Err(CmpFail::EqWork));
    assert_eq!(seq(&a, &b, &h, required), Ok(true));
    a.release(&mut h);
    b.release(&mut h);
    assert_eq!(h.live(), 0);
}

#[test]
fn structural_eq_empty_and_mixed_composites() {
    let mut h = heap();
    let (ea, eb) = (comp(&mut h, 0, 0, vec![]), comp(&mut h, 0, 0, vec![]));
    assert_eq!(seq(&ea, &eb, &h, 0), Err(CmpFail::EqWork));
    assert_eq!(seq(&ea, &eb, &h, 1), Ok(true));
    let mk = |h: &mut Heap| {
        let inner = comp(h, 1, 0, vec![Value::Bool(true)]);
        comp(h, 0, 0, vec![Value::Int(7), inner, Value::Int(9)])
    };
    let (a, b) = (mk(&mut h), mk(&mut h));
    assert_eq!(seq(&a, &b, &h, 4), Err(CmpFail::EqWork));
    assert_eq!(seq(&a, &b, &h, 5), Ok(true));
    for v in [ea, eb, a, b] {
        v.release(&mut h);
    }
    assert_eq!(h.live(), 0);
}

#[test]
fn structural_eq_wide_and_shared_graph() {
    let mut h = heap();
    // A shared child reached by two paths on each side: equal; re-traversal is budget-bounded, not identity-based.
    let child = comp(&mut h, 2, 0, vec![Value::Int(7)]);
    let mk = |h: &mut Heap, c: &Value| {
        let (x, y) = (c.dup(h).unwrap(), c.dup(h).unwrap());
        let (ix, iy) = (comp(h, 1, 0, vec![x]), comp(h, 1, 0, vec![y]));
        comp(h, 0, 0, vec![ix, iy])
    };
    let (a, b) = (mk(&mut h, &child), mk(&mut h, &child));
    assert_eq!(seq(&a, &b, &h, MAX_EQ_WORK), Ok(true));
    let nan_child = comp(&mut h, 2, 0, vec![Value::Float(f64::NAN)]);
    let (na, nb) = (mk(&mut h, &nan_child), mk(&mut h, &nan_child));
    assert_eq!(
        seq(&na, &nb, &h, MAX_EQ_WORK),
        Ok(false),
        "a shared NaN subgraph is unequal, no identity shortcut"
    );
    for v in [a, b, na, nb, child, nan_child] {
        v.release(&mut h);
    }
    assert_eq!(h.live(), 0);
}

#[test]
fn structural_eq_self_comparison_respects_nan() {
    let mut h = heap();
    let ok = comp(&mut h, 0, 0, vec![Value::Int(1), Value::Bool(true)]);
    assert_eq!(seq(&ok, &ok, &h, MAX_EQ_WORK), Ok(true));
    let nan = comp(&mut h, 0, 0, vec![Value::Float(f64::NAN)]);
    assert_eq!(seq(&nan, &nan, &h, MAX_EQ_WORK), Ok(false));
    ok.release(&mut h);
    nan.release(&mut h);
}

#[test]
fn error_objects_are_charged_to_the_byte_limit() {
    // An Error's message bytes and nodes count against `max_heap_bytes`.
    let mut h = new_heap(u32::MAX, 16).unwrap();
    let e = Rc::new(crate::resources::ErrorObj::new(Rc::from(
        "a message longer than sixteen bytes",
    )));
    assert_eq!(
        alloc_or_release(&mut h, HObj::Error(e)).err(),
        Some(HeapError::ByteLimit)
    );
    assert_eq!(h.live(), 0);
}
