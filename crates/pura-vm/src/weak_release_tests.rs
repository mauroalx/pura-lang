//! Integration-level tests: release points of strong references that are reachable today (register
//! reassignment, activation end, run teardown), observed through the heap's non-latching weak probe; and the residual
//! `GetField` outcome (G-1) that was not discriminated before: a heap-valued field whose duplication fails.

use crate::frame::{ExecState, FrameKind};
use crate::limits::Limits;
use crate::rheap::WeakProbe;
use crate::value::{HObj, Value};
use crate::VmError;
use pura_bytecode::{FuncIdx, Reg};

fn state_with_frame(regs: u32, limits: &Limits) -> ExecState {
    let mut st = ExecState::with_handle_slots(0);
    st.push_frame(
        FuncIdx(0),
        regs,
        Reg(0),
        std::iter::empty(),
        None,
        None,
        FrameKind::Ordinary,
        limits,
    )
    .unwrap();
    st
}

fn weak_of(st: &mut ExecState, r: Reg) -> crate::rheap::WeakRef {
    let f = st.top_mut();
    match f.read(r, 0) {
        Ok(Value::Obj(h)) => f.heap.downgrade(h).unwrap(),
        other => panic!("not an object: {other:?}"),
    }
}

/// Reassigning the only register that holds an object releases it at the write: the weak reference dies there.
#[test]
fn register_reassignment_is_a_release_point() {
    let limits = Limits::default();
    let mut st = state_with_frame(2, &limits);
    st.top_mut()
        .alloc_into(Reg(0), HObj::Str("x".into()), &limits)
        .unwrap();
    let w = weak_of(&mut st, Reg(0));
    assert_eq!(st.heap.probe(&w), WeakProbe::Live);
    st.top_mut().write(Reg(0), Value::Int(1));
    assert_eq!(
        st.heap.probe(&w),
        WeakProbe::Dead,
        "released at the reassignment"
    );
    assert!(!st.heap.fault());
}

/// A second strong holder keeps the target alive across the reassignment; the weak reference dies only with the last.
#[test]
fn the_last_strong_reference_decides_destruction() {
    let limits = Limits::default();
    let mut st = state_with_frame(2, &limits);
    let mut f = st.top_mut();
    f.alloc_into(Reg(0), HObj::Str("x".into()), &limits)
        .unwrap();
    let copy = f.dup_reg(Reg(0), 0).unwrap();
    f.write(Reg(1), copy);
    let w = weak_of(&mut st, Reg(0));
    st.top_mut().write(Reg(0), Value::Unit);
    assert_eq!(st.heap.probe(&w), WeakProbe::Live, "r1 still holds it");
    st.top_mut().write(Reg(1), Value::Unit);
    assert_eq!(st.heap.probe(&w), WeakProbe::Dead);
}

/// Popping an activation releases its window: a target held only by that activation's registers is destroyed then.
#[test]
fn activation_end_is_a_release_point() {
    let limits = Limits::default();
    let mut st = state_with_frame(1, &limits);
    st.push_frame(
        FuncIdx(0),
        3,
        Reg(0),
        std::iter::empty(),
        None,
        None,
        FrameKind::Ordinary,
        &limits,
    )
    .unwrap();
    st.top_mut()
        .alloc_into(Reg(2), HObj::Str("inner".into()), &limits)
        .unwrap();
    let w = weak_of(&mut st, Reg(2));
    assert_eq!(st.heap.probe(&w), WeakProbe::Live);
    st.pop().expect("inner frame");
    assert_eq!(
        st.heap.probe(&w),
        WeakProbe::Dead,
        "released when its activation ended"
    );
    assert_eq!(st.heap.live(), 0);
}

/// Run teardown releases every remaining register: nothing survives it and every weak reference is dead.
#[test]
fn run_teardown_is_a_release_point() {
    let limits = Limits::default();
    let mut st = state_with_frame(2, &limits);
    st.top_mut()
        .alloc_into(Reg(1), HObj::Str("kept".into()), &limits)
        .unwrap();
    let w = weak_of(&mut st, Reg(1));
    let faulted = st.teardown(Vec::new(), Vec::new());
    assert!(!faulted);
    assert_eq!(st.heap.probe(&w), WeakProbe::Dead);
    assert_eq!(st.heap.live(), 0);
}

/// G-1 residual: reading a heap-valued field whose child count is at its maximum is a heap integrity error, and no
/// count changes (the out-of-range, non-composite, non-object and stale-handle outcomes are covered by
/// `exec::tests::field_reads_resolve_once_and_keep_every_outcome` and
/// `exec::tests::field_access_in_the_simple_loop_fails_closed_at_its_pc`).
#[test]
fn a_heap_field_whose_duplication_fails_is_a_heap_integrity_error() {
    let limits = Limits::default();
    let mut st = state_with_frame(4, &limits);
    let mut f = st.top_mut();
    f.alloc_into(Reg(1), HObj::Str("child".into()), &limits)
        .unwrap();
    let child = f.dup_reg(Reg(1), 0).unwrap();
    f.alloc_into(
        Reg(2),
        HObj::Comp {
            type_idx: 0,
            variant: 0,
            fields: vec![child],
        },
        &limits,
    )
    .unwrap();
    let Ok(Value::Obj(c)) = f.read(Reg(1), 0) else {
        unreachable!()
    };
    let c = c.clone_for_test();
    f.heap.force_rc_for_test(&c, u32::MAX);
    assert_eq!(f.dup_field_of(Reg(2), 0, 0), Err(VmError::HeapIntegrity));
    assert_eq!(f.heap.rc(&c), Ok(u32::MAX), "no count changed");
    // The heap-field path below the maximum still duplicates (+1): the refusal is due to the overflow alone.
    f.heap.force_rc_for_test(&c, 2);
    let got = f.dup_field_of(Reg(2), 0, 0).unwrap().unwrap();
    assert_eq!(f.heap.rc(&c), Ok(3));
    got.release(f.heap);
    std::mem::forget(c);
}
