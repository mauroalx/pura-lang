//! Format v9 open upvalues at run time: sharing in both directions while open, closing by every exit path (return,
//! controlled panic and unwinding, the run's teardown, `UpvalClose`), the closed cell after the frame is gone, one
//! upvalue per variable, exact steps, exact reference counts and no leak. Every test asserts which closing path ran
//! (`frame::UPVAL_CLOSES`), so a test that passes through another path does not count as coverage of this one.

use super::*;
use crate::frame::UPVAL_CLOSES;
use pura_bytecode::TypeRef;

fn cell_slot() -> pura_bytecode::CaptureSlot {
    pura_bytecode::CaptureSlot {
        kind: pura_bytecode::CaptureKind::Cell,
        ty: int(),
    }
}
fn open(dst: u32, src: u32) -> Instr {
    Instr::UpvalOpen {
        dst: Reg(dst),
        src: Reg(src),
        ty: TypeRef::Open(0),
    }
}
fn get_up(dst: u32, idx: u16) -> Instr {
    Instr::GetUpval { dst: Reg(dst), idx }
}
fn set_up(idx: u16, src: u32) -> Instr {
    Instr::SetUpval { idx, src: Reg(src) }
}
fn body(name: &str, ret_ty: TypeExpr, regs: u32, code: Vec<Instr>) -> FunctionChunk {
    let mut f = func(name, vec![], ret_ty, regs, code);
    f.kind = pura_bytecode::FunctionKind::ClosureBody;
    f.captures = vec![cell_slot()];
    f
}
fn closes_reset() {
    UPVAL_CLOSES.with(|c| c.set((0, 0, 0)));
}
fn closes() -> (u64, u64, u64) {
    UPVAL_CLOSES.with(std::cell::Cell::get)
}
fn fn_int() -> TypeExpr {
    TypeExpr::Func {
        params: vec![],
        ret: Box::new(int()),
    }
}

/// `swap() -> Int { r0 := upval; r1 := 7; upval := r1; return r0 }` (function 1 of the modules below).
fn swap_body() -> FunctionChunk {
    body(
        "swap",
        int(),
        2,
        vec![get_up(0, 0), load(1, 2), set_up(0, 1), ret(0)],
    )
}

#[test]
fn an_open_upvalue_shares_the_declaring_register_in_both_directions() {
    // main: r0 := 1; r1 := upval(r0); r2 := closure(swap, [r1]); r0 := 5; r3 := r2(); r4 := r3 + r0; return r4.
    // The closure reads the declaring frame's current value (5) and its write (7) is the declaring frame's register:
    // 5 + 7 = 12. Steps: LoadConst 1, UpvalOpen 1, MakeClosure 1 + 1 capture, LoadConst 1, CallIndirect 1 + argc 0;
    // swap: GetUpval 1, LoadConst 1, SetUpval 1, Return 1; IntArith 1, Return 1 — 12.
    let mut main = func(
        "main",
        vec![],
        int(),
        5,
        vec![
            load(0, 0),
            open(1, 0),
            make_closure(2, 1, vec![1]),
            load(0, 1),
            call_ind(3, 0, 2),
            add(4, 3, 0),
            ret(4),
        ],
    );
    main.type_exprs = vec![int()];
    let m = module(
        vec![main, swap_body()],
        vec![Const::Int(1), Const::Int(5), Const::Int(7)],
    );
    closes_reset();
    assert!(matches!(
        exec_with(&m, 0, &[], &steps(12)).0,
        Ok(Value::Int(12))
    ));
    assert_eq!(crate::exec::test_hooks::last_steps(), 12);
    assert_eq!(
        exec_with(&m, 0, &[], &steps(11)).0.unwrap_err(),
        VmError::StepBudgetExceeded { max: 11 }
    );
    closes_reset();
    assert!(matches!(exec(&m, 0), Ok(Value::Int(12))));
    // Closed once, by main's return (a frame exit); everything released.
    assert_eq!(closes(), (0, 1, 0));
    assert_eq!(crate::exec::test_hooks::last_live(), 0, "no leak");
}

#[test]
fn a_closure_that_outlives_its_frame_keeps_the_closed_value() {
    // mk() -> fn() -> Int { r0 := 1; r1 := upval(r0); r2 := closure(bump, [r1]); r0 := 10; return r2 }
    // bump() -> Int { r0 := upval; r1 := 1; r0 := r0 + r1; upval := r0; return r0 }
    // main: r0 := mk(); r1 := r0(); r2 := r0(); r3 := r1 + r2 (11 + 12); return r3.
    let mut mk = func(
        "mk",
        vec![],
        fn_int(),
        3,
        vec![
            load(0, 0),
            open(1, 0),
            make_closure(2, 2, vec![1]),
            load(0, 1),
            ret(2),
        ],
    );
    mk.type_exprs = vec![int()];
    let bump = body(
        "bump",
        int(),
        2,
        vec![get_up(0, 0), load(1, 0), add(0, 0, 1), set_up(0, 0), ret(0)],
    );
    let main = func(
        "main",
        vec![],
        int(),
        4,
        vec![
            Instr::Call {
                func: FuncIdx(1),
                base: Reg(0),
                argc: 0,
                dst: Reg(0),
                targs: vec![],
            },
            call_ind(1, 0, 0),
            call_ind(2, 0, 0),
            add(3, 1, 2),
            ret(3),
        ],
    );
    let m = module(vec![main, mk, bump], vec![Const::Int(1), Const::Int(10)]);
    closes_reset();
    assert!(matches!(exec(&m, 0), Ok(Value::Int(23))));
    assert_eq!(closes(), (0, 1, 0), "closed by mk's return");
    assert_eq!(crate::exec::test_hooks::last_live(), 0, "no leak");
}

#[test]
fn the_returned_closure_holds_a_closed_cell_with_the_last_value() {
    // entry() -> fn() -> Int { r0 := 1; r1 := upval(r0); r2 := closure(swap, [r1]); r0 := 5; return r2 }: the result
    // closure's slot is a closed cell holding 5 (the value at the frame's exit), owned once by the closure.
    let mut entry = func(
        "entry",
        vec![],
        fn_int(),
        3,
        vec![
            load(0, 0),
            open(1, 0),
            make_closure(2, 1, vec![1]),
            load(0, 1),
            ret(2),
        ],
    );
    entry.type_exprs = vec![int()];
    let m = module(
        vec![entry, swap_body()],
        vec![Const::Int(1), Const::Int(5), Const::Int(7)],
    );
    crate::exec::test_hooks::on_result(|v, st| {
        assert_eq!(
            st.open_upval_count(),
            0,
            "nothing open after the frame's exit"
        );
        let cell = crate::value::capture_get(v, 0, &mut st.heap)
            .expect("capture 0")
            .unwrap();
        let Value::Obj(h) = &cell else {
            panic!("a cell")
        };
        assert!(matches!(
            st.heap.get(h),
            Ok(crate::value::HObj::Cell(Value::Int(5)))
        ));
        assert_eq!(st.heap.rc(h), Ok(2), "the closure and this probe");
        cell.release(&mut st.heap);
    });
    closes_reset();
    exec(&m, 0).expect("runs");
    assert_eq!(closes(), (0, 1, 0));
    assert_eq!(
        crate::exec::test_hooks::last_live(),
        0,
        "closure and cell reclaimed"
    );
}

#[test]
fn a_controlled_panic_closes_the_open_upvalues_of_every_unwound_frame() {
    // f(): r0 := 1; r1 := upval(r0); r2 := closure(div, [r1]); r3 := r2(); return r3, where div divides by zero.
    // main: r0 := f(); return r0. The panic unwinds f and main; f's upvalue is closed (by the unwinding's frame
    // release, or the teardown), and everything is released.
    let mut f = func(
        "f",
        vec![],
        int(),
        4,
        vec![
            load(0, 0),
            open(1, 0),
            make_closure(2, 2, vec![1]),
            call_ind(3, 0, 2),
            ret(3),
        ],
    );
    f.type_exprs = vec![int()];
    let div = body(
        "div",
        int(),
        2,
        vec![
            get_up(0, 0),
            load(1, 1),
            Instr::IntArith {
                op: pura_bytecode::NumBinOp::Div,
                dst: Reg(0),
                a: Reg(0),
                b: Reg(1),
            },
            ret(0),
        ],
    );
    let main = func(
        "main",
        vec![],
        int(),
        1,
        vec![
            Instr::Call {
                func: FuncIdx(1),
                base: Reg(0),
                argc: 0,
                dst: Reg(0),
                targs: vec![],
            },
            ret(0),
        ],
    );
    let m = module(vec![main, f, div], vec![Const::Int(1), Const::Int(0)]);
    closes_reset();
    assert_eq!(
        exec(&m, 0).unwrap_err(),
        VmError::DivByZero { func: 2, pc: 2 }
    );
    // Closed once, by the unwinding's release of f's frame (not by the teardown).
    assert_eq!(closes(), (0, 1, 0));
    assert_eq!(
        crate::exec::test_hooks::last_live(),
        0,
        "no leak after the panic"
    );
}

#[test]
fn upval_close_starts_a_fresh_binding_and_reopening_shares_one_upvalue() {
    // main: r0 := 1; r1 := upval(r0); r2 := upval(r0) (the same upvalue); r3 := closure(swap, [r1]);
    // r4 := closure(swap, [r2]); close r0 (the binding ends: both closures keep 1); r0 := 5;
    // r5 := r3() (1; sets 7 in the shared closed cell); r6 := r4() (7, the other closure sees the same cell);
    // r5 := r5 + r6 (8) + r0 (5) = 13; return.
    let mut main = func(
        "main",
        vec![],
        int(),
        7,
        vec![
            load(0, 0),
            open(1, 0),
            open(2, 0),
            make_closure(3, 1, vec![1]),
            make_closure(4, 1, vec![2]),
            Instr::UpvalClose { reg: Reg(0) },
            load(0, 1),
            call_ind(5, 0, 3),
            call_ind(6, 0, 4),
            add(5, 5, 6),
            add(5, 5, 0),
            ret(5),
        ],
    );
    main.type_exprs = vec![int()];
    let m = module(
        vec![main, swap_body()],
        vec![Const::Int(1), Const::Int(5), Const::Int(7)],
    );
    closes_reset();
    assert!(matches!(exec(&m, 0), Ok(Value::Int(13))));
    assert_eq!(
        closes(),
        (1, 0, 0),
        "closed by UpvalClose only (nothing open at the return)"
    );
    assert_eq!(crate::exec::test_hooks::last_live(), 0, "no leak");
    // Closing a register that is not open (here: twice) does nothing.
    let mut twice = m.clone();
    twice.functions[0]
        .code
        .insert(6, Instr::UpvalClose { reg: Reg(0) });
    if let Instr::CallIndirect { .. } = twice.functions[0].code[8] {
    } else {
        panic!("layout")
    }
    closes_reset();
    assert!(matches!(exec(&twice, 0), Ok(Value::Int(13))));
    assert_eq!(closes(), (1, 0, 0));
}

#[test]
fn an_upvalue_left_open_by_a_panicking_entry_is_closed_by_its_frame_release() {
    // main itself opens r0 and panics (division by zero) while the upvalue is open: the unwinding releases main's
    // frame, which closes it.
    let mut main = func(
        "main",
        vec![],
        int(),
        4,
        vec![
            load(0, 0),
            open(1, 0),
            make_closure(2, 1, vec![1]),
            load(3, 1),
            Instr::IntArith {
                op: pura_bytecode::NumBinOp::Div,
                dst: Reg(3),
                a: Reg(0),
                b: Reg(3),
            },
            ret(3),
        ],
    );
    main.type_exprs = vec![int()];
    let m = module(
        vec![main, swap_body()],
        vec![Const::Int(1), Const::Int(0), Const::Int(7)],
    );
    closes_reset();
    assert_eq!(
        exec(&m, 0).unwrap_err(),
        VmError::DivByZero { func: 0, pc: 4 }
    );
    assert_eq!(closes(), (0, 1, 0));
    assert_eq!(crate::exec::test_hooks::last_live(), 0, "no leak");
}

#[test]
fn an_upvalue_left_open_by_a_resource_termination_is_closed_by_the_teardown() {
    // main opens r0, makes the closure and loops forever: the step budget ends the run (a resource termination, which
    // runs no cleanup and unwinds no frame) while the upvalue is open; the teardown closes it and releases everything.
    let mut main = func(
        "main",
        vec![],
        int(),
        3,
        vec![
            load(0, 0),
            open(1, 0),
            make_closure(2, 1, vec![1]),
            Instr::Jump {
                target: CodeOffset(3),
            },
        ],
    );
    main.type_exprs = vec![int()];
    let m = module(
        vec![main, swap_body()],
        vec![Const::Int(1), Const::Int(0), Const::Int(7)],
    );
    closes_reset();
    assert_eq!(
        exec_with(&m, 0, &[], &steps(50)).0.unwrap_err(),
        VmError::StepBudgetExceeded { max: 50 }
    );
    assert_eq!(closes(), (0, 0, 1), "closed by the teardown");
    assert_eq!(crate::exec::test_hooks::last_live(), 0, "no leak");
}
