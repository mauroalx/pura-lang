//! Register-window arithmetic at representable maxima: every instruction with a register window (`Call`, `CallNative`,
//! `CallIndirect`, `CollExtend`, `IterInit`, `IterNext`) whose window `[base, base + len)` would end past `2^32` in a
//! frame of `u32::MAX` registers is refused structurally with `ArgRangeOutOfFrame` (the range check is done in 64
//! bits), before any later pass computes `base + i` in 32 bits. On a small frame, a window ending exactly at the
//! frame's size passes the range check and one register further is refused. (`CallNativeT` needs a module with a typed
//! return instance; its case is in the VM crate's tests, on a compiled module.)

use super::*;
use crate::{CodeOffset, FuncIdx, FunctionChunk, IterMode, NativeIdx, Reg};
use pura_natives::Catalog;

fn registry() -> NativeRegistry {
    NativeRegistry::of_catalog(Catalog::language(false))
}

/// The first native of the registry with arity `want`.
fn native_with(reg: &NativeRegistry, want: NativeArity) -> u32 {
    (0..reg.len())
        .find(|&i| reg.get(i).is_some_and(|s| s.arity == want))
        .unwrap_or_else(|| panic!("a native of arity {want:?}")) as u32
}

/// Function 0 `main` (arity 0, `nreg` registers) holding `instr` then `Return`; function 1 `g` of arity 3.
fn module(nreg: u32, instr: Instr) -> BytecodeModule {
    let mut m = BytecodeModule::new();
    let mut f = FunctionChunk::new("main", 0);
    f.num_registers = nreg;
    f.code = vec![instr, Instr::Return { src: None }];
    m.functions.push(f);
    let mut g = FunctionChunk::new("g", 3);
    g.num_registers = 3;
    g.code = vec![Instr::Return { src: None }];
    m.functions.push(g);
    m
}

/// The window instructions with an argument window of `argc` registers at `base`.
fn call_shapes(reg: &NativeRegistry, base: u32, argc: u16) -> Vec<(&'static str, Instr)> {
    let variadic = native_with(reg, NativeArity::AtLeast(0));
    vec![
        (
            "Call",
            Instr::Call {
                func: FuncIdx(1),
                base: Reg(base),
                argc,
                dst: Reg(0),
                targs: vec![],
            },
        ),
        (
            "CallNative",
            Instr::CallNative {
                native: NativeIdx(variadic),
                base: Reg(base),
                argc,
                dst: Reg(0),
            },
        ),
        (
            "CallIndirect",
            Instr::CallIndirect {
                base: Reg(base),
                argc,
                callee: Reg(0),
            },
        ),
        (
            "CollExtend",
            Instr::CollExtend {
                coll: Reg(0),
                base: Reg(base),
                count: argc,
            },
        ),
    ]
}

/// The iteration instructions with their three-register state window at `state`.
fn state_shapes(state: u32) -> Vec<(&'static str, Instr)> {
    vec![
        (
            "IterInit",
            Instr::IterInit {
                state: Reg(state),
                coll: Reg(0),
                mode: IterMode::Elements,
            },
        ),
        (
            "IterNext",
            Instr::IterNext {
                state: Reg(state),
                dst: Reg(0),
                dst2: None,
                exit: CodeOffset(1),
            },
        ),
    ]
}

fn range_refused(r: &Result<(), VerifyError>) -> bool {
    matches!(r, Err(VerifyError::ArgRangeOutOfFrame { func: 0, pc: 0 }))
}

#[test]
fn a_window_whose_end_wraps_in_32_bits_is_refused_by_the_range_check() {
    let reg = registry();
    // `base = u32::MAX - 1 < nreg = u32::MAX`: the window's last register `base + 2` is `2^32`, `0` in 32 bits.
    let base = u32::MAX - 1;
    let mut shapes = call_shapes(&reg, base, 3);
    shapes.extend(state_shapes(base));
    for (name, i) in shapes {
        let __imp1_src = module(u32::MAX, i);
        let __imp1 = crate::test_imported(&__imp1_src, &reg);
        let r = verify(&__imp1, &reg).map(|_| ());
        assert!(
            range_refused(&r),
            "{name}: a wrapping window must be refused by the range check, got {r:?}"
        );
    }
}

#[test]
fn a_window_ending_at_the_frame_size_passes_the_range_check_and_one_more_is_refused() {
    let reg = registry();
    // A frame of 8 registers: a 3-register window at 5 ends exactly at 8; at 6 it ends at 9.
    let mut fit = call_shapes(&reg, 5, 3);
    fit.extend(state_shapes(5));
    for (name, i) in fit {
        let __imp2_src = module(8, i);
        let __imp2 = crate::test_imported(&__imp2_src, &reg);
        let r = verify(&__imp2, &reg).map(|_| ());
        assert!(
            !range_refused(&r),
            "{name}: an exact fit is not a range error: {r:?}"
        );
    }
    let mut past = call_shapes(&reg, 6, 3);
    past.extend(state_shapes(6));
    for (name, i) in past {
        let __imp3_src = module(8, i);
        let __imp3 = crate::test_imported(&__imp3_src, &reg);
        let r = verify(&__imp3, &reg).map(|_| ());
        assert!(
            range_refused(&r),
            "{name}: one register past the frame must be refused, got {r:?}"
        );
    }
    // The largest representable frame: a window ending exactly at `u32::MAX` passes the range check.
    for (name, i) in call_shapes(&reg, u32::MAX - 3, 3) {
        let __imp4_src = module(u32::MAX, i);
        let __imp4 = crate::test_imported(&__imp4_src, &reg);
        let r = verify(&__imp4, &reg).map(|_| ());
        assert!(
            !range_refused(&r),
            "{name}: an exact fit at the largest frame: {r:?}"
        );
    }
}
