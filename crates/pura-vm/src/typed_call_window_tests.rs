//! A typed native call (`CallNativeT`) whose argument window would end past `2^32` in a frame of `u32::MAX` registers
//! is refused by the verifier's 64-bit range check (`ArgRangeOutOfFrame`), before any later pass computes `base + i`
//! in 32 bits; a window ending exactly at the frame's size passes the range check and one register further is refused.
//! The other register-window instructions have the same cases in the verifier's own tests; this one needs a typed
//! return instance, so it rewrites the `m.get(k)` call of a compiled module.
use pura_bytecode::{verify, BytecodeModule, Instr, Reg, VerifyError};

use crate::switch_window_frame_tests::compile;
use crate::NativeHost;

/// The compiled module, the function and pc of its `CallNativeT` (arity 2).
fn typed_call_site() -> (BytecodeModule, usize, usize) {
    let m = compile("fn main() {\n    let m: Map<Int, Int> = [1: 2]\n    print(m.get(1))\n}\n");
    let (fi, pc) = m
        .functions
        .iter()
        .enumerate()
        .find_map(|(fi, f)| {
            f.code
                .iter()
                .position(|i| matches!(i, Instr::CallNativeT { argc: 2, .. }))
                .map(|pc| (fi, pc))
        })
        .expect("a typed native call");
    (m, fi, pc)
}

/// The module with the call's window at `base` in a frame of `nreg` registers; the verifier's result.
fn verify_at(nreg: u32, base: u32) -> (Result<(), VerifyError>, u32, u32) {
    let (mut m, fi, pc) = typed_call_site();
    m.functions[fi].num_registers = nreg;
    if let Instr::CallNativeT { base: b, .. } = &mut m.functions[fi].code[pc] {
        *b = Reg(base);
    }
    let host = NativeHost::standard().with_collections();
    (
        verify(&m, &host.registry()).map(|_| ()),
        fi as u32,
        pc as u32,
    )
}

#[test]
fn a_typed_native_call_window_is_range_checked_in_64_bits() {
    for (nreg, base, refused) in [
        // Ends at `2^32`: wraps to 0 in 32 bits.
        (u32::MAX, u32::MAX - 1, true),
        // Ends exactly at the frame's size.
        (u32::MAX, u32::MAX - 2, false),
        (8, 6, false),
        // One past it.
        (8, 7, true),
    ] {
        let (r, fi, pc) = verify_at(nreg, base);
        let is_range = matches!(r, Err(VerifyError::ArgRangeOutOfFrame { func, pc: p }) if func == fi && p == pc);
        assert_eq!(is_range, refused, "frame {nreg}, window at {base}: {r:?}");
    }
}
