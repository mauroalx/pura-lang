//! A call whose frame does not fit the call-depth or aggregate-register limits is rejected before the callee's
//! registers are allocated. This test runs in its own process so the peak resident size it reads belongs to it alone.
#![cfg(target_os = "linux")]

use pura_bytecode::{verify, BytecodeModule, FuncIdx, FunctionChunk, Instr, PrimTy, Reg, TypeExpr};
use pura_vm::{run, Limits, NativeHost, VmError};

/// The callee's register window: 4,194,304 registers, 128 MiB of 32-byte slots if it were allocated.
const WIDE: u32 = 1 << 22;

fn unit() -> TypeExpr {
    TypeExpr::Prim(PrimTy::Unit)
}

fn module() -> BytecodeModule {
    let mut main = FunctionChunk::new("main", 0);
    main.ret_ty = unit();
    main.num_registers = 1;
    main.code = vec![
        Instr::Call {
            func: FuncIdx(1),
            base: Reg(0),
            argc: 0,
            dst: Reg(0),
            targs: vec![],
        },
        Instr::Return { src: None },
    ];
    let mut wide = FunctionChunk::new("wide", 0);
    wide.ret_ty = unit();
    wide.num_registers = WIDE;
    wide.code = vec![Instr::Return { src: None }];
    let mut m = BytecodeModule::new();
    m.functions = vec![main, wide];
    m
}

/// Peak resident set size of this process so far, in KiB.
fn peak_kib() -> u64 {
    let status = std::fs::read_to_string("/proc/self/status").expect("procfs");
    status
        .lines()
        .find_map(|l| l.strip_prefix("VmHWM:"))
        .and_then(|v| v.trim().trim_end_matches("kB").trim().parse().ok())
        .expect("VmHWM")
}

#[test]
fn a_rejected_call_allocates_no_callee_frame() {
    let m = module();
    let host = NativeHost::new();
    let registry = host.registry();
    let verified = verify(&m, &registry).expect("the module verifies");
    // The callee's frame is allowed on its own, but together with `main`'s one register it exceeds the aggregate.
    let over_aggregate = Limits {
        max_frame_registers: WIDE,
        max_total_registers: u64::from(WIDE),
        ..Limits::default()
    };
    // The call depth allows `main` only.
    let over_depth = Limits {
        max_frame_registers: WIDE,
        max_total_registers: u64::from(WIDE) + 1,
        max_call_depth: 1,
        ..Limits::default()
    };
    let before = peak_kib();
    let mut out = Vec::new();
    assert_eq!(
        run(&verified, &host, &mut out, &over_aggregate).unwrap_err(),
        VmError::TotalFrameRegistersExceeded {
            max: u64::from(WIDE)
        }
    );
    assert_eq!(
        run(&verified, &host, &mut out, &over_depth).unwrap_err(),
        VmError::CallDepthExceeded { max: 1 }
    );
    let grown_kib = peak_kib().saturating_sub(before);
    // A callee frame would add 131,072 KiB; nothing close to that may appear.
    assert!(
        grown_kib < 16 * 1024,
        "peak resident size grew by {grown_kib} KiB during rejected calls"
    );
    // Control: with room for both frames the same call runs, and the frame is really allocated.
    let fits = Limits {
        max_frame_registers: WIDE,
        max_total_registers: u64::from(WIDE) + 1,
        ..Limits::default()
    };
    assert!(run(&verified, &host, &mut out, &fits).is_ok());
    // The wide frame's storage: `WIDE` slots (16 bytes each since the compact representation; 32 before). The control
    // must reach at least three quarters of it (derived from the slot size, not a fixed byte count).
    let wide_kib = u64::from(WIDE) * std::mem::size_of::<pura_vm::Slot>() as u64 / 1024;
    assert!(
        peak_kib().saturating_sub(before) >= wide_kib * 3 / 4,
        "the control call must allocate the wide frame"
    );
}
