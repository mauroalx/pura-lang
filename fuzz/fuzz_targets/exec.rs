#![no_main]
//! Fuzz the execution boundary: decode arbitrary bytes, verify (standard registry), and execute any module
//! the verifier accepts under tight runtime limits. Exercises generic execution (per-activation type
//! environments, lookup-only resolution, ValueEq/ValueCmp) on verified modules. Must never panic/UB/OOM/
//! hang — only controlled DecodeError/VerifyError/VmError.
use libfuzzer_sys::fuzz_target;
use pura_bytecode::{decode, verify};
use pura_vm::{run, Limits, NativeHost};

fuzz_target!(|data: &[u8]| {
    let Ok(module) = decode(data) else { return };
    let host = NativeHost::with_print();
    let reg = host.registry();
    let Ok(verified) = verify(&module, &reg) else { return };
    let limits = Limits {
        max_steps: 20_000,
        max_call_depth: 64,
        max_frame_registers: 1024,
        max_total_registers: 16_384,
        max_eq_work: 20_000,
        max_resolve_work: 20_000,
    };
    let _ = run(&verified, &host, &mut std::io::sink(), &limits);
});
