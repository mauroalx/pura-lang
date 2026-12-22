#![no_main]
//! Fuzz the execution boundary: decode arbitrary bytes, verify against the conformance catalog (the standard
//! natives plus the test-only resource natives and handle types), and execute any module the verifier accepts
//! under tight runtime limits. Exercises generic execution, error values, cleanup entries and the handle table on
//! verified modules. Must never panic/UB/OOM/hang — only controlled DecodeError/VerifyError/VmError.
use libfuzzer_sys::fuzz_target;
use pura_bytecode::{decode, verify};
use pura_vm::{run, Limits, NativeHost};

fuzz_target!(|data: &[u8]| {
    let Ok(module) = decode(data) else { return };
    // The conformance catalog with the generic collection natives (format v8), so typed native calls are reached.
    let host = NativeHost::conformance().with_collections();
    let reg = host.registry();
    let Ok(verified) = verify(&module, &reg) else { return };
    let limits = Limits {
        steps: pura_vm::StepPolicy::finite(20_000).expect("supported step budget"),
        max_call_depth: 64,
        max_frame_registers: 1024,
        max_total_registers: 16_384,
        max_eq_work: 20_000,
        // Tight key work, so keyed collection operations reach their refusal path too.
        max_key_work: 20_000,
        max_resolve_work: 20_000,
        max_cleanup_entries: 64,
        max_error_secondaries: 8,
        max_error_weight: 256,
        max_report_secondaries: 8,
        max_handle_slots: 8,
        // Finite heap limits so the fuzzer also exercises the heap's admission and refusal paths.
        max_objects: 4096,
        max_heap_bytes: 1 << 20,
        // Finite decoded-data limit so the per-run instruction-stream refusal path is exercised too.
        max_decoded_bytes: 1 << 20,
    };
    let _ = run(&verified, &host, &mut std::io::sink(), &limits);
});
