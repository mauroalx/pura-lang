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
    // The conformance language catalog (with the generic collection natives, format v8, so typed native calls are
    // reached, and the kernel natives, injected as the driver injects them).
    let host = NativeHost::with_services(
        pura_natives::Catalog::language(true),
        pura_vm::HostServices { kernels: Some(&pura_std_kernels::KERNELS), platform: None },
    )
    .expect("every kernel is provided");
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
        // Far above what a 16 KiB module needs, so preparation is admitted and execution is reached — except for
        // one input in sixteen, selected by a hash of the WHOLE input (not by one structural byte: the bytecode format
        // fixes the trailing bytes, so a byte-based choice selected almost every seed), whose budget stops preparation
        // inside a phase chosen by the hash: the units charged before that phase (sizing: functions; resolver: closed
        // entries; catalog: natives; reference sets and lowering: instructions each; constants: constants) plus a part
        // of the phase's own units. Every phase's refusal path is reached; the other inputs keep the high budget.
        max_prepare_work: {
            let h = data.iter().fold(0xcbf2_9ce4_8422_2325_u64, |h, &b| (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3));
            if h % 16 == 0 {
                let instrs: u64 = module.functions.iter().map(|f| f.code.len() as u64).sum();
                let costs = [
                    module.functions.len() as u64,
                    verified.frozen_instances().len() as u64,
                    host.len() as u64,
                    instrs,
                    instrs,
                    module.consts.entries().len() as u64,
                ];
                let phase = ((h >> 8) % costs.len() as u64) as usize;
                let before: u64 = costs[..phase].iter().sum();
                before + (h >> 16) % costs[phase].max(1)
            } else {
                1 << 20
            }
        },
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
    let outcome = run(&verified, &host, &mut std::io::sink(), &limits);
    // Path report for reachability checks: with PURA_FUZZ_PATH_REPORT set, each executed input
    // prints whether preparation was refused by the budget. Off by default (no effect on normal fuzzing).
    if std::env::var_os("PURA_FUZZ_PATH_REPORT").is_some() {
        let refused = matches!(outcome, Err(pura_vm::VmError::PrepareWorkExceeded { .. }));
        eprintln!("PURA_PATH prepare_refused={refused} budget={}", limits.max_prepare_work);
    }
});
