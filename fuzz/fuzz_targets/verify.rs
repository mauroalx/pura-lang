#![no_main]
//! Fuzz the bytecode verifier: decode arbitrary bytes, then (on a successful decode) verify against the
//! conformance catalog (the standard natives, the test-only resource natives and their handle types). Must never
//! panic/UB/OOM/hang — only controlled VerifyError. Exercises the admissibility budget (VerifyLimits).
use libfuzzer_sys::fuzz_target;
use pura_bytecode::{decode, verify};
use pura_vm::NativeHost;

fuzz_target!(|data: &[u8]| {
    if let Ok(module) = decode(data) {
        let reg = NativeHost::conformance().with_collections().registry();
        let _ = verify(&module, &reg);
    }
});
