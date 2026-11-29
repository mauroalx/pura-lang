#![no_main]
//! Fuzz the bytecode verifier: decode arbitrary bytes, then (on a successful decode) verify against
//! the standard M0 native registry (`print`). Must never panic/UB/OOM/hang — only controlled
//! VerifyError. Exercises the admissibility budget (VerifyLimits).
use libfuzzer_sys::fuzz_target;
use pura_bytecode::{decode, verify, NativeArity, NativeRegistry, NativeSig, ValTy};

fuzz_target!(|data: &[u8]| {
    if let Ok(module) = decode(data) {
        // Standard M0 registry: `print` at index 0 (AtLeast(0) -> Unit).
        let reg = NativeRegistry::from_sigs(vec![NativeSig {
            arity: NativeArity::AtLeast(0),
            ret: ValTy::Unit,
        }]);
        let _ = verify(&module, &reg);
    }
});
