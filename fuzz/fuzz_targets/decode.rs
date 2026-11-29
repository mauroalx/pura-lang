#![no_main]
//! Fuzz the bytecode decoder on arbitrary bytes (untrusted-input boundary). Counts/lengths are checked
//! before allocation (DecodeLimits); must never panic/UB/OOM/hang — only controlled DecodeError.
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    let _ = pura_bytecode::decode(data);
});
