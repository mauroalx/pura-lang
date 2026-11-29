#![no_main]
//! Fuzz the parser (untrusted-input boundary). Includes the deep/degenerate class (deep/degenerate
//! nesting). Must never panic/UB/OOM/hang; deep nesting must be a controlled S0007, recovery bounded.
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if let Ok(s) = std::str::from_utf8(data) {
        let _ = pura_parser::parse_source("fuzz.pr", s.to_string());
    }
});
