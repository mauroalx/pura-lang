#![no_main]
//! Fuzz the lexer (untrusted-input boundary). Must never panic/UB/OOM/hang on arbitrary input.
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if let Ok(s) = std::str::from_utf8(data) {
        let _ = pura_lexer::lex(s);
    }
});
