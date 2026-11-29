# ADR-0016 — Testing: std.test + independent conformance suite

- **Status:** Accepted (directional) — 2026-11-27. `Required before Alpha`.

## Decision

An official built-in **`std.test`** + an **implementation-independent conformance suite** (inputs, expected
results, and diagnostics **bound to the RFCs**).

## Conditions (approved — RFC/toolchain scope)

1. Require: unit, integration, conformance, regression, negative, **golden tests**, **property-based**,
   **fuzzing** (lexer/parser/bytecode), memory safety, concurrency, cancellation, FFI, **SQLite persistence**,
   packaging, **end-to-end** reference apps.
2. **Reproducible benchmarks** with regression limits defined after baselines; test in **debug and release**.
3. **No mandatory test silently skipped**; known failures **documented and classified**.
4. **Beta with no** known critical failures, data corruption, known data races, or blocking regressions.

## Dependencies

The toolchain, the acceptance criteria of all RFCs. **A basic suite before Alpha.**
