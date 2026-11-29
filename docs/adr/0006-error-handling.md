# ADR-0006 — Error handling: hybrid (result + panic + sugar)

- **Status:** Accepted (directional) — 2026-11-27. Details in the error-model RFC.
- **Origin:** subsystems decision round, approved by the maintainer.

## Context

Error-handling research: Go (result) is verbose; Rust forces handling but combining errors is costly; exceptions
give good UX but hide control flow; the common split is error-as-value (recoverable) + panic (unrecoverable).

## Decision

**Result** for **recoverable** errors; **panic** for **invariant violations and unrecoverable failures**;
**syntactic sugar** for propagation/handling (`?`-style), prioritizing ergonomics and avoiding Go's verbosity.

## Conditions (approved — RFC scope)

1. Specify **stack traces, cause chaining, typed errors, resource release**, and behavior in **workers and
   FFI**.
2. Define the **impact of `panic`** on tasks, workers, and the main process.
3. **Recoverable errors must not unexpectedly terminate** desktop applications.

## Dependencies

Ties to ADR-0005 (typed types/errors), ADR-0004 (propagation under concurrency), ADR-0007 (errors at worker/FFI
boundaries). **Requires the error-model RFC.**
