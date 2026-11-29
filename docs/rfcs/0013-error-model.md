# RFC-0013 — Error-handling model

- **Identifier:** RFC-0013
- **Status:** Draft · **M0 subset Accepted (granular, 2026-11-27)** — the normative source for M0 is
  `docs/architecture/MILESTONE_0.md`; the public `Result` is **folded into Alpha** (per the ratified language
  direction); the rest remains Draft.
- **Date:** 2026-11-27
- **Related ADRs:** ADR-0006 (hybrid result + panic + sugar)
- **Prerequisites:** RFC-0003 (types), RFC-0001 (syntax); interacts with 0004/0006/0010/0011
- **Invariants:** I9 (error propagation)

## Maintainer review (2026-11-27) — ADR-0006 retained, kept Draft

**Typed errors and structure**
- **(C)** Typed errors with **stable per-domain categories** + structured context; **composition over a deep
  hierarchy**. Candidate official types: `IoError`, `NetworkError`, `DatabaseError`, `SerializationError`,
  etc. Structured information: category, **stable code**, message, operation, context, **cause**, secondary
  errors, native code, location, stack trace (per policy). **Do not** parse message text to obtain the
  category. Distinguish a **diagnostic** message from a **user-facing** message.
- **(C)** **Protection of sensitive data** in errors/logs/stack traces: **never** automatically include
  credentials, tokens, PII, full request bodies, or sensitive SQL parameters.

**Conversion and `?`**
- **(C)** `From`-style conversion (declared/verifiable); `?` propagates a compatible error or an
  **authorized, unambiguous** conversion; **reject** a nonexistent/ambiguous conversion with a diagnostic.
  **Do not** convert automatically to `String`/`Dynamic` (preserve category/cause/structure). `?` = early
  propagation **including cleanup** (RFC-0011).
- **(C)** A **`Result` is not silently discarded** — a diagnostic is mandatory (a compile error where the
  analysis allows); intentional discard must be **explicit**. Behavior under `Dynamic` (runtime validation);
  gradual boundaries **do not** bypass error/null safety. Errors from dynamic/callback/external functions are
  defined.

**Panic, workers, FFI**
- **(C)** Distinguish recoverable × contract violation × **panic-unwind** × **fatal abort**. **Do not** use
  panic for expected operational conditions (timeout, missing file, invalid JSON, DB unavailable). Panic
  propagation across function/task/worker/process; **isolate panic in workers** when runtime/resource
  integrity is guaranteed (without promising isolation that would compromise memory/global invariants).
- **(C)** **Unwinding is compatible with RFC-0011** (cleanup order, primary cause, aggregation of secondary
  failures, panic during cleanup, forced-shutdown limits). Internal panic containment is **not** a
  control-flow mechanism. Child tasks: propagate to the parent + cancel related tasks. Errors in event
  handlers/effects/watchers/UI callbacks: a recoverable error **does not** crash the app and is **not**
  discarded.
- **(C)** Recoverable native errors → official categories; **no** promise of recovery from segfault/
  corruption. **No unwinding across an incompatible ABI/FFI boundary** (containment + translation at the
  native boundary).

**Costs, scope**
- **(C)** Policy for **stack traces/source maps** (mandatory minimum vs detailed; cost on hot paths). **Do
  not** promise zero overhead for `?`/`Result`. **Correct the RFC's examples** to use the RFC-0011 lifecycle
  (do not teach opening a resource without cleanup).
- **(EI)** First milestone: runtime errors, diagnostics, basic propagation, `Result`, controlled panic,
  cleanup per resources. Advanced/async/FFI conversions are progressive. **Status: Draft.**

## Summary

A hybrid model (ADR-0006): **`Result` for recoverable errors** + **`panic` for unrecoverable errors /
invariant violations** + **propagation sugar (`?`)**, with **typed** errors, per-domain categories, and
contracts for resources/workers/FFI/panic.

## Goals (to formalize)

- **(C)** `Result<T,E>` as part of the signature; `?` for ergonomic propagation; **panic** for invariant
  violations / unrecoverable conditions.
- **(C)** **Recoverable errors do not** unexpectedly terminate desktop apps; **do not discard errors
  silently** (consistent with RFC-0012).
- **(C)** **Typed errors**; stack traces; **cause chaining** (preserve the primary cause, aggregate
  secondary — coordinated with RFC-0011); **resource release** on the error path (RFC-0011).
- **(C)** **Panic** behavior across **task × worker × process** (distinguish **unwind × abort**,
  RFC-0011/0006); propagation under concurrency (RFC-0006).
- **(C)** Stable per-domain **error categories** (io/net/db/serialization/…), independent of OS messages.
- **(C)** **FFI** boundary: native errors converted into recoverable errors; without corrupting memory.

## Non-goals

- **(X)** Exceptions with implicit unwinding everywhere; Java-style checked exceptions.
- No requirement for a complex error hierarchy initially.

## Specification (Draft)

```
fn read(p: String) -> Result<Text, IoError> {
    let f = fs.open(p)?          // propagates IoError
    return Ok(f.read_all()?)
}
```

- **(EI)** Error-type conversion/combination with sugar (avoiding the friction of combining errors). The
  mechanism is to be decided (Open questions).
- **(C)** A `panic` in a worker **does not** bring down the whole process by default — an explicit policy
  (RFC-0006/0011).

## Dependencies

RFC-0003 (typed errors / null safety), RFC-0001 (`?`/syntax), RFC-0011 (cleanup on error/panic), RFC-0006
(propagation across tasks), RFC-0010 (I/O errors), RFC-0008 (DB errors).

## Impact / security / performance

A cross-cutting foundation for all modules. `?` must have no significant hidden cost; panic/unwind have a
cost — to be measured. Security: errors must not leak sensitive data in logs.

## Testing strategy · Acceptance criteria

Conformance of propagation, categories, panic in worker/FFI, cleanup on error, cause aggregation; negative
cases. Accepted when the contracts (result/panic/`?`/typed/categories/workers/FFI) are formalized. **Explicit
approval required.**

## Open questions

1. **Panic during unwinding** — guarantees (coordinated with RFC-0011).
2. Error hierarchy vs **flat + context** (avoiding the friction of combining errors).
3. The error-conversion mechanism for `?` (traits? `From`-like?).
4. Typed errors vs `Dynamic`/gradual boundary (RFC-0003).

## References

ADR-0006; error-ergonomics research; RFC-0003/0006/0011.

## Alpha subset — ratified and adopted (2026-11-29; ADR-0024) — AUTHORITATIVE

> **Authoritative and self-contained.** Normative Alpha contract for the fallible-value core. **Ratified/adopted ≠
> implemented ≠ conformant.** The whole RFC remains Draft; the **implementation is owned by a later batch (A3)**.

**`Result` / `Option` + postfix `?`.** The fallible-value core is `Result<T, E>` and `Option<T>` (ordinary generic
enums) with propagation via the **postfix `?`** operator (early-return of the error or empty case). This core is folded
into the Alpha. Error compatibility/conversion at `?` is explicit (no silent widening beyond the declared error type).

**Cleanup aggregation.** A fallible cleanup preserves the **primary error** and **ordered secondary** failures
(consistent with RFC-0011): the primary cause is retained and secondary cleanup failures are attached in order. The
concrete name of the aggregate error type is a contract deferred to the implementing batch.

**Failure semantics.** A cleanup-only failure surfaces as a recoverable error by default (no implicit panic). An
infallible function containing an unhandled fallible cleanup is a compile-time diagnostic (RFC-0011). Cleanup is **not**
promised after fatal process termination. **Close does not imply cancel.**
