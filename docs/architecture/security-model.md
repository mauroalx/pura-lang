# Security Model

> **Status: EXPERIMENTAL.** This document describes the **actual** security posture of Pura-Lang's
> current implementation (Milestone 0) and its **planned** direction. It deliberately does **not**
> claim guarantees the language does not yet provide. Where a protection is planned but not
> implemented, it is labeled as such. This is engineering documentation, not a certification.
>
> **Key statement up front:** Pura-Lang's runtime provides **memory and operational safety for
> compiler-produced bytecode**. It is **not** a sandbox for executing untrusted, arbitrary, or
> deliberately tampered programs. **Memory safety is not the same as isolation of untrusted code.**

## 1. Threat assumptions (current)

Pura-Lang programs are currently treated as **trusted, locally-run desktop applications** authored or
installed by the user — the same trust level as any native application the user chooses to run. The
current model therefore assumes:

- The program source and the bytecode the toolchain produces from it are trusted.
- The host operating system and the Rust toolchain used to build the runtime are trusted.
- Untrusted, third-party, or network-delivered programs are **out of scope** for safe execution today.

## 2. Trust boundaries

| Boundary | Current handling |
|---|---|
| **Source → tokens → AST → semantic model** | Invalid input produces **controlled diagnostics** (stable `category:code`) rather than a Rust panic or process abort, for the input classes covered by our tests and fuzzing. Depth and recovery are bounded to limit resource use. |
| **Compiler → bytecode** | Compiler-produced bytecode preserves the language's declared type contracts (sema + lowering). |
| **Bytecode → verifier** | The verifier performs structural validation, definite-initialization analysis, and partial static type checks on bytecode of **any** origin, under its own work budget. It is **not** a sandbox. |
| **Verifier → VM** | The VM only runs **verified** bytecode (there is no public API path to execute unverified bytecode). Typed operations validate value tags at the point of use. |
| **VM → native (`print`)** | Native operations are invoked through a controlled boundary; absence of a native is a controlled error, not undefined behavior. |

## 3. What is guaranteed today (M0, for compiler-produced bytecode)

- **Memory safety:** the **production crates** forbid `unsafe` code (`unsafe_code = "forbid"`). The only
  exception is the **standalone, development-only fuzzing infrastructure**, which is **not part of the
  distributed product**. Within this policy, the implementation is memory-safe by construction.
- **Operational safety (scoped):** for the M0 input contracts and the input classes covered by our tests
  and fuzzing, malformed, adversarial, or truncated **input to the compiler** is rejected with controlled
  diagnostics rather than a process abort, and deeply nested input is bounded. This is a tested,
  resource-bounded contract for the covered classes — **not an unconditional guarantee for every possible
  input**; defects are handled per [SECURITY.md](../../SECURITY.md).
- **Controlled failure:** a Pura-Lang "panic" is a controlled VM failure, not an uncontrolled Rust panic
  or arbitrary execution.
- **Deterministic checked arithmetic:** integer overflow and division/remainder by zero are detected and
  reported, not silently wrapped.
- **Resource limits:** the decoder, verifier, and VM each apply **configurable** limits whose default
  thresholds are **ratified as provisional for the M0 scope** (configurable and revisable for future
  milestones) — provisional values, not permanent contracts. Every VM limit is validated against a supported ceiling
  before execution.
- **Execution time is not limited by default.** Ordinary execution has no cumulative instruction limit: a program
  that never ends runs until it is stopped. Memory and per-operation work stay bounded by the VM's limits. A finite
  step budget is opt-in (`pura run --max-steps N`, or a host's `StepPolicy::Finite`); a host running untrusted
  programs should use one, or an external time limit.

## 4. Explicit current limitations (do not over-rely)

- **Not a sandbox.** The runtime does **not** safely isolate untrusted or tampered programs. Full,
  use-independent type-contract enforcement for **arbitrarily tampered** bytecode is **not** claimed:
  the Milestone 0 bytecode format carries no function signatures, so some type contracts are checked
  at the point of use rather than statically for every tampered module (a bounded, documented
  limitation). Strengthening this is a planned, separately-authorized format evolution.
- **No filesystem/network/process isolation.** A Pura-Lang program currently has the privileges of the
  user running it.
- **No cryptography is implemented.** Cryptographic capabilities are deferred; when added they will
  reuse audited libraries (no custom cryptography). Encoding (e.g. Base64) is **not** cryptography.
- **Diagnostic resource policy:** a compilation stores at most 100 diagnostics (a provisional default). Errors beyond
  it make the compilation incomplete (nothing runs); warnings beyond their share are counted, not stored.

## 5. Planned security direction (not yet implemented)

- Strengthened static type-contract enforcement **before** any supported loading of external bytecode.
- A documented threat model and controls for untrusted input across the standard library
  (serialization limits, resource bounds, no implicit code execution on deserialization).
- Secure-by-default cryptography and sensitive-data handling (reuse-first; constant-time comparisons
  where needed; best-effort zeroization — without promising absolute secret erasure).
- Worker isolation and safe cross-worker data transfer as the concurrency model is implemented.
- Supply-chain controls for the build and (future) package ecosystem.

## 6. Reporting

Vulnerabilities are reported privately — see [SECURITY.md](../../SECURITY.md). A new normative security
RFC may be proposed in the future; this document is descriptive and does not by itself establish new
binding contracts.
