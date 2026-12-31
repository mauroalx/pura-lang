# ADR-0032 — Kernels outside the VM and scoped admission

- **Status:** Accepted — 2026-12-31. *Accepted is not the same as integrated or conformant.*
- **Related:** ADR-0031.
- **Language:** English (canonical).

## Context

Every native was implemented inside the VM crate, with access to its internals, and native payloads were allocated before
being charged to the heap limits. A growing standard library needs implementations outside the core that cannot reach VM
internals, and allocations whose size depends on the input need to be admitted before they happen.

## Decision

- **Sealed kernel API** (`pura_vm::kernel`).
  - A catalog group can be provided by *kernels*: functions implemented outside the VM crate, injected by the host when it
    builds its native host.
  - Kernels see only the kernel context and typed builders; no constructor of the context or of a result value is public,
    and there is no access to the heap, frames or registers.
  - A host missing a required kernel is refused at construction with an error. Building a native host from a catalog never
    panics: a catalog that needs kernels is a construction error when no kernels are supplied.
  - Kernels may consume and produce opaque **value** types of the catalog (never handle types), through typed builders
    within the declared result shape (for example `Result<List<T>, Error>`). Each kernel's arguments are checked
    centrally against the catalog signature **before** the kernel runs; a refused call has no effect.
- **Kernels are leaves.** They do not run Pura code, do not change the control of the run and do not use platform
  services. `PlatformServices` is a separate capability trait, which currently provides no services: it is a foundation,
  not an I/O implementation.
- **Dependency direction.** Core crates never depend on kernel crates; the dependency gate refuses any core crate that
  reaches a non-core workspace crate.
- **Scoped admission.**
  - Input-sized results are built through admission builders: work is charged, bytes are reserved, and only then is the
    storage allocated.
  - Cancelling releases exactly what was reserved; finishing converts the reservation into the object's charge.
  - A momentary peak (a buffer and its final copy coexisting) is admitted as transient bytes.

## Trust boundary

Kernel crates are **trusted implementation code** of the distribution, not a sandbox for arbitrary third-party code.
- Safe Rust does not prevent a kernel from leaking a builder with `mem::forget`. A leaked builder leaves its reservation
  charged until the end of the run, which ends as an integrity failure: memory is over-counted, never allocated without
  being counted.
- The work a kernel declares is trusted; the VM does not measure the kernel's own computation.
- The remaining cases (for example a leaked shared argument, or a panicking kernel) are documented in the VM internals.

## Consequences

The mechanism is the extension point for the standard library; each library family still defines its API and its
resource contract.
