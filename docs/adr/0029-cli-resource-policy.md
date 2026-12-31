# ADR-0029 — Finite default resource limits for `pura run`

- **Status:** Accepted — 2026-12-31. Maintainer ratification of the default values. *Accepted is not the same as
  integrated or conformant*: the implementation and its evidence are tracked in the feature matrix, the changelog and the
  tests.
- **Language:** English (canonical).

## Context

The VM library's default `Limits` admit any amount of object payload, any number of live objects, any amount of
preparation work and decoded program data: an embedder chooses its own policy. The command line used those library
defaults, so a runaway program (one that keeps growing a collection, recursing or allocating) ran until the operating
system stopped it. Compilation memory grows with the size of the source before any runtime limit applies; with the
previous source limit (64 MiB for the whole program), compiling a large program could exhaust a memory-limited process
before the compiler refused it.

## Decision

`pura run` applies **finite, fixed defaults** that do not depend on the machine's memory, each configurable by a flag:

| Limit | Default | Flag |
|---|---|---|
| Object payload bytes | 384 MiB | `--max-heap-bytes SIZE\|unlimited` |
| Live objects | 2^22 | `--max-objects N\|unlimited` |
| Active calls | 1,024 | `--max-call-depth N` |
| Preparation work | 2^24 units | `--max-prepare-work N\|unlimited` |
| Decoded program data | 64 MiB | `--max-decoded-bytes SIZE\|unlimited` |
| Source of the whole program | 4 MiB | `--max-source-bytes SIZE` |

- After a limit error, a `help:` line names the flag.
- A malformed, out-of-range or repeated value is a usage error (exit status 64).
- `unlimited` removes a limit explicitly.
- The VM library's own defaults are unchanged.

The values were chosen against a reference of **1 GiB of resident memory** for the `pura` process. In calibration on a
64-bit Linux machine:
- representative legitimate programs ran with no refusal;
- unbounded programs (collection, object, string and closure growth, recursion, and a program that exhausts the object and
  byte limits together) were refused with a controlled resource-limit error before a 1 GiB memory cgroup ran out, with
  peaks around 610 MiB;
- a program larger than the source limit is refused before compilation.

## Consequences

- These are **logical** limits. They are not a bound on resident memory: each object's bookkeeping, the allocator's
  overhead and retention, the interpreter's structures and compilation are outside them. The ratio between resident memory
  and counted bytes depends on the program's shape. No universal RSS bound is claimed.
- Programs that legitimately need more raise the corresponding limit explicitly.
- Library features that allocate memory outside the object heap must recalibrate these values when they are introduced.
