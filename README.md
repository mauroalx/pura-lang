<div align="center">

<img src="branding/pura-icon.svg" width="96" height="96" alt="Pura" />

# Pura-Lang

**A desktop-first, general-purpose programming language.**

Designed for productivity, correctness, and responsive native applications.

![status](https://img.shields.io/badge/status-active%20alpha-orange)
![license](https://img.shields.io/badge/license-Apache%202.0-blue)
![written in](https://img.shields.io/badge/written%20in-Rust-DEA584)
![platform](https://img.shields.io/badge/platform-Linux%20first-0A7E8C)

[Getting Started](docs/getting-started.md) · [Documentation](docs/) · [Feature Matrix](docs/feature-matrix.md) · [Roadmap](docs/roadmap.md) · [Milestones](docs/MILESTONES.md) · [Contributing](CONTRIBUTING.md)

</div>

---

> **Status: EXPERIMENTAL — active Alpha.** Pura-Lang is an open-source language under active, early
> development. The published core is a minimal, correct, testable foundation — it is **not** a finished
> language and is **not** ready for production use. We publish early and honestly: what works today is
> small; what is planned is specified in the RFCs. *Specified does not mean implemented.* The authoritative,
> versioned state of every feature is **[docs/feature-matrix.md](docs/feature-matrix.md)**.

## Overview

Pura-Lang is an interpreted, desktop-first, general-purpose programming language implemented in Rust. Its
priorities are developer productivity, predictability, safety by default, fast startup, low resource use, and
simple distribution. Linux is the first target; Windows and macOS are considered in the architecture.

Source text is compiled to a verified bytecode and executed on a register-based virtual machine through the
`pura` command-line tool.

## Design philosophy

- **Correctness and safety first.** Checked integer arithmetic, explicit mutability, and controlled,
  source-mapped diagnostics over silent failure.
- **Honest maturity.** Implemented, specified, and planned are tracked separately; the feature matrix is the
  single source of truth, and limitations are documented, not hidden.
- **Desktop-first, general-purpose.** Built toward responsive native desktop applications without being
  limited to them.
- **Specification-driven.** Language changes require an approved RFC before implementation.

See **[docs/PRINCIPLES.md](docs/PRINCIPLES.md)** for the full set.

## Quick start

Requires a recent stable Rust toolchain (see `rust-toolchain.toml`).

```sh
git clone https://github.com/mauroalx/pura-lang
cd pura-lang
cargo build --release -p pura-cli
```

Write a program, `hello.pr`:

```
fn main() {
    print("Hello, Pura!")
}
```

Run it:

```sh
target/release/pura run hello.pr
```

A slightly larger example (recursion):

```
fn fib(n: Int) -> Int {
    if n < 2 { return n }
    return fib(n - 1) + fib(n - 2)
}

fn main() {
    print(fib(10))   // 55
}
```

More runnable programs are in [`examples/`](examples/).

## Architecture

Pura-Lang is a small, auditable toolchain, all in one Rust workspace:

1. **Lexer + parser** produce an AST with stable node identities and source-mapped diagnostics.
2. **Semantic analysis** resolves names and types (local inference), checks mutability and returns, and
   produces a resolved semantic model.
3. **Compilation** lowers that model to a **bytecode** with an explicit instruction set, a constant pool,
   and authoritative per-function signatures. Compilation is deterministic.
4. **The verifier** checks a bytecode module before it runs (types at call boundaries, structural limits);
   the Alpha pipeline rejects older, incompatible bytecode versions.
5. **A register-based virtual machine** executes the verified module via the `pura` CLI, with a per-run,
   reference-counted heap reached through validated handles, enforced resource limits, and controlled runtime
   diagnostics.

The language core (lexer, parser, semantic analysis, bytecode, verifier, virtual machine and the logical module
resolver) uses only the Rust standard library and has no external dependencies. The single external dependency in
the workspace is `rustix`, pinned to one exact version and used only by the Linux source provider
(`crates/pura-source-linux`), which needs kernel facilities the standard library does not expose
(see [docs/internals/source-provider.md](docs/internals/source-provider.md)). `scripts/check-deps.sh` enforces this
boundary. All production crates forbid `unsafe` in their own code; the only exception is the standalone,
development-only fuzzing infrastructure, which is not part of the distributed product.

## Development status

Pura-Lang is in **active Alpha**. The exact, versioned status of each feature —
`NOT_STARTED` / `IN_PROGRESS` / `PARTIAL` / `IMPLEMENTED`, with maturity `EXPERIMENTAL` / `PREVIEW` /
`STABLE` — is maintained in **[docs/feature-matrix.md](docs/feature-matrix.md)**, the single source of truth.

- **Working today (EXPERIMENTAL):** the end-to-end core — `Int` (64-bit, checked) and `Float` (IEEE-754)
  values with bitwise operators and shifts on `Int`; hexadecimal, octal and binary literals, digit separators,
  Unicode escapes, raw and multi-line strings; `let` / `var` / `const` bindings; functions, recursion, and a single
  `main()` entry; `if` / `else`, `while`, short-circuit `&&` / `||`; the `print` built-in; records, enums and pattern
  matching, with methods, associated functions and private fields declared on records and enums; a generics subset
  (generic records, enums, functions and members with capability bounds and local type-argument inference);
  first-class functions and closures; the
  error model (`Option`, `Result`, `Error`, the `?` operator, deterministic cleanup with `defer`/`using`, unwinding on
  panics); modules with imports, visibility and stable type identity; an optional step budget and finite default
  resource limits on `pura run`; typed collections (`List`, `Map`, `Set`) with `for` loops and weak references; and the bytecode format,
  verifier, deterministic compilation and source-mapped diagnostics. The native
  catalog declares no resource type yet (files and other resources come with the standard library).
- **Specified but not implemented:** the standard library, reactivity, concurrency, persistence, and the
  Desktop SDK are **specified in the RFCs** and tracked in the feature matrix. *Specified does not mean implemented.*
  The milestone plan is in [docs/MILESTONES.md](docs/MILESTONES.md).

**Maturity note.** Error handling is a controlled-failure model inside the VM: for the covered input
contracts and the classes exercised by the tests and fuzzing, invalid input yields controlled diagnostics
rather than an uncontrolled panic. This is a tested, scoped contract — **not** a universal proof of defect
absence, and the runtime is **not** a security sandbox for untrusted code (see
[docs/architecture/security-model.md](docs/architecture/security-model.md) and
[docs/known-limitations.md](docs/known-limitations.md)).

## Documentation

- **[Getting Started](docs/getting-started.md)** — build the toolchain and run your first program.
- **[Language reference](docs/language-reference.md)** — syntax and semantics of the current subset.
- **[Language directions & architecture](docs/language-directions.md)** · **[Internals](docs/internals/)** —
  how the compiler and VM work.
- **[Feature matrix](docs/feature-matrix.md)** · **[Known limitations](docs/known-limitations.md)** ·
  **[Roadmap](docs/roadmap.md)** · **[Milestones](docs/MILESTONES.md)** · **[Conformance](docs/conformance.md)**.
- **[Specifications (RFCs)](docs/rfcs/)** and **[Architecture decisions (ADRs)](docs/adr/)**.

## Contributing

Pura-Lang is in an early, specification-driven phase: language changes require an approved RFC before
implementation. Please read **[CONTRIBUTING.md](CONTRIBUTING.md)**, **[GOVERNANCE.md](GOVERNANCE.md)**, and
the **[Code of Conduct](CODE_OF_CONDUCT.md)** first. CONTRIBUTING also describes how AI-assisted development
is used on this project, transparently and proportionally.

## Security

Please report vulnerabilities **privately** — see **[SECURITY.md](SECURITY.md)**. The security model and its
current limitations are described in
**[docs/architecture/security-model.md](docs/architecture/security-model.md)**.

## License

Pura-Lang's **software** is licensed under **[Apache-2.0](LICENSE)**.

The **official Pura icon** (`branding/pura-icon.svg`) is licensed under **[CC BY 4.0](branding/LICENSE)** — free
to use, including commercially, with attribution. This grants **copyright** permissions only, **not** trademark
rights: the "Pura" / "Pura-Lang" names and marks are not licensed, and no use may imply official origin,
affiliation, endorsement, or certification (a separate trademark policy governs that). Truthful, referential,
and promotional use — for example, stating that software is "built with Pura" — is welcome. The wordmark and
lockup are not distributed yet.
