# Pura-Lang

> **Status: EXPERIMENTAL (pre-Alpha).** Pura-Lang is an open-source, desktop-first programming
> language under active, early development. The current milestone (M0) is a minimal, correct,
> testable language core — it is **not** a finished language and is **not** ready for production use.
> We publish it early and honestly: what works today is small; what is planned is specified in the
> RFCs. See [What works today](#what-works-today) and [docs/known-limitations.md](docs/known-limitations.md).

**Repository:** https://github.com/mauroalx/pura-lang

Pura-Lang is an interpreted language focused on **desktop application development** (Linux first;
Windows and macOS considered in the architecture). Its priorities are developer productivity,
predictability, safety by default, fast startup, low resource use, and simple distribution.

## What works today (Milestone 0)

M0 is a complete, end-to-end minimal core: source text is compiled to bytecode, verified, and
executed on a register-based virtual machine via the `pura` CLI.

- Integer (`Int`, 64-bit, checked arithmetic) and floating-point (`Float`, IEEE-754) values
- Bindings: `let` (immutable), `var` (mutable), `const` (compile-time evaluated)
- Functions, recursion (direct and mutual/forward), and a single `main()` entry point
- Control flow: `if` / `else`, `while`, and short-circuit `&&` / `||`
- The `print` built-in
- A bytecode format with a verifier, deterministic compilation, and source-mapped diagnostics

**Maturity:** EXPERIMENTAL. Error handling is a controlled-failure model inside the VM: for the M0
input contracts and the input classes covered by the tests and fuzzing, invalid input is handled with
controlled diagnostics rather than an uncontrolled Rust panic. This is a tested, scoped contract — not
a universal proof of defect absence. The runtime is **not** a security sandbox for untrusted code — see
[docs/architecture/security-model.md](docs/architecture/security-model.md).

## What is not implemented yet

Modules, collections, generics, a standard library, rich string/Unicode operations, the Desktop
SDK, reactivity, concurrency, and persistence (SQLite) are **specified in the RFCs but not
implemented**. Each is clearly marked in [docs/feature-matrix.md](docs/feature-matrix.md).
"Specified does not mean implemented."

## Build and run

Requires a recent stable Rust toolchain (see `rust-toolchain.toml`).

```sh
cargo build --release -p pura-cli
# write a program, e.g. hello.pr:
#   fn main() { print("hello, world") }
target/release/pura run hello.pr
```

The workspace uses only the Rust standard library for the M0 core (no external production
dependencies) and forbids `unsafe` code in all production crates (`unsafe_code = "forbid"`); the only
exception is the standalone, development-only fuzzing infrastructure, which is not part of the
distributed product.

## A first program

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

## Documentation

- [Getting Started](docs/getting-started.md)
- [Language directions & architecture](docs/language-directions.md)
- [Internals](docs/internals/) — how the compiler and VM work
- [Specifications (RFCs)](docs/rfcs/) and [Architecture decisions (ADRs)](docs/adr/)
- [Grammar (EBNF)](docs/spec/grammar-m0.ebnf)
- [Feature matrix](docs/feature-matrix.md) · [Known limitations](docs/known-limitations.md) · [Roadmap](docs/roadmap.md)
- [Conformance](docs/conformance.md) · [Benchmarking methodology](docs/benchmarking-methodology.md)

## Contributing

Pura-Lang is in an early, specification-driven phase: language changes require an approved RFC
before implementation. See [CONTRIBUTING.md](CONTRIBUTING.md), [GOVERNANCE.md](GOVERNANCE.md), and
[CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md).

## Security

Please report vulnerabilities privately — see [SECURITY.md](SECURITY.md). The security model and its
current limitations are described in [docs/architecture/security-model.md](docs/architecture/security-model.md).

## License

Apache-2.0. See [LICENSE](LICENSE).
