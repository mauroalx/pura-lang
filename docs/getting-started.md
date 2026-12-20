# Getting Started

> Pura-Lang is **EXPERIMENTAL** and in its Alpha stage. This guide covers building the toolchain and running a
> program. The implemented language subset (composite types, generics, functions and closures, error handling,
> modules) is described in the [language reference](language-reference.md) and the [feature matrix](feature-matrix.md);
> collections and the standard library are not implemented yet (see [MILESTONES.md](MILESTONES.md)).

## Prerequisites

- A recent **stable Rust toolchain** (the exact version is pinned in `rust-toolchain.toml`).
- To **run** programs: Linux 5.6 or later with procfs at `/proc`, on x86-64 or 64-bit ARM. `pura run` reads source
  files only through a confined Linux source provider and refuses to load them on other systems; Linux x86-64 (glibc)
  is the tested platform. See [Platform requirements](cli-reference.md#platform-requirements).

## Build the toolchain

```sh
git clone https://github.com/mauroalx/pura-lang
cd pura-lang
cargo build --release -p pura-cli
```

The resulting binary is `target/release/pura`. The M0 core uses only the Rust standard library (no
external production dependencies) and forbids `unsafe` code.

## Your first program

Create `hello.pr`:

```
fn main() {
    print("hello, world")
}
```

Run it:

```sh
target/release/pura run hello.pr
```

A program can span several files (modules, EXPERIMENTAL; see [language reference §16](language-reference.md#16-modules-and-imports-alpha-a4--experimental)).
`pura run main.pr` treats the entry file's directory as the application root; `--package-root DIR` names another root,
and `--root ALIAS=DIR` adds a library package imported as `@ALIAS`:

```sh
target/release/pura run app/main.pr --package-root .
target/release/pura run app/main.pr --root mathlib=vendor/mathlib
```

Sources are read only beneath their root and never through a symbolic link: if the entry file is itself a symbolic
link and its target is a regular source file, run the target by its own path. The full command
line, exit codes and platform requirements are in the [CLI reference](cli-reference.md).

## What the language supports today

- **Values:** `Int` (64-bit, checked arithmetic), `Float` (IEEE-754), `Bool`, `String` (literals), and `Unit`.
- **Bindings:** `let` (immutable), `var` (mutable), `const` (compile-time evaluated).
- **Functions:** declarations, parameters, return types, recursion; a single `main()` entry point.
- **Control flow:** `if` / `else`, `while`, short-circuit `&&` / `||`.
- **Output:** the `print` built-in.

Example — a function, recursion, and control flow (from the tested `examples/gcd.pr`):

```
fn gcd(a: Int, b: Int) -> Int {
    if b == 0 { return a }
    return gcd(b, a % b)
}

fn main() {
    print(gcd(48, 18))     // 6
    print(gcd(1071, 462))  // 21
}
```

For mutable state, use a **local** `var` (declared with `var`); function parameters are not reassigned in
M0. More runnable programs are in [`examples/`](../examples/). Every executable example is validated
before publication.

## What is not available yet

Strings beyond literals, collections, a standard library (including resources such as files and `@std` modules), a
package manager, the Desktop SDK, concurrency, and persistence are **specified but not implemented**; see the
[feature matrix](feature-matrix.md) for what is available. If a
program uses an unsupported construct, you get an explicit diagnostic — never silently wrong behavior.

## Diagnostics

Errors are reported with a stable `category:code` (e.g. `lexical:L0001`, `syntax:S0007`,
`semantic:E0006`) and a `file:line:column` location with a caret. Invalid or adversarial input is
rejected with a controlled diagnostic, not a crash.

## Next steps

- [Language directions & architecture](language-directions.md) — where the language is going.
- [Internals](internals/) — how the compiler and VM work.
- [Specifications (RFCs)](rfcs/) — the normative design.
- [Contributing](../CONTRIBUTING.md).
