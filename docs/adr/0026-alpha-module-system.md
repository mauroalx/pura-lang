# ADR-0026 — Alpha module system

- **Status:** Accepted — 2026-12-08. Maintainer ratification of the Alpha module subset. *Ratified/adopted is not the
  same as implemented or conformant* — implementation and conformance are tracked separately (feature matrix, tests).
- **Scope:** records the decision to adopt a module system for the Alpha, assigns the owner of its normative contract,
  and lists the compatibility exceptions it introduces for existing single-file programs. It is a decision record,
  not a specification: the contract is the **Alpha subset** section of [RFC-0007](../rfcs/0007-modules.md).
- **Related:** ADR-0008 (static, canonical, deterministic module resolution), ADR-0019 (reuse first), ADR-0024 (Alpha
  normative adoption).
- **Language:** English (canonical engineering language).

## Context

Until now a Pura-Lang program was a single source file. Real applications need several files, controlled visibility
between them, and reusable library code. ADR-0008 set the direction (static, canonical, deterministic resolution,
independent of the working directory). RFC-0007 explored a broader design (manifests, init order, external
dependencies) that is too large for the Alpha and partly depends on a package-management design that does not exist
yet.

## Decision

### 1. A compile-time, logical module system

- Modules are resolved and compiled **whole-program** into **one** bytecode module; the bytecode format is unchanged.
  There is **no module initialization at run time**, no runtime loader and no linker.
- A module is a `.pr` file. Module paths use `.` as separator: **bare absolute** paths resolve from the importing
  module's own package root, **leading-dot relative** paths from the importing module's directory, and **importer-local
  `@alias`** paths in another package. `@std` is reserved for the standard library.
- Import forms: whole-module (optionally aliased), selective (with per-name aliases) and ordinary wildcard imports.
  Explicit names prevail over wildcard names; conflicting wildcard names are ambiguous only where they are used.
- Declarations are **private by default**; `pub` makes them public. Named re-exports (`pub from P import x`) are
  supported; wildcard re-exports and default exports are not.
- A module's identity is its **package plus its logical path**; aliases never enter identity.
- Import cycles are rejected. The entry module has exactly one plain `main`; other modules are reusable and need none.
- Prelude shadowing is decided per module.
- `pub` is the language-wide visibility keyword. This does not decide any future object-model syntax.

### 2. Normative ownership

| Area | Owner |
|------|-------|
| Module paths, imports, visibility, re-exports, name resolution, identity, cycles, entry selection, limits | **RFC-0007** (§ *Alpha subset*) |
| Source-provider guarantees (how `pura run` reads files) | [internals/source-provider.md](../internals/source-provider.md), summarized in RFC-0007 |
| User-facing description | [language reference §16](../language-reference.md#16-modules-and-imports-alpha-a4--experimental) |

### 3. Compatibility exceptions for existing single-file programs

A program without imports compiles and runs as before, except for the following deliberate changes:

| Change | Rationale |
|---|---|
| `import`, `from`, `as` and `pub` are reserved words; using them as identifiers is a syntax error | they introduce the module syntax |
| an entry file larger than 16 MiB is rejected (exit status 66; the message names `module:M0008`) | source size was previously unbounded; the per-file bound now applies to every source |
| a `record` or `enum` named `Int`, `Float`, `Bool`, `String` or `Unit` is `semantic:E0021` | such a declaration was ambiguous with the built-in type |
| a `const` named like a generic function is `semantic:E0005` | the same rule already applied to non-generic functions |
| a generic `main` is `semantic:E0003`, and the virtual machine refuses a generic entry point | an entry point cannot receive type arguments |
| prelude-shadowing messages (`semantic:E0041` and the related native messages) say "module" instead of "program"; codes are unchanged | shadowing is now decided per module |
| the virtual machine refuses a bytecode module with two plain `main` functions (`AmbiguousEntryPoint`) instead of running the first | entry selection must not depend on function order; the compiler never produced two |
| a symbolic-link entry file is rejected (exit status 66); a directory given as entry file reads `source file rejected: directory` (exit status 66) | every source, the entry included, is read beneath its root without following symbolic links and only if it is a regular file |
| `pura run` loads source files only where a source provider exists (Linux on x86-64 or 64-bit ARM); elsewhere it reports `no safe source access on this system` (exit status 66) | an unconfined fallback read would silently drop the source-access guarantees |

Legacy entry file names (any name, for example `Teste.pr` or `hello-world.pr`) and layouts are preserved.

### 4. Platform consequence

The language, the compiler, the logical resolver, the bytecode and the virtual machine are portable by design and do
not require Linux (their builds have so far been verified for Linux targets only; see the
[CLI reference](../cli-reference.md#platform-requirements)). Only the command-line tool's **file loading** requires a platform source provider. The first
provider targets Linux (kernel 5.6 or later for `openat2`, procfs mounted at `/proc`, x86-64 or 64-bit ARM). Linux
first is an implementation priority, not a language restriction; providers for other systems are future work. Until
they exist, `pura run` fails closed on those systems instead of reading files without confinement.

## Consequences

- RFC-0007 carries an "Alpha subset — ratified and adopted" section but **remains Draft overall**.
- Single-file programs keep their behavior except for the exceptions listed above; conformance evidence compares
  diagnostic codes, exit status and standard output.
- The module system adds resource limits (provisional defaults, listed in RFC-0007) and new diagnostic codes
  (`module:M0001`–`M0008` and `M0010`–`M0014`; `semantic:E0043`–`E0048`, `E0050` and `E0051`, with `E0049` reserved;
  `syntax:S0016` and `S0017`).
- A package manager, manifests, lockfiles, versions, registries, remote or dynamic imports, physical-path imports and
  dependencies between library packages remain out of scope; library roots are supplied explicitly on the command line
  (`--root ALIAS=DIR`).
- On systems without a source provider, `pura run` cannot load programs until a provider is implemented there.
