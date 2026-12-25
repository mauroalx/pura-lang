# Contributing to Pura-Lang

Thank you for your interest. Pura-Lang is in an early, **specification-driven** phase, so the
contribution process emphasizes design review before implementation. Please read this document and
the [Code of Conduct](CODE_OF_CONDUCT.md) and [Governance](GOVERNANCE.md) before contributing.

## Project phase

The language is in its Alpha stage and EXPERIMENTAL. The core language — composite types, generics,
functions and closures, error handling, and modules — is implemented as an experimental subset; collections, the
standard library, the Desktop SDK and concurrency are **specified but not implemented**. See the
[feature matrix](docs/feature-matrix.md) for each feature and [docs/MILESTONES.md](docs/MILESTONES.md) for what the
milestone identifiers mean. Expect the public surface to change.

## What changes need an RFC

**Any change to the language itself requires an approved RFC before implementation**: syntax or
grammar, semantics, the type system, the bytecode format, diagnostics behavior, memory/concurrency
model, module system, or public standard-library APIs. Architectural decisions that are not public
language features are recorded as ADRs. RFCs live in [`docs/rfcs/`](docs/rfcs/) (template:
`docs/rfcs/TEMPLATE.md`); ADRs in [`docs/adr/`](docs/adr/).

Changes that do **not** need an RFC: ordinary bug fixes, tests, documentation, refactors, and tooling
that preserve existing behavior and contracts.

**Acceptance of an RFC is not the same as implementation**, and an accepted subset of an RFC does not
promote the whole RFC. Please preserve these distinctions in any documentation you write.

## Getting started

1. Install a recent stable Rust toolchain (see `rust-toolchain.toml`).
2. Build and run the validation suite (the canonical set is in [AGENTS.md](AGENTS.md) §5):
   ```sh
   cargo build --release -p pura-cli
   cargo fmt --all -- --check
   cargo check --workspace --locked
   cargo clippy --workspace --all-targets --locked -- -D warnings
   cargo test --workspace --locked
   cargo test --workspace --locked --release
   ```
3. Read the [Internals](docs/internals/) docs to locate the relevant subsystem.

## Engineering requirements

- **English first.** All code (comments, identifiers, docs), commit messages, and public
  documentation use American English. Do **not** translate legitimate Unicode/multilingual **test
  fixtures** — they are test data.
- **Safety.** `unsafe` code is forbidden in the production crates (`unsafe_code = "forbid"`). The only
  exception is the standalone, development-only fuzzing infrastructure, which is not part of the
  distributed product (see [docs/architecture/security-model.md](docs/architecture/security-model.md)).
- **Tests.** Every behavioral change needs proportional tests; every fixed bug gets a regression test
  where applicable. The lexer, parser, and runtime must handle invalid and adversarial input with
  controlled diagnostics. There is an implementation-independent conformance suite under
  `conformance/`.
- **No documentation, no done.** A public feature is not complete until its documentation is.
- **Honesty.** Never present planned work as implemented, a partial implementation as conformant, or a
  performance hypothesis as a proven result.

## Extending the VM

The interpreter's hot loop and its native boundary have a fixed structure; please keep to it. Background:
[docs/internals/vm-runtime.md](docs/internals/vm-runtime.md) and
[docs/architecture/INVARIANTS.md](docs/architecture/INVARIANTS.md). A new bytecode opcode is a format change and needs
an RFC; what follows concerns the VM's per-run forms of existing instructions and the native catalog.

- **A simple instruction** (scalar, register-only work) gets a 16-byte `CInstr` form (the size is asserted), a
  lowering in `compact::lower_fast`, a classification in `compact::leaves_simple_loop` (exhaustive, so it does not
  compile until classified), and an arm in `run_window`. An arm charges (`charge!`), reads (errors through `ok!`),
  computes and writes exactly as the general dispatch does, advances `pc`, and **ends with `ins = &code[pc];`** after
  all of its effects. An arm that hands the instruction to the driver ends with `leave!(…)`, never with a fetch; errors
  leave through `ok!`, and a backward jump keeps its integrity check point.
- **Collection and other non-scalar operations** do **not** get new arms in `run_window`. Add them as an operation of
  an extension family (`crates/pura-vm/src/ext.rs`): one out-of-line function and one row of the operation table,
  calling the operation's single implementation (the one the general dispatch runs), plus its case in `ext::lower`.
  The operation must be exactly the one the general dispatch would run: same step charges, errors and pc, ownership
  and integrity check. Anything `ext::lower` does not recognize stays general.
- **A native** is one row in `crates/pura-natives/src/lib.rs` plus one binding line in `implementation`
  (`crates/pura-vm/src/native.rs`). Classify it `Leaf` only if it runs to completion and never runs program code,
  touches frames, suspends or re-enters the VM; write a leaf against `LeafCtx` and register it **only** through
  `leaf!`. Any other native is `Unclassified` and bound as a plain function. The catalog snapshot test pins every
  native index, so update the snapshot deliberately, never to silence a failure.
- **Every new path needs discriminating tests**: besides the correct result, a test must show which path ran (the
  test-only counters, such as the extension tier's per-family and per-slot counts, the lent-call count, and the
  general-dispatch entry count, and the seam that forces everything through the general dispatch), compare the two
  tiers on the same program (output, exact step budget and the refusal one step below, errors), and fail on a
  mutant of the new path for the intended reason.

## Branches, commits, and pull requests

- Trunk-based development; the default branch is `main`. Use `type/<short-description>` branch names.
- **Conventional Commits** (`feat`, `fix`, `perf`, `docs`, `test`, `refactor`, `build`, `ci`,
  `chore`, `style`, `revert`), with crate-based scopes where helpful.
- A pull request should state the problem, the solution, its scope and impact, the tests, the
  documentation updates, and any known limitations.
- Keep changes within their stated scope; interrupt and ask when a change would require altering an
  approved contract, invariant, or the bytecode format.

## AI-assisted contributions

AI-assisted contributions are permitted, under **proportionate transparency**:

- The **human contributor is fully responsible** for the correctness, licensing, quality, and
  provenance of what they submit — exactly as for any other contribution, regardless of the tools used.
- **Disclosure of trivial AI assistance is not required.**
- **Material AI involvement must be disclosed** when it is relevant to technical review, correctness or
  security, licensing or provenance, authorship or attribution, maintainability, or the contributor's
  ability to explain the change.
- Do not submit generated code or documentation the responsible human has not reviewed, and do not
  claim that an automated tool independently approved a contribution.
- Automated tools are not maintainers and cannot approve changes.

Repository-wide guidance for AI coding agents is maintained in `AGENTS.md`; this section and `AGENTS.md`
are kept consistent (single policy, no duplication).

> _Editorial note (not part of the policy): the exact transparency policy is a pending maintainer
> decision; this text records the recommended proportionate approach for approval._

## Licensing and authorship

By contributing, you agree that your contributions are licensed under the project's
[Apache-2.0](LICENSE) license. Preserve third-party attributions and license notices; do not add
third-party code without a compatible license and verified origin.
