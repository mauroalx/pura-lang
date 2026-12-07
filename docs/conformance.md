# Conformance

> How Pura-Lang validates that its implementation matches its specification, and what that means at the
> current (Milestone 0) stage. Conformance evidence is distinct from maturity: passing conformance tests
> does **not** make a feature stable.

## Approach

The specification is validated by an **implementation-independent conformance suite** under
`conformance/`, plus unit and integration tests next to the code. The conformance fixtures assert
behavior from the outside (given source → expected diagnostics / expected result), so they can validate
any future implementation of the language, not just the current one.

- `conformance/sema/` — semantic analysis fixtures (OK / WARN / ERR) over the M0 subset.
- `conformance/parser/` — parser golden and negative fixtures.
- `conformance/pipeline/` and `conformance/runtime/` — end-to-end compilation and execution fixtures.
- `conformance/resources/` — cleanup (`defer`), resources (`using`) and the exit protocol, compiled and run against the
  conformance native catalog (test-only resource natives that print one line per effective operation).

Each fixture pairs a `.pr` program with an `.expected` result; diagnostics are checked by their stable
`category:code`, independent of message wording.

## Conformance levels

For each contract we distinguish:

- **Conformant** — the implemented behavior matches the specification for the M0 scope.
- **Partially conformant** — a bounded, documented gap exists (see [known-limitations.md](known-limitations.md)).
- **Approved limitation** — a gap explicitly accepted for the current scope (e.g. type-contract
  enforcement for *tampered* bytecode, KL-0013/KL-0014; see
  [architecture/security-model.md](architecture/security-model.md)).
- **Out of scope** — not part of the current milestone.

## Milestone 0 summary

The M0 core (lexer, parser, semantic analysis, bytecode model, encoder/decoder, verifier, constant
evaluation, lowering, source mapping, and the register VM) is validated as conformant for the M0 subset,
with the documented limitations above. Memory and operational safety are a **normative obligation** of the
M0 contract that must hold for all inputs, including malformed or tampered bytecode (MILESTONE_0 §7;
ADR-0023); M0 homologation assessed this obligation as **met** for the M0 scope and the tested/fuzzed input
classes. This is a normative, homologated, and tested guarantee — **not** a universal empirical proof of
defect absence for every possible input. Full type-contract enforcement for arbitrarily tampered bytecode is
**not** claimed and is a documented, approved limitation for the signatureless M0 format (ADR-0023;
[architecture/security-model.md](architecture/security-model.md)).

## Running the suite

```sh
cargo test --all          # unit + integration + conformance
cargo test --all --release
cargo fmt --all --check
cargo clippy --all-targets --all-features -- -D warnings
```

New language features require conformance fixtures as part of their acceptance criteria ("no
documentation, no done" applies to conformance too).
