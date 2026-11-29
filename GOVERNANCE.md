# Governance

This document describes how decisions are made in Pura-Lang today. It reflects the project's **current,
early reality** — a small maintainership — rather than an aspirational structure. It will evolve as the
community grows.

## Current structure

Pura-Lang is at an early stage with a **single maintainer/owner** who holds final authority over the
project's direction, architecture, and releases. The project is hosted under the maintainer's personal
GitHub account (`github.com/mauroalx/pura-lang`); it is **not** governed by a GitHub organization at this
stage (a move to an organization may happen later and is not required for an open-source project). There are
no other formal roles yet; there are **no committees or governance bodies that do not actually exist**.

- **Maintainer (owner):** final decision on architecture, RFC/ADR acceptance, releases, and publication.
- **Contributors:** anyone who submits issues, pull requests, or RFCs under the
  [Code of Conduct](CODE_OF_CONDUCT.md) and [Contributing guide](CONTRIBUTING.md).

Automated tools (including AI assistants) are **not** owners or maintainers and hold no authority; a
human is responsible for every change that is merged.

## Decision process

- **Language changes** follow the RFC process (see [CONTRIBUTING.md](CONTRIBUTING.md)): proposal →
  review → acceptance by the maintainer → implementation → validation. Acceptance is explicit; silence
  is not approval.
- **Non-feature architectural decisions** are recorded as ADRs.
- **Normative contracts** (grammar, semantics, bytecode format, stable diagnostic codes, invariants)
  change only with explicit maintainer approval, with rationale and impact recorded.

## Reviews and approvals

While the project has a single maintainer, the goal is still to preserve meaningful human review of
every change to `main`: protected branch, required checks, and human approval of pull requests. Where a
bootstrap exception is unavoidable (for example, the sole maintainer approving foundational changes),
it is explicitly documented, narrowly scoped, and temporary. An automated tool cannot approve its own
changes.

## Evolving governance

As the project gains active contributors, this document will be revised to add maintainer roles, a
review structure, and a path for contributors to take on responsibility. Changes to governance are
themselves subject to maintainer approval and will be recorded transparently.
