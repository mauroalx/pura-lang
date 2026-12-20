# Security Policy

> This document covers **how to report a vulnerability** and **which versions are supported**. The
> technical security model — threat assumptions, trust boundaries, guarantees and current limitations —
> is a separate document: [docs/architecture/security-model.md](docs/architecture/security-model.md).

## Project maturity

Pura-Lang is **EXPERIMENTAL** (Alpha stage). It is not intended for production use, and the runtime is
**not** a sandbox for executing untrusted code. Please read the
[security model](docs/architecture/security-model.md) before relying on any security property.

## Supported versions

During the experimental phase, only the **latest published commit on the default branch** receives
security attention. There are no released stable versions yet, and therefore no long-term support
branches. This section will be updated when versioned releases begin (see [roadmap](docs/roadmap.md)).

## Reporting a vulnerability

Please report suspected vulnerabilities **privately**, not through public issues or pull requests.

- Use **GitHub's private vulnerability reporting** ("Report a vulnerability" / Security Advisories) on
  this repository, where available.

Please include, where possible: a description of the issue and its impact, the affected component and
version/commit, and minimal steps or a proof of concept to reproduce it. Do not include third-party
personal data.

## What to expect

We will acknowledge legitimate reports and work on a fix according to severity and available
maintainer capacity. As an early-stage, volunteer-maintained project we **cannot commit to specific
response or remediation timelines**; we will communicate honestly about status. Please practice
**coordinated disclosure**: give us reasonable time to address the issue before any public disclosure,
and do not exploit it beyond what is necessary to demonstrate the problem.

## Scope

In scope: memory-safety defects, uncontrolled process termination on malformed input, resource-limit
bypasses, and defects in the compiler/verifier/VM that violate the documented
[security model](docs/architecture/security-model.md). Out of scope (by design, for now): escaping a
sandbox the language **does not claim to provide**, and running untrusted third-party programs safely —
Pura-Lang programs are treated as **trusted, locally-run applications**.
