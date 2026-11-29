# ADR-0009 — Initial GUI toolkit: GTK4 (gtk-rs) + own abstraction

- **Status:** Accepted (directional) — 2026-11-27. **The GUI licensing research concluded favorably** (GTK
  LGPLv2.1 + gtk-rs MIT = cleaner licensing than Qt; distributing GTK as a substitutable shared library
  alongside the app **supports** LGPL compliance and fits ADR-0010 — it is **not, by itself, sufficient** for
  full LGPL compliance; see the distribution RFC). Unblocked. `Required before Alpha`.
- **Origin:** subsystems decision round, approved by the maintainer.

## Context

Research: `gtk-rs` is MIT, used by real apps, `!Send/!Sync` (helps thread affinity); GTK is LGPL and Qt is
LGPL/commercial (to confirm). The project foundation recommends GTK4 + an own abstraction.

## Decision

**GTK4 via `gtk-rs`** as the **first backend**, with an **own public API** (abstraction) independent of GTK's
internal types/objects.

## Conditions (approved — RFC scope)

1. **Conditional on the licensing and distribution validation** (the GUI licensing research).
2. A cross-platform public API **independent** of GTK; define **backend contracts, lifecycle, events, layouts,
   accessibility, HiDPI, styling, and thread affinity**.
3. Allow **platform-specific extensions** without compromising the common API.
4. **Do not** build a custom graphics engine; **do not** require multiple backends for Beta.

## Dependencies

The Desktop SDK, ADR-0004 (UI marshalling/thread affinity), distribution (C deps, ADR-0010). **Requires the
desktop-SDK RFC.**
