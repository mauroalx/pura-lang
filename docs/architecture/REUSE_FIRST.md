# REUSE_FIRST — Policy for reusing mature implementations

> A cross-cutting engineering policy, formalized in **ADR-0019**. No dependency is installed and no
> implementation is started without authorization.

## 1. Principle

Prioritize **reuse** of mature, secure, efficient, properly-licensed implementations (the Rust ecosystem /
compatible native libraries). **Do not reinvent** consolidated solutions. Concentrate engineering on Pura-Lang's
**differentiators**, not on reimplementing consolidated algorithms/protocols/formats.

## 2. Mandatory research before implementing

For any stdlib subsystem/algorithm/protocol/feature: (1) check the **Rust std**; (2) research **mature crates**;
(3) evaluate consolidated **native libraries**; (4) compare for **fit with Pura-Lang's contracts**;
(5) **technically justify** any in-house implementation. **Do not** start from scratch just because it is
possible.

## 3. Candidates (no automatic approval)

regex · serde_json · toml · csv · quick-xml · rusqlite · reqwest/hyper · **rustls** · uuid · rust_decimal ·
chrono/time · chrono-tz · unicode-segmentation/normalization · base64 · hex · url/percent-encoding · flate2/zip ·
getrandom · RustCrypto/ring · tempfile · tracing/log · std::fs · std::io/bytes · std::thread/crossbeam · tokio
(where appropriate) · gtk4/gtk-rs. *(A list ≠ dependency approval nor an obligation to use them all.)*

## 4. Selection criteria

Maturity; active maintenance; security history; **licensing (Apache-2.0-compatible, ADR-0012)**; transitive
deps; `unsafe` use; performance; memory; **artifact size**; cross-platform; thread safety; predictability; docs;
test coverage; **RFC compatibility**; **ease of substitution**. **Popularity alone is not enough.**

## 5. Encapsulation (reinforces RFC-0009)

External libraries = **internal details**. The public API has its own contracts, **independent of the crates**.
**Do not expose** Rust types / crate structures / dependency errors / native handles without abstraction /
allocation details / external-runtime contracts. Adapters where needed, without unnecessary layers. **Swapping a
dependency ≠ changing the public API** when the contracts can be preserved.

## 6. Native-integration infrastructure for the VM (→ RFC)

Evaluate a **reusable internal infrastructure** for integrating native features into the VM: native-function
registration; argument/return conversion and validation; **typed errors**; ownership/lifetime; **handles**;
**deterministic cleanup (I11)**; context isolation/affinity; cancellation; sync/async; **panic containment**;
resource limits. Avoid each module creating its own incompatible mechanisms. **Distinguish internal native
bindings from the future public FFI** — the stdlib does **not** depend on the public FFI being ready.

## 7. When to implement from scratch (with an ADR + evidence)

No suitable alternative; the alternative violates fundamental contracts; a security/license incompatibility; a
benchmark shows a relevant bottleneck; a dependency brings disproportionate complexity; the feature is a Pura-Lang
**differentiator**. **Personal preference / a desire for control are not enough.**

## 8. Security and governance

Integrate dependency selection into the supply chain/CI: an inventory of direct+transitive deps, versions,
licenses, justifications; evaluate updates/CVEs/API changes/abandonment. **Do not copy** third-party code without
a license/attribution; **do not** fork without need.

## 9. Integrated stdlib

Internal reuse does **not** transfer complexity to the developer. Official modules are available **without manual
installation** of crates (distribution contracts, RFC-0017). The developer consumes `std.regex`/`std.json`/
`std.db`/… **without** knowing the internal implementation.

## 10. Current application and RFC status

- **RFC-0015:** applied — the `regex` crate, no custom engine, public contracts + limitations.
- **Current consistency:** RFC-0009 (encapsulation), 0008 (rusqlite), 0014 (serde & co), 0010 (std::io), 0015
  (regex) **already** follow Reuse First.
- **Second review:** go through each module RFC ensuring a section on **candidate + criteria + encapsulation +
  ease of substitution**.
