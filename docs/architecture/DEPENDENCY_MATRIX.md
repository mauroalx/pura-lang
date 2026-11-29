# DEPENDENCY_MATRIX — Dependencies between RFCs and the critical path

> Distinguishes a **specification dependency** (needs another RFC's contract), an **implementation dependency**
> (build order), and an **optimization dependency** (only with evidence).
> Rule: **the full implementation of one RFC is not a prerequisite for implementing a safe subset of another**;
> mutual normative couplings are resolved by **coordinated review**, without circular approval blocking.

> **Editorial note — architectural reconciliation pending.** Two entries below are still being
> reconciled and should be read with that caveat; the historical rows are preserved unchanged:
> (a) the dependency direction between **RFC-0012 (reactive)** and the **Desktop SDK** — the ratified
> direction is that reactivity is **backend-independent** and is *consumed by* the Desktop SDK, not
> dependent on it; and (b) the **Alpha scope of RFC-0005**, which covers the **records / composite-type
> foundations** rather than the full object model. These relationships are tracked for architectural
> reconciliation before the affected features ship.

## Dependencies (current Draft: RFC-0001..0019)

| RFC | Specification dep. | Implementation dep. | Optimization (conditional) |
|-----|--------------------|---------------------|----------------------------|
| 0001 grammar | — | — | lossless CST |
| 0002 VM | 0001 | 0001 | NaN-boxing, computed goto, JIT/AOT |
| 0003 types | 0001 | 0001, 0002 (subset) | per-type specialization |
| 0004 memory | 0003, 0007 (identity) | 0002 | concurrent collector, deferred RC, zero-copy |
| 0005 objects | 0003 | 0002, 0003, 0004 | inline caching, devirtualization |
| 0006 concurrency | 0004 (coupled) | 0004, 0002 | M:N, work-stealing |
| 0007 modules | 0001, 0003 | 0002 | advanced cache |
| 0008 std.db | 0003, 0004, 0006, 0011 | 0010, 0011 | pool, optimizations |
| 0009 stdlib-arch | 0001–0004 | — | selective distribution |
| 0010 std.io (hub) | 0003, 0009, 0011 | 0004 | async, selective zero-copy |
| 0011 resources | 0004, 0006 | — | async cleanup, diagnostics |
| 0012 reactive | 0003,0004,0005,0006,0011 | Desktop SDK | batching, granular, async |
| 0013 errors | 0003 | 0001 | — |
| 0014 serialization | 0003,0010,0013 | 0010 | direct-to-VM parse, zero-copy |
| 0015 regex | 0003,0009,0010,0013 | — | pattern cache, literals |
| 0016 desktop-sdk | 0001,0005,0006,0011,0012 | GTK4 | visual editor, backends |
| 0017 distribution | 0002,0007,0008,0016 | the build pipeline | bit-for-bit reproducibility |
| 0018 packages | 0007,0017,0003,0005 | — (post-Beta) | remote resolver, registry, store |
| 0019 native integration | 0002,0003,0013 | 0002 | handles/async/limits (progressive) |

**Mutual normative couplings (coordinated review):** 0004↔0006 (memory×concurrency); 0004↔0011
(ownership×lifecycle); 0010↔0011 (streams×resources); 0003↔0004 (move/use-after-move); 0007↔0009 (CWD/global
state, I12).

## Critical path for the first milestone (first bytecode execution)

**Blocking:** `0001 → 0002 → 0003 (subset) → 0004 (basic local RC, no concurrent cycle collector, no
cross-worker)`. Sufficient for "add two numbers", variables, functions, control flow.

**NOT blocking the first milestone** (they come later, as safe subsets): std.io/stdlib (Alpha), objects (0005),
concurrency (0006), modules (0007), DB (0008), full resource-lifecycle (0011), FFI, Desktop SDK.

**Allowed safe subsets:** for the first milestone, subsets of 0003 (primitive types + local inference, without
generics/full gradual) and of 0004 (non-atomic local RC, without cycles/isolation) suffice. The full
implementation of those RFCs is **not** a prerequisite.

## Blocking by milestone

> Distinguish: specified requirement / approved decision / implementation started / partial / conformant /
> stable. Closing the documentation backlog **≠** completing implementation.

**First milestone (first bytecode execution):** blocked by **RFC-0001, 0002, 0003\* (primitive types + local
inference), 0004\* (non-atomic local RC)** + a subset of **0013** (runtime errors/diagnostics/Result/controlled
panic) + a **minimal subset of the internal native integration** (RFC-0019: native-function registration + arg/
return conversion + typed error — no handles/async/concurrency/public FFI).

**Alpha:** 0003 (gradual), 0004 (cycles/weak), 0005 (objects), 0007 (basic modules), 0009 (stdlib architecture),
0010 (synchronous std.io), 0013 (complete), 0011 (sync cleanup) + Alpha stdlib (collections/strings/math/env/CLI/
monotonic/logging).

**Beta:** 0006 (concurrency), 0008 (SQLite), 0012 (reactivity), 0014 (serialization), 0015 (regex), 0016 (Desktop
SDK), 0017 (distribution), 0011 (async cleanup), Beta stdlib (HTTP/TLS/basic DNS/URL/UUID/Decimal/dates-timezones/
CSPRNG/compression/app dirs), documentation, transparency, CI/CD.

**Progressive (do not block any gate in isolation):** JIT/AOT, M:N scheduler, advanced DNS, advanced crypto,
full i18n, persistent collections, arbitrary regex streaming, visual editor, multiple backends, bit-for-bit
reproducibility, extra formats.

**Artificial/circular dependencies:** none circular in **specification**. Potential circular **implementation**
0004↔0006 and 0011↔(0006/0008) resolved by the "safe subset" rule — it does not block approval. The
reactive→SDK edge was removed.

## Decisions needed BEFORE implementing the module system (RFC-0007)

**Decide now (preserve contracts):** (a) a **canonical module identity** that accommodates future **package**
identity (origin+namespace+version) — I17; (b) **`std` and official namespaces reserved** (no shadowing); (c) an
**import grammar independent of registry name syntax** (aliases via the manifest); (d) the minimal form of the
**`ResolvedDependencyGraph`** the module resolver consumes.

**Deferrable (post-Beta):** the resolver algorithm (PubGrub), `pura.lock`, store/cache, registry, runtime
coexistence of multiple versions, native extensions.

## Cryptography, hashing, and binary data

**Reuse-First candidates (future evaluation — NONE installed):** hashing `sha2`/`sha3`/`blake3` (RustCrypto); MAC
`hmac`; password `argon2`; AEAD `aes-gcm`/`chacha20poly1305` (RustCrypto) or `ring`; signatures
`ed25519-dalek`/`rsa`; KDF `hkdf`/`pbkdf2`; CSPRNG `getrandom`; PRNG `rand`; binary `bytes`; zeroization
`zeroize`; encoding `base64`/`hex`. Criteria: security/audit, maintenance, **Apache-2.0-compatible license**,
transitive deps, `unsafe`, cross-platform, substitutability. **Popularity is not enough. Do not expose internal
types in the public API. No custom cryptography.** Depends on RFC-0010 (binary/streams), RFC-0014 (encoding),
RFC-0004 (ownership/workers), RFC-0011 (cleanup), RFC-0013 (errors), RFC-0019 (native). **No specification
cycle.** Out of M0; does not block M0 homologation.

## Use

Review this matrix with each new batch of RFCs; feed the roadmap (milestones) and traceability. Maintained
alongside `INVARIANTS.md`.
