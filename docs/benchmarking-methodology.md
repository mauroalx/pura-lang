# Benchmarking Methodology

> Pura-Lang's public, permanent policy for evaluating performance **with evidence, not marketing**. This
> document describes the **methodology**; no official comparative benchmark campaign has been run yet, and
> the current numbers below are **exploratory only**. Performance is an engineering property to be
> demonstrated, never assumed from the choice of implementation technology.

## Principles

Evidence over assumptions · correctness before performance · reproducibility before marketing · measure
before optimizing · equivalent workloads before comparison · publish unfavorable results too · no
cherry-picking · no fabricated measurements · no unsupported claims. Beating every other language in
every category is **not** a goal.

## Result dimensions (four orthogonal axes — never conflated)

A result is described by **four independent dimensions**, not a single label:

1. **Measurement class** (the only values): `EXPLORATORY` · `REGRESSION` · `EXPERIMENTAL` ·
   `OFFICIAL_COMPARATIVE`.
2. **Publication status:** `INTERNAL` · `PUBLISHED` · `CORRECTED` · `INVALIDATED`.
3. **Maturity stage:** M0 · Alpha · Beta · Release Candidate · Stable · Post-release.
4. **Comparison scope:** `NONE` · `SAME_BACKEND` · `RUNTIME_LEVEL` · `NATIVE_DOMINATED` · `ECOSYSTEM` ·
   `PRODUCT`.

Each result records one value per dimension, plus the commit, the environment, and the workload. "Official"
is not a separate class — it is measurement class `OFFICIAL_COMPARATIVE` with publication status
`PUBLISHED`; "monitoring" is `REGRESSION` tracked post-release; an intermediate comparison is any
measurement class with comparison scope ≠ `NONE`, labeled by maturity stage.

> On same-backend comparisons (e.g. several languages on GTK4): this **reduces** backend-related variation
> but does **not** fully isolate language/runtime cost — bindings, marshalling, object lifetime,
> allocation, and native-integration depth still differ and must be accounted for.

## Progressive scope by maturity

- **M0:** preserve the exploratory baseline (below).
- **Alpha:** language-core, compiler, VM, standard-library, and regression measurements.
- **Beta:** desktop, reactivity, concurrency, native integration, distribution, developer experience.
- **Release Candidate:** comprehensive official comparative campaigns.
- **Stable / post-release:** reproducible public results and continuous regression tracking.

Intermediate comparative measurements are allowed earlier, provided they are clearly labeled and not
presented as the official campaign.

## Fairness and measurement

Comparative workloads define inputs, expected outputs, correctness requirements, equivalent semantics,
error/resource behavior, measurement boundary, and dependency versions; they use idiomatic
implementations per language and never deliberately disadvantage a competitor. The measurement boundary
is always stated — compile / bytecode-gen / decode / verify / VM-init / VM-exec / end-to-end — and
**VM-exclusive time is never presented as whole-application time**. Work done by the VM is distinguished
from work delegated to native libraries. Statistics are driven by observed variability (median, spread,
appropriate percentiles with adequate samples); raw results are published; best-run-only reporting is not
used. The full environment (hardware, OS, toolchain, build flags, versions) is recorded.

## M0 exploratory baseline (indicative only — not a benchmark, not a guarantee)

**Measurement class:** `EXPLORATORY` · **comparison scope:** `NONE` · **maturity:** M0.
**Environment (provenance):** single machine — Intel Core i5-13500T (20 logical CPUs), ~14.8 GiB RAM,
Linux (x86-64), `rustc`/`cargo` 1.95.0, `release` profile; wall-clock timing, ~3 runs per scenario, no
warmup. These exist to give a starting method, **not** a target or a comparison. Exact per-run values vary
with host, cache state, and load.

| Observation | Value |
|---|---|
| Arithmetic loop (sum `0..10_000_000`) | ~486 ms |
| `fib(30)` (≈ 2.7M calls), end-to-end | ~270 ms |
| Startup (trivial program) | ~13–19 ms |
| Peak resident memory (`fib(30)`) | ~2.3 MiB |
| Release binary size | ~726 KiB |

**Interpretation rules:** these are exploratory observations, not official results. A **loop iteration is
not a bytecode instruction** (each iteration runs several instructions). Startup is host- and
cache-sensitive. No comparative or throughput claim is made.

## Optimization discipline

Optimizations require their own evidence: an identified bottleneck, a reproducible baseline, profiling
data, before/after measurements under comparable conditions, and regression tests. An optimization never
changes language semantics or invariants merely to improve numbers; correctness, safety, and
maintainability take precedence over benchmark results.
