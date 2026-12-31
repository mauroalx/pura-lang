# Pura-Lang fuzzing harness & campaign report

> **Development/build-time only.** This `fuzz/` crate is a **standalone workspace** (its own
> `[workspace]`), is a dependency of **no** production crate, and is **not** part of the production
> workspace — so the production `unsafe_code = "forbid"` lint does not apply here (the authorized,
> strictly-localized `unsafe` exception for the libFuzzer FFI shim). Production remains Rust **stable**,
> `forbid(unsafe)`, **zero external production dependencies**. Requires an isolated **nightly**
> toolchain. Dependency versions are **pinned** per the ratified inventory
>

## Targets (the M0 untrusted-input boundaries)

| Target | Entry point | Boundary |
|--------|-------------|----------|
| `lex` | `pura_lexer::lex(&str)` | tokenizer |
| `parse` | `pura_parser::parse_source` | parser (incl. the deep/degenerate class) |
| `decode` | `pura_bytecode::decode(&[u8])` | bytecode decoder (DecodeLimits) |
| `verify` | `decode` then `pura_bytecode::verify` (conformance catalog: standard natives, test resource natives and handle types) | bytecode verifier (VerifyLimits) |
| `exec` | `decode`, `verify` (conformance catalog), then `pura_vm::run` on the conformance host (with the kernels of `pura-std-kernels` injected, as the driver injects them) under tight `Limits` | execution of verified modules (VM limits, cleanup entries, handle table) |

Each target must **never** panic / hit UB / OOM / hang on arbitrary input — only produce a controlled
result (tokens/diagnostics, or a controlled `DecodeError`/`VerifyError`/`VmError`).

## Seeds (tracked in `seeds/`, used as the initial corpus)

Valid, invalid, truncated, deep, and structurally adversarial inputs, plus the **the deep/degenerate class
historical reproduction** (`seeds/parse/deep_blocks_bkl072.pr`, ~300 nested blocks) and deep
parentheses. Bytecode seeds include a valid 252-byte module, a truncated module, empty, zeros, and a
bad-magic/huge-counts blob. These tracked bytecode seeds predate format v4, so they stop at the version
check. The fuzzer's expanded working corpus (`corpus/`) is regenerable and git-ignored; `seeds/` is the
reproducible starting point.

### Bytecode corpus (generated, not stored)

The corpus was introduced with format v8; the `v8` in the manifest's name (`v8-corpus.sha256`) and in the seed name
prefixes is historical: the seeds are compiled in the current format (13). Seeds that reach decoding, verification and
execution are generated from public conformance programs
by the `fuzz_seeds` example (`crates/pura-cli/examples/fuzz_seeds/`), which compiles each program listed
in its `corpus.rs` with the production pipeline and writes `v8_<name>.bc`. The programs under
`seeds/exec_programs/` (loops over collections, failures inside loops, collection ownership, a step budget inside a
run, the compiled map match, a loop latch in a recursive call chain, the integer bit operations ending with a shift count
out of range, records with private fields printed, opaque values in the open type expressions of generic functions)
are compiled against the conformance catalog and
written as `x_<name>.bc`. Generation is deterministic,
so no binary seed is stored: `seeds/v8-corpus.sha256` is the manifest of the expected files. The seeds are compiled
bytecode, so their hashes change whenever code generation changes: regenerate the manifest with the commands below
in the same change. The
`fuzz_seed_corpus` integration test checks that the generation is deterministic, that the manifest lists
exactly the generated seeds, and that the corpus covers generic definitions, applied instances, open-type
tables, call type arguments, `ValueEq`/`ValueCmp`/`CompositeEq`, open constructions, plain function values
(`MakeFunc`), indirect calls (`CallIndirect`), closed function-type entries, closures (`MakeClosure`,
`GetCapture`, `LoadSelf`), cells and cell capture slots, generic closure bodies, function values with open type
arguments, verifier rejection and execution, and the v6 error and cleanup paths (`CleanupPushClosure`,
`CleanupPushDispose`, `CleanupRun` with and without context, `ErrAppend`, intrinsic definitions and handle leaves; the
programs under `conformance/resources/` are compiled against the conformance native catalog).

The same example also writes hand-constructed **malformed and boundary seeds** (`v8m_<family>.bc`), each with a
required outcome checked by `fuzz_seed_corpus`: an invalid function kind or capture-slot kind byte, a plain function
with captures, `MakeClosure` on a plain function, a direct `Call` of a closure body, `MakeFunc` of a closure body,
`GetCapture` outside a closure, cell misuse (a cell used as a value or placed in a value slot), a cell of function
type or of a closed instance with a function argument, an open entry in a non-generic function's type table, function-type confusion (`CallIndirect` on an `Int`, a
construction naming a function type), type expressions at exactly the node budget and one node over, a shared
closed function-type DAG at the depth limit, and the v7 calling convention (a read of a register invalidated by a
call's argument window is rejected with `ReadAfterCallWindow`; the call's result register in the window is valid).

It also writes hand-constructed **collection seeds** (`v8c_<name>.bc`; no source program produces collections yet),
each with a required outcome checked by `fuzz_seed_corpus` on the conformance catalog extended with the generic
collection natives (the catalog of the `verify` and `exec` targets): list, map and set construction, index reads and
writes, iteration in every mode, weak references, typed generic native calls, collection equality and printing; the
controlled refusals (`IndexOutOfBounds`, `KeyNotFound`, `CollectionModifiedDuringIteration`); and verifier and decoder
rejections (an element of the wrong type, hidden iteration state read by another instruction, a typed native call with
a wrong declared return, a truncated collection type).

```
# from the repository root
cargo run -p pura-cli --example fuzz_seeds -- fuzz/corpus/v8
(cd fuzz/corpus/v8 && sha256sum -c ../../seeds/v8-corpus.sha256)
# then pass fuzz/corpus/v8 as an extra corpus directory to decode, verify or exec
```

The `fuzz_seed_corpus` test also checks every generated seed against its manifest **digest** (and every retained
rejection seed against its manifest), with a test-only SHA-256 pinned by the FIPS 180-4 examples, so a lowering change
that alters seed bytes without regenerating the manifest fails the ordinary test run; the manual `sha256sum -c` above
remains available for the written files.

### `modules` seeds and the verification oracle

The `modules` target compiles whole programs and requires the compiler's output to verify, with exactly two
exceptions that the language assigns to the verifier rather than to the front end: more cleanup entries registered in
one frame than the verifier admits (`CleanupDepthExceeded`) and a generic instantiation that grows without bound
(`ExpandingInstantiation`). A program reaching either is accepted by analysis and lowering and refused before it runs,
so the target stops there without a finding; any other verifier error on compiler output is a finding. The
`seeds/modules/refusal_*.hex` seeds are the conformance programs that reach these two refusals, and
`limit_cleanup_depth_at_limit.hex` is the accepted side of the cleanup-depth boundary; the `fuzz_seed_corpus` test
checks that they equal those programs and that the verifier refuses them with exactly these errors.

### Format-v4, v5, v6 and v7 rejection seeds (stored)

The previous generated corpora are kept as hex text (`<seed>.bc.hex`), each with its original manifest over
the binary files: format v4 in `seeds/v4-rejection/` (`v4-corpus.sha256`), the format-v5 program seeds in
`seeds/v5-rejection/` (`v5-corpus.sha256`), the format-v6 program seeds in `seeds/v6-rejection/`
(`v6-corpus.sha256`) and the format-v7 program seeds in `seeds/v7-rejection/` (`v7-corpus.sha256`). The active
pipeline accepts only format v8 (no earlier module is reinterpreted), so these seeds
exercise the version check; the `fuzz_seed_corpus` test asserts that every one of them is rejected with
`UnsupportedVersion` carrying its exact found version.

```
mkdir -p fuzz/corpus/v4-rejection
for f in fuzz/seeds/v4-rejection/*.hex; do xxd -r -p "$f" > "fuzz/corpus/v4-rejection/$(basename "$f" .hex)"; done
(cd fuzz/corpus/v4-rejection && sha256sum -c ../../seeds/v4-rejection/v4-corpus.sha256)
# the same for v5 and v6: replace v4 with v5 or v6 in the three lines above
```

## Reproduction

The fuzzing toolchain is pinned in `fuzz/rust-toolchain.toml` to `nightly-2026-11-12`
(`rustc 1.102.0-nightly (3ef0c22cd 2026-11-11)`), validated with `cargo-fuzz 0.13.2`. Run the commands from the `fuzz/`
directory so that the pin applies; from the repository root, the stable production toolchain would be selected.

```
# one-time: the pinned nightly + pinned tool
rustup toolchain install nightly-2026-11-12 --profile minimal
cargo install cargo-fuzz --version 0.13.2 --locked

# build (pinned nightly + ASan + SanitizerCoverage)
cd fuzz
cargo fuzz build

# run a target (seed the corpus from seeds/ first, or pass seeds/ as an extra corpus dir)
cargo fuzz run <lex|parse|decode|verify|exec|modules> -- -max_total_time=20 -max_len=16384 -rss_limit_mb=2048
```

## Campaign — 2026-11-28 (initial, bounded)

### Environment

| Field | Value |
|-------|-------|
| CPU | 13th Gen Intel Core i5-13500T (20 logical) |
| OS / kernel | Linux 7.0.0-44-generic, x86_64 |
| Toolchain (fuzz) | nightly `rustc 1.102.0-nightly (3ef0c22cd 2026-11-11)` |
| Toolchain (production) | stable `rustc 1.95.0` (unchanged) |
| Tool | `cargo-fuzz 0.13.2` |
| Pinned deps | `libfuzzer-sys 0.4.13`, `arbitrary 1.5.0`, `cc 1.12.0` (resolved; match ratified inventory) |
| Sanitizer / coverage | AddressSanitizer + SanitizerCoverage (cargo-fuzz defaults) |
| Target config | `-max_len=16384`, `-rss_limit_mb=2048`, `-max_total_time=20` |
| Duration | ~21 s per target (initial bounded campaign) |

### Results

| Target | Executions | exec/s | Coverage (cov/ft) | Peak RSS | Crashes / hangs / OOM / leaks |
|--------|-----------:|-------:|-------------------|---------:|-------------------------------|
| `lex` | 969,267 | 46,155 | 348 / 1978 | 505 MB | **none** |
| `parse` | 108,523 | 5,167 | 1079 / 6179 | 469 MB | **none** |
| `decode` | 1,902,906 | 90,614 | 675 / 2262 | 507 MB | **none** |
| `verify` | 1,303,945 | 62,092 | 1317 / 3382 | 477 MB | **none** |

All targets exited `0` (`DONE`); **no crash/leak/timeout artifacts** were produced. Peak RSS stayed
~0.5 GB, far under the 2 GiB cap — including `parse`, which exercised the deep-nesting class
with bounded memory (no OOM, no regression of the deep-nesting class).

### Interpretation (honest scope)

These are **initial, bounded** campaigns (seconds, single machine). Per policy, execution count is **not**
sole evidence of quality, and **no universal absence of defects is claimed**. The result is: no crash,
hang, UB, OOM, or unbounded growth was observed at the four untrusted-input boundaries under this corpus
and budget. Longer campaigns, a larger corpus, and regression of any future finding (with a reproducible
test) are future continuous-fuzzing work. Any crash would be minimized (`cargo fuzz tmin`, from `fuzz/`), added as
a regression, and — if it required a normative/architectural change — escalated for an architectural decision.

## Campaign — 2026-12-05 (generic bytecode v4, bounded)

Environment as above (same machine, nightly toolchain, `cargo-fuzz 0.13.2`, ASan + SanitizerCoverage).
The three bytecode targets ran in parallel for 600 s each (2026-12-05T12:43:24Z–12:53:26Z) with
`-max_total_time=600 -max_len=16384 -rss_limit_mb=2048 -timeout=10`. Each corpus started from 14 untracked
format-v4 modules: the 11 generic runtime conformance programs that compile (positive fixtures, the
prohibited-growth module and the generic entry-point module) plus `eq_record`, `match_nested` and
`factorial`, compiled and encoded with `pura_bytecode::encode`. These are byte-identical to the corpus the
`fuzz_seeds` generator produces (same SHA-256 as `seeds/v4-corpus.sha256`).

| Target | Executions | exec/s | Coverage cov (start → end) | ft (end) | Peak RSS | Crashes / timeouts / OOM |
|--------|-----------:|-------:|----------------------------|---------:|---------:|--------------------------|
| `decode` | 18,062,884 | 30,054 | 765 → 1784 | 6472 | 545 MB | **none** |
| `verify` | 12,280,364 | 20,433 | 2959 → 4573 | 15698 | 556 MB | **none** |
| `exec` | 11,007,499 | 18,315 | 3824 → 5675 | 20560 | 518 MB | **none** |

All three runs exited `0` (`DONE`); the artifact directories contain no files. The same scope limits as
the initial campaign apply: this is a bounded single-machine campaign, not evidence of the absence of
defects. The `exec` target uses deliberately small runtime limits (a finite step budget of 20,000, call depth
64), so it explores many short executions rather than long-running ones.

## Campaign — 2026-12-05 (source targets, after the type-application depth guard)

Same environment and flags; `lex` and `parse` in parallel for 600 s each (2026-12-05T13:03:38Z–13:13:43Z), seeded from
`seeds/lex/` and `seeds/parse/` (the latter now includes generic declarations and a 300-level type application).

| Target | Executions | exec/s | Coverage cov (start → end) | ft (end) | Peak RSS | Crashes / timeouts / OOM |
|--------|-----------:|-------:|----------------------------|---------:|---------:|--------------------------|
| `lex` | 4,602,841 | 7,658 | 216 → 393 | 2369 | 534 MB | **none** |
| `parse` | 1,752,636 | 2,916 | 1029 → 2031 | 12672 | 577 MB | **none** |

Both runs exited `0`; the artifact directories contain no files. libFuzzer's adaptive input-length cap for `parse` had grown
to 3,368 bytes by the end, so generated inputs stayed well below `-max_len`; the deep cases are covered by the seed and by
the structural-robustness tests.

## Campaign — 2026-12-05 (targeted, after the instantiation-budget, depth-ceiling and comparison-accounting changes)

Same environment and flags; `decode`, `verify` and `exec` in parallel for 300 s each (2026-12-05T13:57:15Z–14:02:22Z),
each starting from a fresh corpus seeded only with the generated format-v4 corpus (`fuzz/corpus/v4`, verified against
`seeds/v4-corpus.sha256`). This run targets the changed paths (instance-table counting and the declared-size bound,
depth-configuration validation, comparison charging); it does not repeat the earlier campaigns.

| Target | Executions | exec/s | Coverage cov (start → end) | ft (end) | RSS (end) | Crashes / timeouts / OOM |
|--------|-----------:|-------:|----------------------------|---------:|----------:|--------------------------|
| `decode` | 10,965,646 | 36,430 | 792 → 1875 | 6642 | 564 MB | **none** |
| `verify` | 6,083,685 | 20,211 | 2996 → 4570 | 15183 | 506 MB | **none** |
| `exec` | 5,777,997 | 19,196 | 3878 → 5740 | 20355 | 508 MB | **none** |

All three runs exited `0`; the artifact directories contain no files. Bounded campaign; no claim of absence of defects.
