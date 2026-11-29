# RFC-0015 — Regular Expressions & Pattern Matching (std.regex)

- **Identifier:** RFC-0015
- **Status:** Draft
- **Date:** 2026-11-27
- **Related:** regex as an independent stdlib requirement; subordinate to **RFC-0009**
- **Prerequisites:** RFC-0003 (String/types), RFC-0009 (architecture), RFC-0013 (errors); interacts with
  RFC-0010 (io/ByteBuffer)
- **Invariants:** I6 (isolation), I7 (boundaries)

## Maintainer review (2026-11-27) — direction approved, Draft

- **(C)** The `regex` crate is confirmed (ADR-0019/Reuse First); no custom engine; **do not expose its types/
  errors/internal details**.
- **(C)** **UTF-8 byte offsets internally**; **public indices aligned with the String contract**
  (RFC-0003/0010). Evaluate a **`TextRange`/`MatchRange`** abstraction (extract a match + explicit unit
  conversion). Distinguish **bytes × Unicode scalars × graphemes** (do not confuse visual characters with
  bytes); **inclusive** start / **exclusive** end / bounds / slicing. Distinguish **Unicode text** regex from
  **binary** (Bytes/ByteBuffer).
- **(C)** An **official documented dialect** (the crate's safe capabilities); document diffs vs PCRE/Python/JS;
  **no lookahead/lookbehind/backreferences for Beta**; **do not** promise absolute ReDoS immunity; limits
  (pattern/compilation/memory/input/results/processing).
- **(C/EI)** Reuse of compiled patterns; a **bounded automatic cache** (by entries/memory, **per context**;
  eviction/concurrency/lifecycle; **no** unbounded global cache). Cache key = **pattern + flags + dialect +
  options**. Compiled patterns are **immutable**, shareable between workers **only** when RFC-0004 allows.
- **(C)** Optional/named groups, empty matches, overlap, substitutions, escapes, iterator progress;
  **lifetime** of matches/captures (no invalid reference to a destroyed string/buffer). Integrate std.string/io/
  fs **without** making I/O mandatory; line-by-line × arbitrary streaming (**no** guaranteed constant memory;
  streaming = progressive evolution, not a first-support requirement).
- **(OF)** Regex literals = future sugar; no opcodes without justification. Distinguish spec closure from Beta
  implementation completion; **does not block** the first milestone. **Status: Draft.**

## Summary

Official regular-expression support in **`std.regex`**, with compilable/reusable patterns, (named) groups,
substitution, split, incremental iteration, Unicode, and typed errors. Internal implementation via the `regex`
crate (not exposed).

## Goals (C/EI/OF)

- **(C)** Compilation/reuse of patterns; validation; **find first/all**; match test; **capture groups +
  named**; simple/multiple substitution; **split**; incremental iteration; flags; **Unicode**; typed errors for
  an invalid pattern.
- **(EI)** Internally via the **`regex` crate** (automata, **anti-ReDoS**); **do not** expose its types; **do
  not** implement a custom engine without justification. Reuse compiled patterns (avoid recompilation);
  formalize mutability/ownership/lifetime/cross-worker sharing/safety of compiled patterns.
- **(C)** Integration with `std.string`/`std.io`/`std.fs`/**ByteBuffer**; distinguish **Unicode text** from
  **binary**. Incremental stream processing (patterns crossing buffer boundaries) — **no** promise of arbitrary
  streaming with constant memory.

## Semantics (to formalize)

- **(C)** Match indices: **bytes × Unicode scalars × defined unit** (compatible with the String contract,
  RFC-0003/0010); **optional groups + null safety**; **empty** matches; iteration progress; **overlapping**
  matches; escapes; group refs in substitution; flags; **official dialect**. Document differences vs
  **PCRE/Python/JS**.
- **(X)** **No lookaround/backreferences for Beta** (incompatible with the linear guarantee).

## Security and performance

- **(C)** Algorithms **resistant to exponential backtracking/ReDoS** (the `regex` crate's advantage). Limits on
  pattern size/compilation/memory/results/processing. **Bounded cache** of compiled patterns (no unbounded
  retention). **No GIL.** Do **not** promise constant/linear complexity independent of the pattern.

## Non-goals / scope

- **(C)** Part of the official stdlib, **without** additional deps for the developer. **No** new opcodes/regex
  literals/VM changes without justification. **(OF)** Regex literals as future sugar. **Does not block the first
  bytecode execution.**

## Dependencies · tests · acceptance

RFC-0003/0009/0010/0013. Tests: conformance, Unicode, invalid patterns, groups, substitutions, empty matches,
large inputs, limits, **fuzzing**, concurrency, memory, benchmarks. Accepted when dialect/semantics/limits are
formalized. **Beta.**

## Open questions

1. The canonical index unit (bytes vs scalars) — align with String (RFC-0003/0010).
2. The exact official dialect (a subset of the `regex` crate).
3. The compiled-pattern cache policy.

## References

stdlib-coverage research (regex, Beta); the `regex` crate (candidate); RFC-0003/0009/0010/0013.
