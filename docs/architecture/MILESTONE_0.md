# MILESTONE_0 — Normative specification of the minimal core

> **Single normative source for M0** (consolidates the granular approval of 2026-11-27 and the
> cross-cutting items T-A..T-T). In case of conflict with an RFC review block, **this document
> prevails** for the M0 scope. **Zero Code:** nothing is implemented; definitive authorization
> to begin coding / install dependencies occurs only after the maintainer confirms the final
> summary.
>
> **Classification:** **[C]** mandatory contract · **[EI]** initial strategy ·
> **[H]** hypothesis to validate · **[OF]** future optimization · **[X]** out of scope.

## 0. Objective and granular approval

Minimal executable core: `main()`, `let/var/const`, functions, `if/while`, arithmetic,
`print`, error→diagnostic. **Approval of M0 does NOT fully approve RFCs 0001–0004/0013/0019** —
only the subsets specified here; the remainder stays **Draft**.

**[X] Out of M0 scope:** objects, modules, concurrency, reactivity, SQLite, GUI, regex,
serialization, package manager, public FFI, advanced optimizations, `Dynamic`, generics,
full flow typing.

## 1. Entry point (T-A) · [C]

- **Exactly one `fn main()`**, no arguments, returning `Unit` initially. Diagnostic for a
  missing/duplicate `main` or an incompatible signature.
- Top level: **only** function declarations and authorized constants; **no** executable
  statements at the top level.
- Normal termination → **exit code 0**; compilation/validation/execution failure → **≠ 0**.
- **[OF]** CLI args, program-set exit code, desktop lifecycle, script mode.

## 2. Types (T-C/T-D/T-I) · [C]

- `Int` = **i64** (signed); `Float` = **IEEE 754 binary64**; `Bool`; `String` = **valid,
  immutable UTF-8**; **`Unit`** = semantic absence of a return value, **distinct from `nil`**
  (nil does not exist in M0).
- **[C]** Semantic width ≠ physical size of the tagged union (see bytecode). String equality
  by **exact content** (no Unicode normalization). Omitting the return annotation = the
  function returns `Unit`.
- **[OF]** Decimal (financial); multiple int/float widths; `Dynamic`/generics.

## 3. Numeric semantics (T-B/T-E/T-M) · [C]

- **Checked overflow by default** → **controlled Pura-Lang panic** (identical in debug and
  release; uses Rust's `checked_*` — Reuse First). Covers add/sub/mul/**negation**/div/remainder
  and **constant folding**. Treat `Int.MIN / -1` as a controlled overflow.
- **Integer division:** returns `Int`, truncation toward zero; **div/0 → controlled panic**;
  signed remainder is formalized. **Float division:** IEEE 754 (÷0 → ±Inf/NaN); negative zero
  and comparisons with NaN are formalized.
- **No implicit truthiness**; `if/while` require `Bool`. **No silent coercion** between
  String/Bool/numeric types; **Int↔Float only via explicit conversion**.
- **Constant folding = runtime** (same result and same error category). **[OF]** explicit
  `checked_div`/`wrapping_*` returning `Result`/equivalent.

## 4. Operators, order, and short-circuit (T-K) · [C]

- Complete table of operator **precedence/associativity** for M0 (arithmetic, comparison,
  logical). **Deterministic left→right evaluation order**; **mandatory short-circuit** of
  `&&`/`||`.

## 5. Variables, scopes, functions (T-J/T-L) · [C]

- `let` (immutable) · `var` (mutable) · `const` (**evaluated at compile time**, restricted to
  **supported constant expressions**, **without** executing arbitrary functions).
- **Lexical scopes**; **shadowing/redeclaration** rules; **mandatory initialization before
  use** (no access to uninitialized values; **nil does not represent uninitialized**).
- Functions: declaration, parameters, **explicit return**, calls, **recursion**, **reference
  to a function declared later**; **mandatory return** in value-returning functions;
  **unreachable** code is diagnosed.
- **Severity of unreachable code (D2 ratified 2026-11-27):** merely unreachable code is a
  **non-blocking warning** (`semantic:E0019`) — it does **not** prevent compilation and does
  **not** trigger `has_errors()`. However, unreachable code **remains subject** to semantic
  rules: type errors, invalid references, and other violations **remain errors**, regardless of
  reachability. **[C]** Warnings do not block later phases (no *warnings-as-errors* in M0). The
  diagnostic identity (`E0019`) is stable; severity is an axis separate from the code (a given
  code is not bound to a single severity).

## 6. Grammar (T-A/T-S) · [EI strategy / C contract]

- **[C]** **Normative EBNF** for the M0 constructs only (to be presented and versioned).
- **[EI]** **Recursive descent + Pratt parser**. **[C]** `;` is **optional** with
  **deterministic** termination rules (no ASI-style JS ambiguity). Supported
  comments/escapes/literals/identifiers are defined. **Preserve source spans** (explicit unit,
  bytes).
- **[C]** Constructs outside M0 → **diagnostic**, never a silent partial implementation.
- **[EI] ASCII identifiers in M0.1 (explicitly authorized):** `( "_" | ASCII letter )
  { "_" | ASCII letter/digit }`. Unicode in **strings and comments** is allowed. This is an
  **authorized subset** of RFC-0001 (which anticipates Unicode identifiers as an evolution),
  **not a divergence**: Unicode identifiers arrive in a later stage, recorded as a known
  limitation (transparency framework). Source: also ADR-0021 and the `pura-lexer` document.

## 7. Bytecode, frames, validation (T-F/T-N) · [C]

- **Register-based** VM; registers **relative to the frame**; **tagged union** of values;
  primitives inline where possible. **[EI]** dispatch via `match` (stable/safe Rust; **no**
  unsafe/computed-goto/NaN-boxing/JIT).
- **Versioned header:** magic + **format version** + encoding + **endianness** + section
  limits. Distinguish **language version × edition × compiler version × bytecode format
  version**.
- **Minimal opcode set** + operands; **constant pool** + lifetime; **calling convention**
  (args/returns/frames); **register MOVE ≠ ownership transfer**; **source mapping**
  instruction→source. **Leave room for closures/upvalues** (future).
- **The validator rejects:** unknown opcode, truncated instruction, invalid operand,
  out-of-bounds index, invalid jump, uninitialized register, incompatible arity, invalid flow,
  incompatible version. **Incompatible types** are rejected by the verifier where possible,
  otherwise detected safely at runtime.
- **[C]** Invalid bytecode **never** causes invalid memory access, an uncontrolled Rust
  `panic!`, or arbitrary execution. **Do not serialize** Rust structs/enums as the format.
  **[X]** persistent cache, specialization, 2nd VM.
- **Normative clarification (ADR-0023, 2026-11-28 — added during M0 homologation, not present in
  the original text):** the phrase *"incompatible types … detected safely at runtime"* adopts the
  **point-of-use model** of format v1 (no signatures). Mandatory guarantees: memory safety,
  operational safety, structural rejection, definite initialization, tag checking on **typed**
  operations, and resource limits. **Full, use-independent** conformance of the type contract for
  **arbitrarily tampered** modules is **not** guaranteed in v1 (KL-0013/KL-0014; the format-strengthening
  path is a tracked future work item requiring mandatory re-evaluation before any public loading of external
  bytecode). The text of
  the type contract in this subsection is unchanged; the complete normative clarification lives
  **only** in `docs/adr/0023-m0-bytecode-type-contract-clarification.md` (source not duplicated).

## 8. Memory / RC (RFC-0004 subset) · [C/EI]

- **[EI]** **Non-atomic local RC** for the heap (String) — evaluate **`std::rc::Rc` / `Rc<str>`**
  before any in-house infrastructure. Primitives/Bool/Unit **without** allocation/RC where
  possible.
- **[C]** Formalize internal ownership, reference copy (increment), register overwrite,
  **release on all paths** (including error/controlled panic), constant lifetime, return
  between functions. **OOM → controlled failure** (no promise of universal recovery). Physical
  representation **encapsulated**.
- **[X]** cycle collector, weak refs, atomic RC, shared heap, workers, graphs, deferred RC.
  **[C]** M0 does **not** introduce types capable of forming cycles.

## 9. Native integration (RFC-0019 subset, T-P) · [C/EI]

- **[C]** **Generic internal** VM↔Rust infrastructure reusable by the future stdlib — **not**
  one opcode per function. **[EI]** evaluate a **generic native-call instruction**.
- Formalize: native-function registration, identity/signature, **arity**, parameter/return
  types, argument validation, **explicit conversion** of values, ownership/lifetime at the call,
  returning an owned value, **`Unit` return**, **typed errors at the boundary**, unexpected
  failure of the native impl (contained), minimum limits on args/resources.
- **[C]** **Do not** persist Rust pointers/addresses in the bytecode; references to natives are
  resolved/validated at runtime (without depending on registration order).
- **`print`** via this infrastructure (no special handling in the compiler/VM): signature,
  formatting of the supported types, **newline**, destination **stdout**, write failure. **[EI]**
  **injectable output** for deterministic tests (**without** a full std.io). **[X]** handles,
  async, complex callbacks, plugins, public ABI, third-party FFI.

### 9.1. Normative contract of `print` (D1 ratified 2026-11-27) · [C]

- **Signature:** `print(...)` is **variadic** — **zero or more** arguments. Printable types in
  M0: **`Int`, `Float`, `Bool`, `String`**. Returns **`Unit`**. (This does **not** introduce
  user-defined variadic functions — it is a capability exclusive to natives in the catalog.)
- **Output semantics:** arguments **separated by one space** (`" "`); a **newline** (`\n`) at
  the end; **`print()`** (no args) produces **one empty line** (just the newline). Destination
  **stdout**.
- **Argument evaluation order** is **left→right** (consistent with §4).
- **Deterministic, locale-independent formatting.** Canonical representations:
  - `Bool` → `true` / `false`. `String` → **exact UTF-8 content** (no quotes, no escapes).
  - `Int` → signed decimal.
  - `Float` → shortest round-trippable decimal; special cases: **`NaN` → `NaN`**,
    **`+∞` → `inf`**, **`-∞` → `-inf`**, **negative zero `-0.0` → `-0`** (distinct from `0`).
    No thousands separators; decimal point `.`.
- **Write failure** handled per the **errors (§10)** and **native integration** contracts
  (typed error at the boundary; not an uncontrolled Rust `panic!`).
- **Rationale:** `print` is the 1st entry of the **native-signature catalog** (`NativeSig`),
  consumed by the semantic analyzer and, in M0.4, fed by the **VM's native registry** (identity
  + signature shared across frontend/compiler/runtime). **No** advanced formatting
  infrastructure and **no** opcodes exclusive to `print`.
- **Reservation of native names (approved initial policy):** in M0's **global namespace**,
  native-function names are **reserved** — an `fn`/`const` with such a name → diagnostic
  (`semantic:E0022`). **Collision/shadowing resolution:** a **local** binding (param/`let`/
  `var`/`const`) may use the name, but then **calling it** resolves to the local value and is a
  **"not a function" error** (`semantic:E0007`), never silently falling back to the native. The
  **definitive namespace/module architecture** (I17) is **not** anticipated here.

## 10. Errors (RFC-0013 subset, T-Q) · [C]

- **Distinguish 7 planes:** (1) internal Rust compiler/runtime error; (2) compilation
  diagnostic; (3) bytecode validation error; (4) **Pura execution error**; (5) **public
  language Result**; (6) **Pura panic** = **controlled VM failure** (not necessarily a Rust
  `panic!`); (7) unexpected panic from the Rust impl (contained).
- **[C]** Rust's `Result` is used **internally** and **not** confused with the public API. M0
  errors are **structured** (category, code, message, **location**, minimal context). Formalize
  propagation, **frame release**, termination, and the CLI **exit code**. **Do not** use Rust
  `panic!` as a normal mechanism. **Errors are not silently discarded.**
- **Public Result — DEFERRED:** in M0, arithmetic errors (overflow/div0) are a **controlled
  panic**, so a **public `Result` is NOT an M0 requirement** (avoiding artificial generics). It
  is left as an **immediate evolution (M0.5)**; if exposed, specify the minimal subset
  (construction/inspection/propagation) without general generics.

## 11. Limits and state (T-O/T-T) · [C]

- Limits: **syntactic depth**, **frames/recursion** (stack-overflow protected), registers,
  bytecode size, allocations. **[X]** full sandbox/universal timeout.
- **VM state after a controlled error** is defined; **release of values on all** supported exit
  paths. **Equivalent debug/release semantics** and between **constant folding and execution**.

## 12. Identity and separation (T-R/T-S) · [C]

- **[C]** Internal identity of **symbols and types** prepared for a future **package+module+
  declaration** identity (I17) — **without** implementing modules/PM.
- **[C]** Separation frontend → sema → bytecode → VM → native → CLI; **no circular
  dependencies** between crates.

## 13. M0 acceptance criteria (+ conformance T-H)

1. `2+2` → `4`. 2. `let`/`var` with inference; `var` reassigns, `let` does not. 3. function with
args/return + recursion + forward ref. 4. correct `if`/`while`; non-Bool condition rejected.
5. `print` via native infrastructure (stdout, newline). 6. overflow/div0 → **controlled panic** +
diagnostic (never UB). 7. invalid bytecode **rejected** by the validator. 8. missing/duplicate
`main` diagnosed. 9. **identical debug/release** behavior.

**Conformance harness (implementation-independent):** `.pr` fixtures + golden + negative cases +
invalid-bytecode fixtures. Each case: **id + RFC/contract + expected result + diagnostic
category**. Verify stdout/stderr/exit code/returned value/rejection of invalid input/debug-release
equivalence. **Do not** depend on the full message text (semantic categories, not strings). **[X]**
public `std.test`/advanced CI.

## 14. Incremental roadmap

M0.1 lexer/parser/AST → M0.2 sema/inference → M0.3 bytecode+validator → M0.4 VM+RC+native+errors.
Each stage (objective/scope/non-goals/deliverables/tests/acceptance/risks/exit) is detailed in the
internal milestone-exit audit. Each stage closes with green tests + docs + checkpoint.

## 15. Rust workspace (no files created)

`pura-lexer · pura-parser · pura-ast · pura-sema · pura-bytecode · pura-vm · pura-native ·
pura-diagnostics · pura-cli` + `conformance/`. Detailed in the internal milestone-exit audit.

## 16. Candidate dependencies (Reuse First / ADR-0019 — none approved here)

| Use | Candidate | Rationale | Status |
|-----|-----------|-----------|--------|
| Heap/String RC | `std::rc::Rc`/`Rc<str>` (std) | no external dep | preferred |
| Checked arithmetic | `std` (`checked_*`) | no external dep | preferred |
| Lexer (optional) | `logos` | performance/ergonomics — **evaluate** | to evaluate |
| CLI args (optional) | `std::env` or `pico-args`/`clap` | simple runner; **evaluate need** | to evaluate |
| Diagnostics (optional) | in-house format (no crate) | control/encapsulation | preferred |

Formal evaluation (security/Apache-2.0 license/maintenance/deps/size) **before** any `cargo add`,
with authorization.

## 17. Development governance

Checkpoints (state/session) per stage/failure/scope/commit; **human gate** per RFC and at the end
of each stage; conformance in CI; living traceability/feature-matrix/known-limitations. Do not
treat "it compiles" = "it is correct" nor "tests pass" = "it is safe". No convenience `unsafe`, no
silent fallback, no disabling tests. Git per the maintainer's policy.
