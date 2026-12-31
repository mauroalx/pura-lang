//! Semantic analysis for the Milestone 0 subset of Pura-Lang.
//!
//! Scope (MILESTONE_0 §1/§2/§3/§5/§10/§12/§13): name & scope resolution and **local type
//! inference** over the parser's AST. This is the second frontend phase (M0.2), after
//! lexing/parsing (M0.1) and before bytecode (M0.3).
//!
//! Contracts implemented here:
//! - **Entry point (§1):** exactly one `fn main()`, no parameters, returns `Unit`.
//! - **Types (§2):** `Int`/`Float`/`Bool`/`String`/`Unit`; an omitted return annotation means
//!   the function returns `Unit`.
//! - **No implicit coercion (§3):** `if`/`while` conditions must be `Bool`; there is no
//!   truthiness and no silent `Int`/`Float`/`String`/`Bool` conversion (`Int`↔`Float` only by
//!   explicit conversion, which the M0 subset does not yet provide).
//! - **Variables/scopes/functions (§5):** `let` (immutable), `var` (mutable), `const`
//!   (compile-time constant expression). Lexical scopes; initialization before use (a name is
//!   visible only after its declaration); **forward references to functions**; mandatory
//!   `return` on value-returning functions; unreachable code is diagnosed.
//! - **Structured diagnostics (§10):** category `semantic` + stable code + message + span.
//!   Codes are stable (`E0001`..`E0021`); the conformance suite compares `semantic:code`.
//!
//! Diagnostic codes are documented at [`codes`]. This phase evaluates nothing: constant
//! folding and overflow checking belong to the bytecode/VM phases (M0.3/M0.4).

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use pura_ast::{
    BinOp, Block, ConstDecl, ElseBranch, Expr, FuncDecl, Ident, Item, MatchArm, MatchBody, NodeId,
    Pattern, Program, Stmt, UnOp,
};
use pura_diagnostics::{Category, Diagnostic, Diagnostics, DEFAULT_DIAGNOSTIC_BUDGET};
use pura_natives::{Bound, Caps, Catalog, HandleType, Leaf, Native, Shape, ValueType};
use pura_span::{SourceFile, Span};

/// Alpha identity foundations (A1.0-F01): nominal-type and generic-instantiation identity plus a
/// fail-closed id allocator. Additive internal infrastructure (no public language surface yet);
/// see the module docs. Not wired into M0 analysis — consumed by later Alpha batches and tests.
mod collections;
mod defs;
mod ff;
pub mod generics;
pub use collections::{CollOp, ForLoop, IterKind};
pub use defs::{EnumDef, GenericEnumDef, GenericRecordDef, MemberIndex, RecordDef};
#[cfg(test)]
mod a5_sema_tests;
pub mod identity;
#[cfg(test)]
mod member_index_tests;
mod members;
use unify::InferRoot;
/// Multi-module name binding (A4): module scopes, imports, visibility and wildcard tiers.
pub mod modules;
mod names;
mod unify;
#[cfg(test)]
mod unify_tests;
pub use modules::{BindingLimits, UnitInput, MD_CANDIDATES};
use modules::{Candidate, DeclRef, Ns};

/// Stable semantic diagnostic codes (MILESTONE_0 §10/T-Q). The textual message may evolve;
/// the `semantic:<code>` identity is stable and is what the conformance suite checks.
pub mod codes {
    /// `main` is missing.
    pub const MAIN_MISSING: &str = "E0001";
    /// `main` is declared more than once.
    pub const MAIN_DUPLICATE: &str = "E0002";
    /// `main` has an invalid signature (parameters, or a non-`Unit` return).
    pub const MAIN_SIGNATURE: &str = "E0003";
    /// A function is declared more than once.
    pub const DUP_FUNCTION: &str = "E0004";
    /// A top-level/local `const` or a name collides with an existing global name.
    pub const DUP_CONST: &str = "E0005";
    /// A name does not resolve to anything in scope.
    pub const UNRESOLVED_NAME: &str = "E0006";
    /// A call targets something that is not a function.
    pub const NOT_CALLABLE: &str = "E0007";
    /// A call has the wrong number of arguments.
    pub const ARITY: &str = "E0008";
    /// An argument type does not match the parameter type.
    pub const ARG_TYPE: &str = "E0009";
    /// A type annotation does not match the initializer type.
    pub const ANNOTATION_MISMATCH: &str = "E0010";
    /// A type annotation names an unknown type.
    pub const UNKNOWN_TYPE: &str = "E0011";
    /// Assignment to an immutable binding (`let`/`const`/parameter).
    pub const ASSIGN_IMMUTABLE: &str = "E0012";
    /// Assignment to a name that is not a variable in scope.
    pub const ASSIGN_UNKNOWN: &str = "E0013";
    /// Assignment value type does not match the variable type.
    pub const ASSIGN_TYPE: &str = "E0014";
    /// An `if`/`while` condition is not `Bool`.
    pub const COND_NOT_BOOL: &str = "E0015";
    /// An operator was applied to operands of the wrong type.
    pub const OPERAND_TYPE: &str = "E0016";
    /// A `return` value type does not match the function's return type.
    pub const RETURN_TYPE: &str = "E0017";
    /// A value-returning function may finish without returning a value.
    pub const MISSING_RETURN: &str = "E0018";
    /// Code that can never be reached. Emitted as a **warning** (non-blocking, MILESTONE_0
    /// §5 + ratified decision D2): it does not gate later phases, but the unreachable code is
    /// still subject to the usual semantic rules (type/reference errors in it remain errors).
    pub const UNREACHABLE: &str = "E0019";
    /// A `const` initializer is not a constant expression.
    pub const NON_CONST: &str = "E0020";
    /// A name is declared more than once in the same scope.
    pub const REDECLARATION: &str = "E0021";
    /// A function/const declaration collides with a reserved native-builtin name.
    pub const RESERVED_NATIVE: &str = "E0022";
    /// Not emitted by semantic analysis: record declarations, literals and field access are type-checked.
    /// Kept for code stability; the same code is the constant-evaluation integer-overflow diagnostic
    /// (`CONST_INT_OVERFLOW` in `pura-compile`).
    pub const RECORD_SEMA_PENDING: &str = "E0023";
    /// A composite type (record or enum) is defined recursively, directly or indirectly through
    /// value-typed record fields or enum variant payloads. Rejected in this batch: a finite
    /// representation needs an indirection/memory contract (later). (Code name is historical.)
    pub const RECURSIVE_RECORD: &str = "E0024";
    /// A record-literal or field-access operation is not valid for the given type (unknown record type,
    /// missing/unknown/duplicate field, wrong field count, or field access on a non-record).
    pub const RECORD_SHAPE: &str = "E0025";
    /// An enum constructor `Name::Variant(args)` is not valid (unknown enum type, `Name` is not an enum,
    /// unknown variant, wrong payload arity, or a payload argument of the wrong type).
    pub const ENUM_SHAPE: &str = "E0027";
    /// A `match` is not exhaustive: some value of the scrutinee type is matched by no arm. Fail-closed —
    /// add a wildcard `_` arm or cover every case (payload-aware exhaustiveness).
    pub const MATCH_NOT_EXHAUSTIVE: &str = "E0028";
    /// The arms of a `match` expression disagree on a result type (all arm bodies must agree).
    pub const MATCH_ARM_TYPE: &str = "E0029";
    /// A `match` pattern is not valid for the scrutinee/payload type (variant pattern on a non-enum,
    /// unknown variant, wrong payload arity, or a literal/constant pattern of a mismatched type).
    pub const MATCH_PATTERN: &str = "E0030";
    /// Generics diagnostic: a generic construct — a generic declaration (`record`/`enum`/`fn` with
    /// `<…>` type parameters), a generic type application (`Pair<Int>`) or an expression turbofish
    /// (`f::<Int>(…)`) — that semantic analysis rejects: an unsupported form, an unsatisfied bound, a
    /// failed inference or an exceeded generics resource limit. Fail-closed: such a program is rejected
    /// with this diagnostic, never silently mis-compiled. The code and its name are stable.
    pub const GENERICS_SEMA_PENDING: &str = "E0031";
    /// A function or closure resource limit is exceeded: a function type with more parameters than the
    /// function-type parameter limit (and, for closures, the capture, nesting and capture-analysis limits).
    pub const FUNCTION_LIMIT: &str = "E0033";
    /// A closure captures a mutable (`var`) binding whose type is not function-free: it contains a function type
    /// (directly, through a field or payload of a composite, or through a type argument), or a type parameter.
    pub const CAPTURED_VAR_NOT_FUNCTION_FREE: &str = "E0032";
    /// The operand of the `?` operator is not a prelude `Result` or `Option`.
    pub const TRY_OPERAND: &str = "E0034";
    /// A `?` operator whose enclosing function or closure cannot return the propagated value: its return type is
    /// not a prelude `Result` with the identical error type (for a `Result` operand) or a prelude `Option` (for an
    /// `Option` operand), or there is no enclosing function at all.
    pub const TRY_CONTEXT: &str = "E0035";
    /// Warning: an expression statement produces a prelude `Result` or `Option` that is never used. Discard it
    /// explicitly with `let _ = …`.
    pub const UNUSED_FALLIBLE: &str = "E0036";
    /// Warning: a top-level declaration has the name of a prelude item (`Option`, `Result`, `Some`, `None`, `Ok`,
    /// `Err`) and shadows it in this program.
    pub const PRELUDE_SHADOWED: &str = "E0041";
    /// A `return` or `?` would leave a `defer` body (A3).
    pub const DEFER_CONTROL: &str = "E0037";
    /// A fallible cleanup (a fallible `defer`, or a `using` whose disposer can fail) outside a function or closure
    /// returning `Result<T, Error>` (A3).
    pub const FALLIBLE_CLEANUP_CONTEXT: &str = "E0038";
    /// The initializer of a `using` is not a call of an acquisition native (A3).
    pub const USING_NOT_ACQUISITION: &str = "E0039";
    /// A resource value used outside the positions that keep it in its owning `using` scope (A3).
    pub const RESOURCE_ESCAPE: &str = "E0040";
    /// A native handle type in a forbidden type position (A3).
    pub const RESOURCE_TYPE_POSITION: &str = "E0042";
    /// An import declaration reached single-unit analysis, which has no module resolver (A4): imports are only
    /// meaningful in a multi-module compilation.
    pub const IMPORT_WITHOUT_RESOLVER: &str = "E0052";
    /// A declaration has more members (enum variants, variant payloads, record fields, parameters) than the bytecode
    /// can represent: member counts are 16-bit fields of the bytecode format.
    pub const REPRESENTATION_LIMIT: &str = "E0053";
    /// Checking a `match` for exhaustiveness exceeded its work budget (`MAX_EXHAUSTIVENESS_WORK`); the match is
    /// rejected, never assumed exhaustive.
    pub const EXHAUSTIVENESS_LIMIT: &str = "E0054";
    /// A5: collection literal entries (elements, keys or values) of incompatible types.
    pub const COLL_LIT_TYPE: &str = "E0055";
    /// A5: a duplicate constant key in one map literal.
    pub const COLL_DUP_KEY: &str = "E0056";
    /// A5: `break`/`continue` outside a `while`/`for` body of the same function.
    pub const LOOP_CONTROL_OUTSIDE: &str = "E0057";
    /// A5: `break`/`continue` that would leave a `defer` body.
    pub const LOOP_CONTROL_DEFER: &str = "E0058";
    /// A5: a value that is not iterable, a wrong binding count, or a `Map` iterated directly.
    pub const NOT_ITERABLE: &str = "E0059";
    /// A5: an iteration view used other than as the whole iterable of a `for` header.
    pub const VIEW_POSITION: &str = "E0060";
    /// A5: no method or associated function of that name on the type.
    pub const NO_MEMBER: &str = "E0061";
    /// A5: a method or associated function named without a call.
    pub const MEMBER_WITHOUT_CALL: &str = "E0062";
    /// A5: an index step on a type other than `List`/`Map`, or an index of the wrong type.
    pub const INDEX_STEP: &str = "E0063";
    /// A5: assignment through an indexed collection element of record type.
    pub const INDEXED_FIELD_WRITE: &str = "E0064";
}

/// The default limit on the number of parameters of one function type (`fn(P₁, …, Pₙ) -> R`), the same
/// default the bytecode decoder and verifier apply. A function type above it is rejected with
/// [`codes::FUNCTION_LIMIT`] before its components are resolved.
pub const MAX_FUNCTION_TYPE_PARAMS: usize = 255;

/// The program-wide name of a declaration of a non-entry module: `<canonical module name>.<name>`, byte for byte.
///
/// The string is built with exactly the capacity it needs (one request for the known length) instead of growing while
/// it is formatted. The bytes it holds are charged against the declaration-name budget before any declaration is
/// registered; this only avoids requesting more than those bytes. The allocator may still round the request up.
#[must_use]
pub fn qualified_decl_name(canonical: &str, name: &str) -> String {
    let len = canonical.len().saturating_add(1).saturating_add(name.len());
    let mut s = String::new();
    // A failed exact reservation (only possible for lengths the declaration-name budget already rejects) leaves the
    // string to grow as it is filled.
    let _ = s.try_reserve_exact(len);
    s.push_str(canonical);
    s.push('.');
    s.push_str(name);
    s
}

/// The most members one declaration may have: enum variants, payloads of one variant, record fields, function or
/// closure parameters. The bytecode format stores each of these counts in a 16-bit field, so 65,535 is the largest
/// count that still encodes and decodes; member indices (variant tags, field and payload slots) are then at most
/// 65,534 and fit their 16-bit operands. Checked when a declaration is registered, before its members are resolved.
pub const MAX_COMPOSITE_MEMBERS: usize = u16::MAX as usize;

/// Work budget of one `match`'s exhaustiveness check: the pattern cells (rows × columns, at least one unit per
/// matrix) of every matrix the check builds, plus the variants and payload types of each enum it splits, charged before
/// they are built,
/// so it bounds both the work and the memory of the check. Specialization by enum variant partitions the rows once, so
/// a flat match over any admitted enum costs a few units per arm and per variant; wide or nested patterns multiply the
/// cells, which this bounds. Exhausting the budget rejects the match (`E0054`); an incomplete check never counts as
/// exhaustive.
pub const MAX_EXHAUSTIVENESS_WORK: u64 = 1 << 22;

/// The deepest the exhaustiveness check of one `match` may recurse: one level per pattern column it specializes.
/// Deeper checks are rejected with [`codes::EXHAUSTIVENESS_LIMIT`] (never assumed exhaustive), so the check's native
/// stack use stays bounded whatever the patterns' width and nesting. Measured with a 2 MiB thread stack (the smallest
/// supported): a debug build overflows between 768 and 1,024 levels, so the limit keeps a margin of 1.5× below the
/// depth that still passed.
pub const MAX_EXHAUSTIVENESS_DEPTH: usize = 512;

/// Resource limits of closure analysis: the captures of one closure (L14), the lexical nesting of closure literals
/// (L17) and the aggregate capture-analysis work of one compilation (L18). Each is checked before the guarded work;
/// exceeding one is [`codes::FUNCTION_LIMIT`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClosureLimits {
    /// The most bindings one closure may capture (L14).
    pub max_captures_per_closure: usize,
    /// The most closure literals that may enclose one another lexically (L17).
    pub max_closure_nesting: usize,
    /// The most capture-analysis work units one compilation may spend (L18): `1 + b` per name resolved inside a
    /// closure body, where `b` is the number of closure boundaries between the use and its binding, plus 1 per
    /// capture recorded.
    pub max_capture_analysis_work: u64,
}

impl ClosureLimits {
    /// The default limits: 256 captures, 64 nesting levels, 2^20 work units. The capture default is the one the
    /// bytecode decoder and verifier apply by default, so compiler output is always admitted.
    pub const DEFAULT: ClosureLimits = ClosureLimits {
        max_captures_per_closure: 256,
        max_closure_nesting: 64,
        max_capture_analysis_work: 1 << 20,
    };

    /// The supported ceilings: 4,096 captures (the bytecode's own ceiling), 256 nesting levels (the parser's syntax
    /// depth) and 2^24 work units.
    pub const SUPPORTED: ClosureLimits = ClosureLimits {
        max_captures_per_closure: 4096,
        max_closure_nesting: 256,
        max_capture_analysis_work: 1 << 24,
    };

    /// Checks every limit against its supported ceiling ([`ClosureLimits::SUPPORTED`]); zero is accepted (it
    /// rejects every closure that needs the resource).
    ///
    /// # Errors
    /// The first limit above its ceiling, as `(name, configured, ceiling)`.
    pub fn validate(&self) -> Result<(), (&'static str, u64, u64)> {
        let max = Self::SUPPORTED;
        for (what, configured, ceiling) in [
            (
                "max_captures_per_closure",
                self.max_captures_per_closure as u64,
                max.max_captures_per_closure as u64,
            ),
            (
                "max_closure_nesting",
                self.max_closure_nesting as u64,
                max.max_closure_nesting as u64,
            ),
            (
                "max_capture_analysis_work",
                self.max_capture_analysis_work,
                max.max_capture_analysis_work,
            ),
        ] {
            if configured > ceiling {
                return Err((what, configured, ceiling));
            }
        }
        Ok(())
    }
}

/// How a closure value leaves the place where it was created (escape metadata, recorded for later analyses).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EscapeKind {
    /// Returned from the enclosing function or closure.
    Returned,
    /// Stored into a record or enum value.
    StoredInComposite,
    /// Passed as an argument of a call.
    PassedAsArgument,
}

/// One place where a closure value escapes: the closure literal itself, or an immutable binding initialized with
/// it, used as a return value, a composite field or payload, or a call argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EscapeSite {
    pub kind: EscapeKind,
    pub span: Span,
}

/// What semantic analysis records for one `defer` statement (its closure facts are in the closure table under the
/// same node).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeferInfo {
    /// The cleanup returns `Result<Unit, Error>` (a fallible cleanup) rather than `Unit`.
    pub fallible: bool,
    /// The declared return type of the function or closure the `defer` belongs to.
    pub ret: Ty,
}

/// What semantic analysis records for one `using` statement (keyed by the binding's node).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UsingInfo {
    /// The catalog handle type of the resource.
    pub handle: u16,
    /// Its disposer can fail.
    pub fallible: bool,
    /// The declared return type of the function or closure the `using` belongs to.
    pub ret: Ty,
}

/// What semantic analysis records for one closure literal.
#[derive(Clone, Debug, PartialEq)]
pub struct ClosureInfo {
    /// The captured bindings, in capture-slot order. A binding of an enclosing function or closure used in the
    /// body (or in a nested closure) is captured by every closure between the use and the binding.
    pub captures: Vec<SymbolId>,
    /// The binding of the literal's own name (`fn name(…) { … }`), bound inside the body to the called instance.
    pub self_symbol: Option<SymbolId>,
    /// The parameter types and the return type.
    pub params: Vec<Ty>,
    pub ret: Ty,
    /// The literal's function type.
    pub ty: Ty,
    /// Where the closure value escapes (see [`EscapeSite`]).
    pub escapes: Vec<EscapeSite>,
}

/// A resolved M0 type. `Error` is a poison type produced after a diagnostic, used to suppress
/// cascading errors (it is compatible with everything).
///
/// A function type (A2) is the structural, interned `Ty::Func(i)` (`func_types[i]`): equal parameter and
/// return types give one index, so type identity is an index comparison.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Ty {
    Int,
    Float,
    Bool,
    Str,
    Unit,
    /// A record type (A1.1), identified by its index into the analysis's record table. Nominal: two
    /// distinct declarations are different types even if structurally identical (I2).
    Record(u32),
    /// An enum type (A1.2), identified by its index into the analysis's enum table. Nominal, like records.
    Enum(u32),
    /// A concrete generic **instantiation** (A1.3), identified by its index into the analysis's
    /// structurally-interned instance table. Equal `(base, args)` share one index, so `Pair<Int, String>`
    /// built twice is one type while `Pair<Int, String>` and `Pair<String, Int>` are distinct.
    /// A generic record is used only through such concrete instances in this subset; an open type
    /// parameter as a value type appears only inside generic function bodies (`Ty::Param`).
    Instance(u32),
    /// An abstract type **parameter** (A1.3): the k-th parameter of the generic function whose body is
    /// currently being checked. Valid only inside that body; its capabilities come from the parameter's
    /// declared bounds (via the analyzer's current generic context). At a call site a concrete type
    /// argument is substituted for it.
    Param(u32),
    /// An **open** generic application used as a body type (A1.3): an index into the analyzer's
    /// body-scoped open-application arena (`open_apps`), e.g. `Box<T>` inside `fn f<T>(x: Box<T>)`. Like
    /// `Param`, it is valid **only** inside a generic function body; it is never interned into the frozen
    /// concrete instance universe; lowering emits it through the function's open-type table. Its arguments
    /// may be `Param`/`OpenApp`.
    OpenApp(u32),
    /// A structural **function type** `fn(P…) -> R` (A2), identified by its index into the analysis's
    /// structurally-interned function-type table: equal parameter and return types share one index.
    /// Invariant (no subtyping). Its components are closed types.
    Func(u32),
    /// An **open** function type (A2): a function type with at least one component that mentions a type
    /// parameter (`fn(T) -> T` inside `fn f<T>`), an index into the generic body's open function-type arena
    /// (`open_funcs`). Like `OpenApp`, it is valid **only** inside that body, is never interned into the concrete
    /// universe, and is emitted by lowering through the function's open-type table.
    OpenFunc(u32),
    /// The prelude error type `Error` (A3, bytecode v6): an immutable error value. `Printable` only. Distinct from
    /// [`Ty::Error`], the analyzer's poison type.
    ErrorValue,
    /// An opaque native **handle** type of the native catalog (A3, bytecode v6), identified by its catalog id. It has
    /// no capability and is confined: it can only be acquired by a `using`, borrowed as a call argument whose
    /// parameter is exactly this type, and disposed by the runtime.
    Handle(u16),
    /// An opaque **value** type of the native catalog (format v13), identified by its catalog value-type id. Its
    /// capabilities are exactly the ones the catalog declares for it; two value types are distinct types.
    Opaque(u16),
    Error,
}

impl Ty {
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Ty::Int => "Int",
            Ty::Float => "Float",
            Ty::Bool => "Bool",
            Ty::Str => "String",
            Ty::Unit => "Unit",
            Ty::Record(_) => "record",
            Ty::Enum(_) => "enum",
            Ty::Instance(_) => "generic instance",
            Ty::Param(_) => "type parameter",
            Ty::OpenApp(_) => "open generic application",
            Ty::Func(_) | Ty::OpenFunc(_) => "function",
            Ty::ErrorValue => "Error",
            Ty::Handle(_) => "handle",
            Ty::Opaque(_) => "opaque value",
            Ty::Error => "<error>",
        }
    }

    fn is_numeric(self) -> bool {
        matches!(self, Ty::Int | Ty::Float)
    }

    /// Whether this is a body-scoped **symbolic** type (a type parameter, an open application or an open function
    /// type): valid only inside its generic body, never part of the concrete universe.
    #[must_use]
    pub fn is_symbolic(self) -> bool {
        matches!(self, Ty::Param(_) | Ty::OpenApp(_) | Ty::OpenFunc(_))
    }
}

/// One variant of an enum: its name and its ordered positional payload types (empty for a nullary variant).
#[derive(Clone, Debug)]
pub struct EnumVariantDef {
    pub name: String,
    pub payloads: Vec<Ty>,
}

/// An open type expression in a generic declaration (A1.3) — the semantic `TypeExpr` model. A slot
/// (record field, enum payload, or generic-function parameter/return) is one of:
/// `Param(k)` (the k-th type parameter of the enclosing scope), `Closed(ty)` (a fully parameter-free
/// resolved type — the closed leaf, including an already-interned closed instance), or
/// `App(base, args)` (an **open** application such as `Box<T>` = `App(Box, [Param(0)])`, where at least
/// one argument mentions a parameter). A *closed* application (`Box<Int>`) canonicalizes eagerly to
/// `Closed(Ty::Instance(..))`; only open applications use `App`. Substitution of concrete arguments
/// turns a `TypeExpr` into a concrete [`Ty`] (see [`Analyzer::subst_field`]). Node count and `App`
/// nesting depth are bounded (L5 / L4) at construction.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum FieldTy {
    /// The k-th type parameter of the enclosing generic declaration/function.
    Param(u32),
    /// A closed (parameter-free) resolved type — the closed leaf.
    Closed(Ty),
    /// An **open** generic application `base<args...>` where at least one argument mentions a parameter.
    App(GenericBase, Vec<FieldTy>),
    /// An **open** function type `fn(params…) -> ret` where at least one component mentions a parameter.
    Func(Vec<FieldTy>, Box<FieldTy>),
}

/// A generic function definition (A1.3): the declaration name, the ordered parameter bounds, the open
/// value-parameter types and the open return type (`Param(k)` | closed). Minimal generic functions:
/// no closures. The body is verified once with each parameter as an abstract `Ty::Param`.
///
/// `open_apps` is this function's **declaration-scoped** open-application table: a `Ty::OpenApp(i)` that
/// appears in an expression within THIS function's body (in the resolved model's `expr_types` or a
/// `generic_calls` type argument) denotes `open_apps[i]`. The table is retained on the definition (not a
/// transient per-body arena), so these symbolic identities are **stable for the life of the model** and
/// **self-contained** — a later phase resolves them from the owning declaration without re-inferring or
/// reconstructing types from the AST. Indices are scoped to the owning function, so the same index `i` in
/// two different generic functions refers to each function's own `open_apps[i]`.
#[derive(Clone, Debug)]
pub struct GenericFuncDef {
    pub name: String,
    pub params: Vec<crate::identity::CapabilitySet>,
    pub param_types: Vec<FieldTy>,
    pub ret: FieldTy,
    /// Declaration-scoped open-application table; `Ty::OpenApp(i)` in this function's body ↔ `open_apps[i]`.
    pub open_apps: Vec<OpenAppData>,
    /// Declaration-scoped open function-type table; `Ty::OpenFunc(i)` in this function's body ↔ `open_funcs[i]`
    /// (components may be `Param`/`OpenApp`/`OpenFunc` of the same function, each created before its user).
    pub open_funcs: Vec<FuncTypeData>,
}

/// A record declaration: a non-generic record (index into the record table) or a generic one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum RecordRef {
    Plain(u32),
    Generic(u32),
}

/// The generic base of a concrete instantiation: either a generic record or a generic enum.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum GenericBase {
    Record(u32),
    Enum(u32),
    /// A prelude collection or weak type constructor (A5): `List<T>`, `Map<K, V>`, `Set<T>`, `Weak<T>`.
    Coll(CollKind),
}

/// The prelude collection type constructors (A5). Their instances are ordinary generic applications (interned,
/// depth- and count-limited like any other); they have no declaration, no fields and no variants.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum CollKind {
    List,
    Map,
    Set,
    Weak,
}

impl CollKind {
    /// The source name of the constructor.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            CollKind::List => "List",
            CollKind::Map => "Map",
            CollKind::Set => "Set",
            CollKind::Weak => "Weak",
        }
    }

    /// The number of type arguments.
    #[must_use]
    pub const fn arity(self) -> usize {
        match self {
            CollKind::Map => 2,
            _ => 1,
        }
    }

    /// The constructor named `name`, if any.
    #[must_use]
    pub fn from_name(name: &str) -> Option<CollKind> {
        match name {
            "List" => Some(CollKind::List),
            "Map" => Some(CollKind::Map),
            "Set" => Some(CollKind::Set),
            "Weak" => Some(CollKind::Weak),
            _ => None,
        }
    }
}

/// A structural function type (A2): ordered parameter types and a return type, structurally interned so equal
/// signatures share one [`Ty::Func`] index.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct FuncTypeData {
    pub params: Vec<Ty>,
    pub ret: Ty,
}

/// One closed type created by the analysis, in creation order (A2): a concrete instance or a function type.
/// Every closed type is created after its components, so this order is topological across both tables.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ClosedTypeRef {
    Instance(u32),
    Func(u32),
}

/// What a function-value expression denotes (A2): a non-generic top-level function, or a generic top-level
/// function with its explicit concrete type arguments. Its value identity is (declaration, type arguments).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum FuncValueRef {
    Plain(FuncId),
    Generic(GenericFuncId, Vec<Ty>),
}

/// A concrete generic instantiation (A1.3): the generic base and its ordered, already-resolved concrete
/// type arguments. Structurally interned so equal `(base, args)` share one [`Ty::Instance`] index
/// (`Pair<Int,String>` ≠ `Pair<String,Int>`; same args ⇒ same id).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct InstanceData {
    pub base: GenericBase,
    pub args: Vec<Ty>,
}

/// A body-scoped **open** generic application (A1.3): the generic base and its open argument types
/// (which may be `Ty::Param`/`Ty::OpenApp`). Interned within one generic function body for structural
/// identity; **never** interned into the frozen concrete instance universe.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct OpenAppData {
    pub base: GenericBase,
    pub args: Vec<Ty>,
}

/// A deferred **symbolic** bound-entailment obligation for an open-application argument, recorded while
/// resolving a generic declaration's slots (record fields, enum payloads, generic-function parameters and
/// returns) and validated only AFTER all members are resolved (so the capability derivation never runs over an
/// incomplete declaration — avoids vacuous acceptance). Every recorded obligation is validated: see
/// `Analyzer::discharge_deferred_bounds`.
#[derive(Clone, Debug)]
struct DeferredOpenAppBound {
    /// The applied generic base (selects the diagnostic wording: a map key or set element names `Hashable`).
    base: GenericBase,
    /// The argument as written in the source (for the diagnostic).
    arg_text: String,
    /// The base parameter's required capabilities (the bound to satisfy).
    need: crate::identity::CapabilitySet,
    /// The open argument whose symbolic capabilities must satisfy `need`.
    arg: FieldTy,
    /// The enclosing declaration's parameter bounds (for a `Param(k)` argument).
    encl_bounds: Vec<crate::identity::CapabilitySet>,
    span: Span,
    base_name: String,
    position: usize,
}

/// A pattern normalized for exhaustiveness analysis (A1.2). Bindings and wildcards collapse to `Wild`
/// (both match anything); enum variants keep their tag and sub-patterns; `Bool` literals are kept
/// distinct (the Bool type has the finite signature `{true, false}`); every other literal/constant is
/// `Opaque` — a specific but non-enumerable value that can never complete a type's signature (so a match
/// over `Int`/`Float`/`String`/record/`Unit` needs a wildcard to be exhaustive — fail-closed).
///
/// Sub-patterns are shared (`Rc<[NPat]>`), so copying a cell into a specialized matrix is a reference-count increment,
/// never a copy of the pattern tree below it: the cells the exhaustiveness budget charges are the memory a matrix
/// allocates. A normalized pattern is a tree built once from the syntax tree (no cycles), so dropping one recurses at
/// most as deep as the pattern's syntactic nesting.
#[derive(Clone, Debug)]
enum NPat {
    Wild,
    Variant(u16, std::rc::Rc<[NPat]>),
    Bool(bool),
    Opaque,
}

/// The default matrix (Maranget): rows whose first column is a wildcard, with that column dropped. These
/// are the rows that still match when the first value is a constructor not otherwise listed.
fn default_matrix(matrix: &[Vec<NPat>]) -> Vec<Vec<NPat>> {
    matrix
        .iter()
        .filter(|row| matches!(row[0], NPat::Wild))
        .map(|row| row[1..].to_vec())
        .collect()
}

/// Specializes the matrix for the `Bool(b)` constructor: keep rows whose first column is that literal or a
/// wildcard, dropping the (arity-0) first column.
fn specialize_bool(matrix: &[Vec<NPat>], b: bool) -> Vec<Vec<NPat>> {
    let mut out = Vec::new();
    for row in matrix {
        match &row[0] {
            NPat::Wild => out.push(row[1..].to_vec()),
            NPat::Bool(bb) if *bb == b => out.push(row[1..].to_vec()),
            _ => {}
        }
    }
    out
}

/// Specializes the matrix for an enum variant constructor `tag` of the given payload `arity`: a matching
/// variant row contributes its sub-patterns; a wildcard row contributes `arity` wildcards; both prepend to
/// the remaining columns. Rows headed by a different constructor are dropped.
fn specialize_variant_rows(
    matrix: &[Vec<NPat>],
    rows: &[usize],
    tag: u16,
    arity: usize,
) -> Vec<Vec<NPat>> {
    let mut out = Vec::with_capacity(rows.len());
    for row in rows.iter().map(|&i| &matrix[i]) {
        match &row[0] {
            NPat::Wild => {
                let mut r = vec![NPat::Wild; arity];
                r.extend_from_slice(&row[1..]);
                out.push(r);
            }
            NPat::Variant(t, subs) if *t == tag => {
                // Shallow: each sub-pattern cell is a reference-count increment.
                let mut r = Vec::with_capacity(subs.len() + row.len() - 1);
                r.extend_from_slice(subs);
                r.extend_from_slice(&row[1..]);
                out.push(r);
            }
            _ => {}
        }
    }
    out
}

/// The root binding of an lvalue expression (`x` in `x`, `x.a`, `x.a.b`, …), or `None` if the lvalue is
/// not rooted in a name (not a valid assignment target).
fn lvalue_root(e: &Expr) -> Option<&Ident> {
    // A field path may be arbitrarily long: walk it with a loop, not recursion.
    let mut cur = e;
    loop {
        match cur {
            Expr::Name(id) => return Some(id),
            Expr::Field { base, .. } => cur = base,
            _ => return None,
        }
    }
}

/// The most type nodes a diagnostic renders for one type (see `Analyzer::ty_display`).
const TY_DISPLAY_NODES: usize = 64;

/// The most UTF-8 bytes of one type rendered in a diagnostic, elision marker included (see `Analyzer::ty_display`):
/// the shared presentation budget.
const TY_DISPLAY_BYTES: usize = pura_diagnostics::PRESENTATION_MAX_BYTES;

/// The marker that stands for the elided rest of a type rendering.
const TY_ELISION: &str = pura_diagnostics::ELISION;

use pura_diagnostics::floor_char_boundary as char_floor;
use pura_diagnostics::presented;

/// A type rendering in progress under its two presentation budgets: at most `nodes_left` more type nodes and at most
/// `max_bytes` bytes in total. Every piece of text goes through [`Self::push`], which never copies more than the byte
/// budget leaves room for. When a piece does not fit, the rendering is closed: it keeps the longest prefix that ends on
/// a character boundary and leaves room for the elision marker, the marker is appended, and every later piece is
/// ignored, so the caller stops traversing the type.
struct TyRendering {
    out: String,
    nodes_left: usize,
    max_bytes: usize,
    closed: bool,
}

impl TyRendering {
    fn new(max_nodes: usize, max_bytes: usize) -> Self {
        debug_assert!(max_bytes >= TY_ELISION.len());
        TyRendering {
            out: String::new(),
            nodes_left: max_nodes,
            max_bytes,
            closed: false,
        }
    }

    /// Whether the byte budget is spent: nothing more is written.
    fn closed(&self) -> bool {
        self.closed
    }

    /// Appends `piece`, or closes the rendering if it does not fit in the byte budget.
    fn push(&mut self, piece: &str) {
        if self.closed {
            return;
        }
        if piece.len() <= self.max_bytes - self.out.len() {
            self.out.push_str(piece);
            return;
        }
        // The full rendering is longer than the budget: keep its longest prefix of at most `max_bytes - marker` bytes
        // that ends on a character boundary, then the marker. Only the part of `piece` that stays is copied.
        let keep = self.max_bytes - TY_ELISION.len();
        if self.out.len() > keep {
            let cut = char_floor(&self.out, keep);
            self.out.truncate(cut);
        } else {
            let take = char_floor(piece, keep - self.out.len());
            self.out.push_str(&piece[..take]);
        }
        self.out.push_str(TY_ELISION);
        self.closed = true;
    }
}

#[cfg(test)]
mod ty_rendering_tests {
    use super::{TyRendering, TY_DISPLAY_BYTES, TY_DISPLAY_NODES, TY_ELISION};

    fn render(max_bytes: usize, pieces: &[&str]) -> (String, bool) {
        let mut r = TyRendering::new(TY_DISPLAY_NODES, max_bytes);
        for p in pieces {
            r.push(p);
        }
        (r.out, r.closed)
    }

    #[test]
    fn the_presentation_budgets_have_their_specified_values() {
        // Pinned independently of the implementation: 64 type nodes and 4,096 bytes per rendered type.
        assert_eq!(TY_DISPLAY_NODES, 64);
        assert_eq!(TY_DISPLAY_BYTES, 4096);
        assert_eq!(TY_ELISION, "\u{2026}");
        assert_eq!(TY_ELISION.len(), 3);
    }

    #[test]
    fn a_rendering_of_exactly_the_budget_is_complete_and_one_byte_more_is_elided() {
        // 10-byte budget: exactly 10 bytes are kept in full.
        assert_eq!(
            render(10, &["Pair<", "Int", ", "]),
            ("Pair<Int, ".to_string(), false)
        );
        assert_eq!(
            render(10, &["abcde", "fghij"]),
            ("abcdefghij".to_string(), false)
        );
        // 11 bytes: the longest prefix of at most 7 bytes, then the marker — exactly 10 bytes.
        assert_eq!(
            render(10, &["abcde", "fghijk"]),
            ("abcdefg\u{2026}".to_string(), true)
        );
        // Empty rendering and an empty piece.
        assert_eq!(render(10, &[]), (String::new(), false));
        assert_eq!(render(10, &["", "abc"]), ("abc".to_string(), false));
    }

    #[test]
    fn content_already_written_is_cut_back_to_leave_room_for_the_marker() {
        // 9 bytes fit; the 10th and 11th do not: the prefix is cut back to 7 bytes.
        assert_eq!(
            render(10, &["abcdefghi", "xy"]),
            ("abcdefg\u{2026}".to_string(), true)
        );
        // A single piece longer than the budget: only 7 of its bytes are kept.
        assert_eq!(
            render(10, &["abcdefghijklmnop"]),
            ("abcdefg\u{2026}".to_string(), true)
        );
    }

    #[test]
    fn truncation_never_splits_a_multibyte_character() {
        // `ç` and `ã` are 2 bytes each; `…` is 3. Every cut position inside them falls back to the previous boundary.
        let name = "A\u{e7}\u{e3}o\u{2026}xyz\u{e7}"; // A ç ã o … x y z ç
        for budget in TY_ELISION.len()..=name.len() + 2 {
            let (out, closed) = render(budget, &[name]);
            assert!(out.len() <= budget, "{budget}: {} bytes", out.len());
            if name.len() <= budget {
                assert_eq!((out.as_str(), closed), (name, false), "{budget}");
            } else {
                let keep = budget - TY_ELISION.len();
                let mut cut = keep;
                while !name.is_char_boundary(cut) {
                    cut -= 1;
                }
                assert_eq!(out, format!("{}{TY_ELISION}", &name[..cut]), "{budget}");
                assert!(closed);
            }
        }
    }

    #[test]
    fn nothing_is_written_once_the_budget_is_spent() {
        let mut r = TyRendering::new(TY_DISPLAY_NODES, 10);
        r.push("abcdefghijk");
        let after = r.out.clone();
        r.push("more");
        r.push(TY_ELISION);
        assert_eq!(r.out, after);
        assert!(r.closed());
    }
}

/// Signature of a declared function.
#[derive(Clone)]
struct FuncSig {
    params: Vec<Ty>,
    ret: Ty,
}

/// Options of a semantic analysis.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AnalysisOptions {
    /// Use the conformance catalog (the language natives plus test-only resource natives and handle types). Never set
    /// by `pura run`; used by the conformance suite.
    pub conformance_catalog: bool,
}

/// Kind of a binding, which determines mutability and const-expression eligibility.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SymbolKind {
    Let,
    Var,
    Const,
    Param,
}

impl SymbolKind {
    #[must_use]
    pub fn is_mutable(self) -> bool {
        matches!(self, SymbolKind::Var)
    }
}

// ---- Resolved semantic model (M0.3 semantic output contract) ---------------------------
//
// The model is the sema → bytecode-compiler contract. The compiler walks the ordered AST and
// *looks up* per-node facts here (by `NodeId`); it never re-resolves names, types, symbols, or
// calls, and it never iterates the lookup maps for code generation (iteration order of a
// `HashMap` must not influence bytecode). The ordered tables (`symbols`, `functions`,
// `natives`, `scopes`) are `Vec`s indexed by their strongly-typed id, so any iteration over
// them is deterministic. **Register allocation is the compiler's responsibility, not the
// model's.** The model is only produced when analysis has no errors (see [`Analysis`]).

/// Identity of a resolved symbol (a `let`/`var`/`const`/parameter binding). Unique within one
/// analysis; valid only for that `SemanticModel`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct SymbolId(pub u32);

/// Identity of a Pura function. Unique within one analysis.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct FuncId(pub u32);

/// Identity of a native function (builtin). Unique within one analysis.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct NativeId(pub u32);

/// Identity of a lexical scope. Unique within one analysis; `ScopeId(0)` is the global scope.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct ScopeId(pub u32);

/// A resolved symbol: its identity, name, type, kind, declaring scope and site.
#[derive(Clone, Debug)]
pub struct SymbolInfo {
    pub id: SymbolId,
    pub name: String,
    pub ty: Ty,
    pub kind: SymbolKind,
    pub scope: ScopeId,
    /// `NodeId` of the declaring `Ident` (identity, not location).
    pub decl_node: NodeId,
    /// Location of the declaration (attribute for diagnostics/source mapping).
    pub decl_span: Span,
}

/// A resolved Pura function signature + identity.
#[derive(Clone, Debug)]
pub struct FuncInfo {
    pub id: FuncId,
    pub name: String,
    pub params: Vec<Ty>,
    pub ret: Ty,
    pub decl_span: Span,
}

/// A free native of the active catalog as the analyser types it: its identity and its signature, taken from the
/// catalog when it is registered. A free native has no type parameter (the catalog is built only if that holds), so
/// every shape is closed.
#[derive(Clone, Copy)]
struct FreeNative {
    id: NativeId,
    params: &'static [Shape],
    /// The bound of the arguments after the declared ones, when the native is variadic.
    rest: Option<Bound>,
    ret: Shape,
}

/// Whether `s` names a type parameter.
fn shape_has_param(s: &Shape) -> bool {
    match s {
        Shape::Leaf(_) => false,
        Shape::Param(_) => true,
        Shape::Coll(_, args) => args.iter().any(shape_has_param),
        Shape::Option(a) => shape_has_param(a),
        Shape::Result(a, b) => shape_has_param(a) || shape_has_param(b),
    }
}

/// Whether some leaf of `s` satisfies `f`.
fn shape_any(s: &Shape, f: &dyn Fn(&Leaf) -> bool) -> bool {
    match s {
        Shape::Leaf(l) => f(l),
        Shape::Param(_) => false,
        Shape::Coll(_, args) => args.iter().any(|a| shape_any(a, f)),
        Shape::Option(a) => shape_any(a, f),
        Shape::Result(a, b) => shape_any(a, f) || shape_any(b, f),
    }
}

/// A resolved native function identity (the VM host holds the implementation).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NativeInfo {
    pub id: NativeId,
    /// The native's key in the native catalog (its name, signature and execution class are the catalog's).
    pub native: Native,
}

/// What a call resolves to: a Pura function or a native function. The compiler lowers each
/// accordingly (a normal call vs. a generic native call).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Callable {
    Func(FuncId),
    Native(NativeId),
    /// A call through a function value (A2): the callee is a binding (for a named call, the binding the
    /// callee identifier resolves to — see [`SemanticModel::use_symbol`]) or an arbitrary expression.
    Indirect,
}

/// A lexical scope and its parent (scope tree). `ScopeId(0)` is global (`parent == None`).
#[derive(Clone, Copy, Debug)]
pub struct ScopeInfo {
    pub id: ScopeId,
    pub parent: Option<ScopeId>,
}

/// Identity of a generic function declaration (A1.3): its index into the model's generic-function table
/// (`generic_funcs()`), in declaration order. Unique within one analysis.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct GenericFuncId(pub u32);

/// The resolved generic information at a generic **call** site (A1.3): which generic function it resolves
/// to and the ordered **concrete** type arguments (explicit turbofish or inferred). This is the resolved
/// model a later phase consumes so it **never re-infers** at lowering: with `func` + `type_args` the callee
/// and the substituted signature are fully determined. `type_args` are concrete [`Ty`] (never `Param`/
/// `OpenApp`) at a top-level call site; inside a generic body a call's arguments may be the enclosing
/// body's `Ty::Param`, which is why this is a symbolic resolution, not a monomorphization.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct GenericCallResolution {
    pub func: GenericFuncId,
    pub type_args: Vec<Ty>,
}

/// A call site of a generic function as the call typing sees it: the function, the name diagnostics use, the span
/// they point at, and the type arguments already fixed (the owner parameters of a member).
pub(crate) struct GenericSite<'a> {
    pub(crate) geid: u32,
    pub(crate) name: &'a str,
    pub(crate) span: Span,
    pub(crate) fixed: &'a [Ty],
}

/// The callee of a generic call, for its diagnostics.
struct GenericCallee<'a> {
    name: &'a str,
    span: Span,
}

/// The resolved semantic model consumed by the bytecode compiler (M0.3). All information the
/// lowering needs — node types, resolved references, symbol/function/native identities,
/// mutability, scopes and spans — without any re-resolution.
#[derive(Clone, Debug, Default)]
pub struct SemanticModel {
    /// A5: the resolved collection operation of a member call, associated-function path or `weak(…)` call, by node.
    coll_ops: HashMap<NodeId, CollOp>,
    /// A5: the iteration of each `for` statement, by node.
    for_loops: HashMap<NodeId, ForLoop>,
    /// Member calls `recv.name(args)` of user-declared methods, by the call node: a direct call (its target in `calls`
    /// or `generic_calls`) whose first argument is the receiver `recv`, evaluated once, before the arguments.
    member_calls: std::collections::HashSet<NodeId>,
    /// Associated-function calls `Type::name(args)` of user-declared members, by the path node: a direct call (its
    /// target in `calls` or `generic_calls`) with exactly the written arguments.
    assoc_calls: std::collections::HashSet<NodeId>,
    /// The native catalog the program was analysed against (a native's index is its position in this catalog).
    catalog: Catalog,
    /// Closure literals (by literal node): captures, self binding, signature and escape sites.
    closures: HashMap<NodeId, ClosureInfo>,
    /// The `var` bindings captured by some closure: each is stored in a cell from its declaration.
    cell_vars: std::collections::HashSet<SymbolId>,
    expr_types: HashMap<NodeId, Ty>,
    uses: HashMap<NodeId, SymbolId>,
    calls: HashMap<NodeId, Callable>,
    decls: HashMap<NodeId, SymbolId>,
    func_decls: HashMap<NodeId, FuncId>,
    symbols: Vec<SymbolInfo>,
    functions: Vec<FuncInfo>,
    scopes: Vec<ScopeInfo>,
    /// Record type definitions, in declaration order (index = `Ty::Record(index)`). Lowering turns
    /// these into the bytecode type-definition section (A1.1).
    record_defs: Vec<RecordDef>,
    /// Enum type definitions, in declaration order (index = `Ty::Enum(index)`). Lowering appends these
    /// to the bytecode type-definition section after the records (A1.2).
    enum_defs: Vec<EnumDef>,
    /// Match-pattern node id → resolved enum variant tag (A1.2). Keyed by a `Variant`-form pattern's id,
    /// or by a bare identifier's id when it resolved as a nullary variant.
    pattern_variants: HashMap<NodeId, u16>,
    /// Bare-identifier pattern node id → the constant symbol it matches by value (A1.2).
    pattern_consts: HashMap<NodeId, SymbolId>,
    // ---- Resolved generic model (A1.3) — exported for lowering, so later phases consume the
    // resolved model and never re-infer. All ordered tables are `Vec`s indexed by their identity
    // (`Ty::Instance(i)` ↔ `instances[i]`; `GenericBase::Record(g)` ↔ `generic_records[g]`;
    // `GenericBase::Enum(g)` ↔ `generic_enums[g]`; `GenericFuncId(g)` ↔ `generic_funcs[g]`), so any
    // iteration is deterministic. `generic_calls` is a per-node lookup, never iterated for codegen.
    /// Generic record declarations, in declaration order (`GenericBase::Record(i)` ↔ `generic_records[i]`).
    generic_records: Vec<GenericRecordDef>,
    /// Generic enum declarations, in declaration order (`GenericBase::Enum(i)` ↔ `generic_enums[i]`).
    generic_enums: Vec<GenericEnumDef>,
    /// Generic function declarations, in declaration order (`GenericFuncId(i)` ↔ `generic_funcs[i]`).
    generic_funcs: Vec<GenericFuncDef>,
    /// The **frozen concrete instance universe** (`Ty::Instance(i)` ↔ `instances[i]`): each a generic base
    /// applied to ordered **closed** concrete type arguments. The deterministic concrete-identity mapping;
    /// open applications never enter this table.
    instances: Vec<InstanceData>,
    /// Generic call node id → its resolved `(generic function, concrete type arguments)`.
    generic_calls: HashMap<NodeId, GenericCallResolution>,
    /// `defer` statements (by node).
    defers: HashMap<NodeId, DeferInfo>,
    /// `using` statements (by the binding's node).
    usings: HashMap<NodeId, UsingInfo>,
    // ---- Resolved function model (A2) --------------------------------------------------------------
    /// The structurally-interned function types (`Ty::Func(i)` ↔ `func_types[i]`).
    func_types: Vec<FuncTypeData>,
    /// Every closed type (instance or function type) in creation order — topological across both tables.
    closed_order: Vec<ClosedTypeRef>,
    /// Function-value expression node id (a name or a `name::<…>`) → the function it denotes.
    func_values: HashMap<NodeId, FuncValueRef>,
    /// The substitution/traversal work (L7) the analysis consumed; later phases of the same layer charge the
    /// remaining budget.
    subst_work_used: u64,
    /// A4: name-binding work charged by the module scopes (zero for a single module without imports).
    binding_work_used: u64,
    /// A4: name-binding bytes charged (logical name bytes propagated between modules).
    binding_bytes_used: u64,
    /// A4: declaration-name bytes charged by the preflight (program-wide names of non-entry declarations, per copy).
    declaration_name_bytes_used: u64,
    /// A4: candidates examined by lookups of names that were ambiguous at use.
    lookup_work_used: u64,
    // ---- Prelude and fallible values (A3) ----------------------------------------------------------
    /// Parallel to `generic_enums`: whether the definition is emitted into the module. A user definition is
    /// always emitted; a prelude enum only once some type with that base was interned (demand materialization),
    /// so a program that never uses the prelude compiles exactly as before.
    generic_enum_emitted: Vec<bool>,
    /// Expression nodes that are prelude constructor shorthands (`Some(x)`, `None`, `Ok(x)`, `Err(e)`): a call or
    /// name node that constructs the prelude variant named by its identifier.
    prelude_ctors: std::collections::HashSet<NodeId>,
    /// Variant-pattern node → the variant's substituted payload types, recorded for patterns whose scrutinee is an
    /// open application (inside a generic body), where lowering cannot substitute closed arguments.
    open_pattern_payloads: HashMap<NodeId, Vec<Ty>>,
    /// `?` expression node → the return type of the function or closure it exits (a prelude `Result` or `Option`).
    try_returns: HashMap<NodeId, Ty>,
    /// The generic-enum indices of the intrinsic prelude enums registered in this program.
    prelude_enum_ids: Vec<u32>,
}

impl SemanticModel {
    /// Whether call node `id` is a call of a user-declared method `recv.name(args)` (see `member_calls`).
    #[must_use]
    pub fn is_member_call(&self, id: NodeId) -> bool {
        self.member_calls.contains(&id)
    }
    /// Whether path node `id` is a call of a user-declared associated function `Type::name(args)`.
    #[must_use]
    pub fn is_assoc_call(&self, id: NodeId) -> bool {
        self.assoc_calls.contains(&id)
    }
    /// Whether generic enum `g` is emitted into the module (A3 prelude demand materialization): always for a user
    /// declaration; for a prelude enum, only if the program uses it.
    #[must_use]
    pub fn generic_enum_emitted(&self, g: u32) -> bool {
        self.generic_enum_emitted
            .get(g as usize)
            .copied()
            .unwrap_or(false)
    }
    /// Whether expression node `id` is a prelude constructor shorthand (`Some(x)`, `None`, `Ok(x)`, `Err(e)`).
    #[must_use]
    pub fn is_prelude_ctor(&self, id: NodeId) -> bool {
        self.prelude_ctors.contains(&id)
    }
    /// If generic enum `g` is an intrinsic prelude enum, its name (`"Option"` or `"Result"`).
    #[must_use]
    pub fn prelude_enum_name(&self, g: u32) -> Option<&str> {
        if self.prelude_enum_ids.contains(&g) {
            self.generic_enums.get(g as usize).map(|d| d.name.as_str())
        } else {
            None
        }
    }
    /// For a `?` expression node, the return type of the enclosing function or closure that it exits on failure.
    #[must_use]
    pub fn try_return(&self, id: NodeId) -> Option<Ty> {
        self.try_returns.get(&id).copied()
    }
    /// For a variant pattern over an open application, the variant's substituted payload types.
    #[must_use]
    pub fn open_pattern_payloads(&self, id: NodeId) -> Option<&[Ty]> {
        self.open_pattern_payloads.get(&id).map(Vec::as_slice)
    }
    /// The record type definitions, in declaration order; `Ty::Record(i)` refers to `record_defs()[i]`.
    #[must_use]
    pub fn record_defs(&self) -> &[RecordDef] {
        &self.record_defs
    }
    /// The enum type definitions, in declaration order; `Ty::Enum(i)` refers to `enum_defs()[i]`.
    #[must_use]
    pub fn enum_defs(&self) -> &[EnumDef] {
        &self.enum_defs
    }
    /// Type of the expression node `id`, if recorded.
    #[must_use]
    pub fn expr_type(&self, id: NodeId) -> Option<Ty> {
        self.expr_types.get(&id).copied()
    }
    /// Symbol a name-use (or assignment-target) node `id` resolves to, if any.
    #[must_use]
    pub fn use_symbol(&self, id: NodeId) -> Option<SymbolId> {
        self.uses.get(&id).copied()
    }
    /// Callable a call node `id` resolves to, if any.
    #[must_use]
    pub fn call_target(&self, id: NodeId) -> Option<Callable> {
        self.calls.get(&id).copied()
    }
    /// Symbol introduced by a declaring `Ident` node `id`, if any.
    #[must_use]
    pub fn decl_symbol(&self, id: NodeId) -> Option<SymbolId> {
        self.decls.get(&id).copied()
    }
    /// Function introduced by a declaring function-name `Ident` node `id`, if any.
    #[must_use]
    pub fn func_decl(&self, id: NodeId) -> Option<FuncId> {
        self.func_decls.get(&id).copied()
    }
    /// For a match pattern node `id` resolved to an enum variant (a `Variant`-form pattern, by its id, or
    /// a bare identifier resolved as a nullary variant, by the identifier's id), its variant tag.
    #[must_use]
    pub fn pattern_variant_tag(&self, id: NodeId) -> Option<u16> {
        self.pattern_variants.get(&id).copied()
    }
    /// For a bare-identifier pattern node `id` resolved to a constant (matched by value), the constant's
    /// symbol.
    #[must_use]
    pub fn pattern_const(&self, id: NodeId) -> Option<SymbolId> {
        self.pattern_consts.get(&id).copied()
    }
    #[must_use]
    pub fn symbol(&self, id: SymbolId) -> &SymbolInfo {
        &self.symbols[id.0 as usize]
    }
    #[must_use]
    pub fn function(&self, id: FuncId) -> &FuncInfo {
        &self.functions[id.0 as usize]
    }
    /// The native with identity `id` in the catalog the program was analysed against, or `None`.
    #[must_use]
    pub fn native(&self, id: NativeId) -> Option<NativeInfo> {
        self.catalog
            .native_at(id.0)
            .map(|native| NativeInfo { id, native })
    }
    /// All symbols, ordered by `SymbolId` (deterministic).
    #[must_use]
    pub fn symbols(&self) -> &[SymbolInfo] {
        &self.symbols
    }
    #[must_use]
    pub fn functions(&self) -> &[FuncInfo] {
        &self.functions
    }
    #[must_use]
    pub fn scopes(&self) -> &[ScopeInfo] {
        &self.scopes
    }

    // ---- Resolved generic model (A1.3) ------------------------------------------------------
    /// Generic record declarations, in declaration order; `GenericBase::Record(i)` refers to index `i`.
    #[must_use]
    pub fn generic_records(&self) -> &[GenericRecordDef] {
        &self.generic_records
    }
    /// Generic enum declarations, in declaration order; `GenericBase::Enum(i)` refers to index `i`.
    #[must_use]
    pub fn generic_enums(&self) -> &[GenericEnumDef] {
        &self.generic_enums
    }
    /// Generic function declarations, in declaration order; `GenericFuncId(i)` refers to index `i`.
    #[must_use]
    pub fn generic_funcs(&self) -> &[GenericFuncDef] {
        &self.generic_funcs
    }
    /// A generic function by identity.
    #[must_use]
    pub fn generic_func(&self, id: GenericFuncId) -> &GenericFuncDef {
        &self.generic_funcs[id.0 as usize]
    }
    /// The frozen concrete instance universe, in interning order; `Ty::Instance(i)` refers to index `i`.
    #[must_use]
    pub fn instances(&self) -> &[InstanceData] {
        &self.instances
    }
    /// The instantiation a `Ty::Instance(i)` denotes (its generic base and ordered concrete arguments).
    #[must_use]
    pub fn instance(&self, index: u32) -> &InstanceData {
        &self.instances[index as usize]
    }
    /// The collection operation resolved at node `id` (a member call, an associated-function path or `weak(…)`).
    #[must_use]
    pub fn coll_op(&self, id: NodeId) -> Option<CollOp> {
        self.coll_ops.get(&id).copied()
    }

    /// The iteration of the `for` statement `id`.
    #[must_use]
    pub fn for_loop(&self, id: NodeId) -> Option<ForLoop> {
        self.for_loops.get(&id).copied()
    }

    /// The native catalog the program was analysed against.
    #[must_use]
    pub fn native_catalog(&self) -> Catalog {
        self.catalog
    }

    /// The index of `native` in the catalog the program was analysed against (the identifier a native call
    /// instruction carries), or `None` when that catalog does not have it.
    #[must_use]
    pub fn native_index(&self, native: Native) -> Option<u32> {
        self.catalog.index_of(native)
    }

    /// The collection constructor and type arguments of the closed type `ty`, if it is a collection or weak type
    /// (an open application in a generic body is resolved through that function's open table, [`OpenAppData`]).
    #[must_use]
    pub fn coll_parts(&self, ty: Ty) -> Option<(CollKind, &[Ty])> {
        let Ty::Instance(i) = ty else { return None };
        let d = self.instances.get(i as usize)?;
        match d.base {
            GenericBase::Coll(k) => Some((k, d.args.as_slice())),
            _ => None,
        }
    }

    /// The resolved `(generic function, concrete type arguments)` at a generic call node `id`, if any.
    #[must_use]
    pub fn generic_call(&self, id: NodeId) -> Option<&GenericCallResolution> {
        self.generic_calls.get(&id)
    }

    // ---- Resolved function model (A2) --------------------------------------------------------------
    /// Whether the binding `s` is a captured `var`, stored in a cell from its declaration.
    #[must_use]
    pub fn is_cell(&self, s: SymbolId) -> bool {
        self.cell_vars.contains(&s)
    }
    /// What analysis recorded for the closure literal `id`.
    #[must_use]
    pub fn closure(&self, id: NodeId) -> Option<&ClosureInfo> {
        self.closures.get(&id)
    }
    /// The facts of the `defer` statement `id` (its closure facts: [`SemanticModel::closure`]).
    #[must_use]
    pub fn defer_info(&self, id: NodeId) -> Option<DeferInfo> {
        self.defers.get(&id).copied()
    }
    /// The facts of the `using` statement whose binding is node `id`.
    #[must_use]
    pub fn using_info(&self, id: NodeId) -> Option<UsingInfo> {
        self.usings.get(&id).copied()
    }
    /// The interned function types; `Ty::Func(i)` refers to index `i`.
    #[must_use]
    pub fn func_types(&self) -> &[FuncTypeData] {
        &self.func_types
    }
    /// Every closed type in creation order (topological across instances and function types).
    #[must_use]
    pub fn closed_order(&self) -> &[ClosedTypeRef] {
        &self.closed_order
    }
    /// The function a function-value expression node `id` denotes, if it is one.
    #[must_use]
    pub fn func_value(&self, id: NodeId) -> Option<&FuncValueRef> {
        self.func_values.get(&id)
    }
    /// The substitution/traversal work (L7) consumed by semantic analysis.
    #[must_use]
    pub fn substitution_work_used(&self) -> u64 {
        self.subst_work_used
    }

    /// A4: name-binding work charged for the module scopes.
    #[must_use]
    pub fn binding_work_used(&self) -> u64 {
        self.binding_work_used
    }

    /// A4: name-binding bytes charged for the module scopes and imported bindings.
    #[must_use]
    pub fn binding_bytes_used(&self) -> u64 {
        self.binding_bytes_used
    }

    /// A4: declaration-name bytes charged by the preflight.
    #[must_use]
    pub fn declaration_name_bytes_used(&self) -> u64 {
        self.declaration_name_bytes_used
    }

    /// A4: candidates examined by lookups of names that were ambiguous at use.
    #[must_use]
    pub fn lookup_work_used(&self) -> u64 {
        self.lookup_work_used
    }
}

/// Result of a full analysis: the diagnostics plus, **only when there are no errors**, the
/// consumable [`SemanticModel`]. A model is never produced for a program with semantic errors,
/// so the compiler cannot consume a partial/invalid model (MILESTONE_0 §12).
pub struct Analysis {
    pub diagnostics: Diagnostics,
    pub model: Option<SemanticModel>,
}

/// Kind of a local binding, which determines mutability and const-expression eligibility.
type BindKind = SymbolKind;

struct Binding {
    ty: Ty,
    kind: BindKind,
    symbol: SymbolId,
}

/// A lexical scope: its identity and its name→binding map.
struct Scope {
    id: ScopeId,
    bindings: HashMap<String, Binding>,
}

/// Result of resolving a name to a value (local binding or global `const`).
struct Resolved {
    ty: Ty,
    mutable: bool,
    is_global_const: bool,
    symbol: SymbolId,
}

/// The top-level name maps of one module (A4). The analyzer works on the current module's maps; every other
/// module's maps wait here and are swapped in by [`Analyzer::enter_unit`]. Identities (record, enum and instance
/// indices, `FuncId`, `SymbolId`) are global, so an imported name maps to the very declaration it came from.
#[derive(Default)]
struct NameView {
    functions: names::NameMap<Rc<FuncSig>>,
    func_ids: names::NameMap<FuncId>,
    global_consts: names::NameMap<Ty>,
    global_const_ids: names::NameMap<SymbolId>,
    record_index: names::NameMap<u32>,
    enum_index: names::NameMap<u32>,
    generic_record_index: names::NameMap<u32>,
    generic_enum_index: names::NameMap<u32>,
    generic_func_index: names::NameMap<u32>,
    prelude_shorthands: HashMap<&'static str, u32>,
    error_shadowed: bool,
}

/// What a declaration became once registered (A4), so that every import binds that same identity.
#[derive(Clone)]
enum DeclTarget {
    Record(u32),
    Enum(u32),
    GenericRecord(u32),
    GenericEnum(u32),
    Func(FuncId, Rc<FuncSig>),
    GenericFunc(u32),
    Const(SymbolId, Ty),
}

/// The import-binding phases (A4): each binds the imported names of one kind once that kind is registered.
#[derive(Clone, Copy, PartialEq, Eq)]
enum BindPhase {
    Types,
    Functions,
    Consts,
}

/// A module's export tables for qualified access (A4), one per kind; shared by every module that aliases it.
#[derive(Clone)]
struct QualTables {
    record: Rc<HashMap<modules::Name, u32>>,
    enums: Rc<HashMap<modules::Name, u32>>,
    generic_record: Rc<HashMap<modules::Name, u32>>,
    generic_enum: Rc<HashMap<modules::Name, u32>>,
    func_ids: Rc<HashMap<modules::Name, FuncId>>,
    functions: Rc<HashMap<modules::Name, Rc<FuncSig>>>,
    generic_func: Rc<HashMap<modules::Name, u32>>,
    const_ids: Rc<HashMap<modules::Name, SymbolId>>,
    consts: Rc<HashMap<modules::Name, Ty>>,
}

/// The analysis state of one closure literal whose body is being checked.
struct ClosureFrame {
    /// Index in `Analyzer::scopes` of the closure's first own scope: a binding in a scope below it is outside
    /// the closure, so using it captures it.
    floor: usize,
    span: Span,
    captures: Vec<SymbolId>,
    index: HashMap<SymbolId, u16>,
    /// Whether the capture limit was already reported for this closure.
    over_limit: bool,
    /// The frame is a `defer` body (no `return` or `?` may leave it).
    is_defer: bool,
    /// The loop depth of the enclosing body when this closure or `defer` body was entered (restored on exit).
    outer_loops: u32,
}

/// Semantic analyzer over a parsed program. Call [`analyze`] (or [`check_source`]).
struct Analyzer {
    /// Work spent by the current `match`'s exhaustiveness check, and whether the check stopped (work or depth limit).
    exhaust_work: u64,
    exhaust_exceeded: bool,
    exhaust_depth_exceeded: bool,
    exhaust_depth: usize,
    /// The depth limit in force: [`MAX_EXHAUSTIVENESS_DEPTH`] (tests lower it to exercise its exact boundary cheaply).
    exhaust_depth_limit: usize,
    /// The work limit in force: [`MAX_EXHAUSTIVENESS_WORK`] (tests lower it to exercise its exact boundary cheaply).
    exhaust_work_limit: u64,
    closure_limits: ClosureLimits,
    /// The closure literals enclosing the code being checked, outermost first.
    closure_frames: Vec<ClosureFrame>,
    /// Capture-analysis work spent so far (L18) and whether its limit was reported.
    capture_work: u64,
    capture_work_reported: bool,
    /// Immutable bindings initialized directly with a closure literal (for escape metadata).
    closure_bound: HashMap<SymbolId, NodeId>,
    /// Slot function-freedom per definition (memoized for the compilation).
    ff_memo: ff::FfMemo,
    /// `var` bindings already reported as not capturable (one diagnostic per binding).
    ff_rejected: std::collections::HashSet<SymbolId>,
    /// The expected function type of the bare name being inferred, when it denotes a generic function used as a
    /// value without type arguments (set by [`Analyzer::infer_expr_expecting`] around that one leaf, never
    /// visible to any other expression).
    expected_fn: Option<Ty>,
    /// The expected type of the enum constructor being inferred (A3 expected-type completion), set by
    /// [`Analyzer::infer_expr_expecting`] around that one constructor and taken at its entry.
    expected_ctor: Option<Ty>,
    /// A5: the expected type of the collection literal or collection associated-function path being inferred (set by
    /// [`Analyzer::infer_expr_expecting`] around that one expression and taken at its entry).
    expected_coll: Option<Ty>,
    /// A5: the number of `while`/`for` loops of the current function or closure body enclosing the statement being
    /// checked (a closure or `defer` body starts at zero; see [`ClosureFrame::outer_loops`]).
    loop_depth: u32,
    /// Memo of [`Analyzer::ctor_needs_expected`] by constructor node, so nested constructor chains are examined once.
    ctor_need_memo: std::cell::RefCell<HashMap<NodeId, bool>>,
    /// A3 prelude: the available constructor shorthands (`Some`, `None`, `Ok`, `Err`) → their prelude enum.
    prelude_shorthands: HashMap<&'static str, u32>,
    /// A3 prelude: the generic-enum indices of the intrinsic prelude enums registered in this program.
    prelude_enums: Vec<u32>,
    /// Parallel to `generic_enums`: whether the definition is emitted (user: always; prelude: once used).
    generic_enum_emitted: Vec<bool>,
    diags: Diagnostics,
    functions: names::NameMap<Rc<FuncSig>>,
    func_ids: names::NameMap<FuncId>,
    /// The free natives of the active catalog, by source name (built from the catalog when it is registered).
    native_ids: HashMap<&'static str, FreeNative>,
    /// The analysis options (the native catalog in use).
    options: AnalysisOptions,
    /// The active native catalog: the one authority for natives and handle types.
    catalog: Catalog,
    /// Expressions in a position where a resource value is allowed (a `using` initializer, or a borrow argument
    /// reading a resource binding for a parameter of exactly its handle type). A static property of each node.
    resource_ok: std::collections::HashSet<NodeId>,
    /// Whether each concrete instance / function type / open application / open function type is resource-bearing
    /// (mentions a handle type), computed once when the type is created (parallel to the tables).
    inst_res: Vec<bool>,
    func_res: Vec<bool>,
    open_app_res: Vec<bool>,
    open_func_res: Vec<bool>,
    /// Set only while a native's own `Option`/`Result` return is interned (the one place a handle may be a type
    /// argument).
    allow_resource_instance: bool,
    /// Sites already reported for a handle type argument (one diagnostic per site).
    resource_position_reported: std::collections::HashSet<Span>,
    /// A top-level item named `Error` hides the prelude `Error` type (and the natives that use it).
    error_shadowed: bool,
    /// Top-level `const` types, visible to every function body (forward reference) and to later
    /// top-level `const` initializers (in source order).
    global_consts: names::NameMap<Ty>,
    global_const_ids: names::NameMap<SymbolId>,
    /// Lexical scope stack for function-local bindings (parameters + `let`/`var`/`const`).
    scopes: Vec<Scope>,
    /// Return type of the function currently being checked.
    current_ret: Ty,
    /// Greater than zero while checking a `const` initializer (constant-expression context).
    const_depth: u32,
    /// The resolved model being built.
    model: SemanticModel,
    /// Monotonic `SymbolId` counter.
    next_symbol: u32,
    /// Record definitions in declaration order; `records[i]` ↔ `Ty::Record(i)`.
    records: Vec<RecordDef>,
    /// Record name → index into `records` (for name resolution).
    record_index: names::NameMap<u32>,
    /// Declaration span of each record (parallel to `records`), for diagnostics.
    record_spans: Vec<Span>,
    /// Enum definitions in declaration order; `enums[i]` ↔ `Ty::Enum(i)`.
    enums: Vec<EnumDef>,
    /// Enum name → index into `enums` (for name resolution).
    enum_index: names::NameMap<u32>,
    /// Declaration span of each enum (parallel to `enums`), for diagnostics.
    enum_spans: Vec<Span>,
    /// Generic record definitions (A1.3), in declaration order.
    generic_records: Vec<GenericRecordDef>,
    /// Generic-record name → index into `generic_records`.
    generic_record_index: names::NameMap<u32>,
    /// Declaration span of each generic record (parallel to `generic_records`).
    generic_record_spans: Vec<Span>,
    /// Generic enum definitions (A1.3), in declaration order.
    generic_enums: Vec<GenericEnumDef>,
    /// Generic-enum name → index into `generic_enums`.
    generic_enum_index: names::NameMap<u32>,
    /// Declaration span of each generic enum (parallel to `generic_enums`).
    generic_enum_spans: Vec<Span>,
    /// Generic function definitions (A1.3).
    generic_funcs: Vec<GenericFuncDef>,
    /// Generic-function name → index into `generic_funcs`.
    generic_func_index: names::NameMap<u32>,
    /// Precomputed conservative structural cost of each generic declaration (parallel to
    /// `generic_records`/`generic_enums`/`generic_funcs`), computed once after the declarations are built.
    /// A generic construction/call charges this O(1) value (plus its argument count) **before** the
    /// operation, so the pre-work charge never re-traverses the declaration's metadata. For functions the
    /// cost is the **signature** only (params + param_types + return), never the exported body arena.
    generic_record_cost: Vec<u64>,
    generic_enum_cost: Vec<u64>,
    generic_func_cost: Vec<u64>,
    /// Precomputed occurs-check component cost of each enum (parallel to `enums`/`generic_enums`): the
    /// number of variants + the total number of payload components. Lets the occurs-check charge an enum
    /// node's component edges O(1) **before** materializing them, accounting for the variant traversal
    /// (including payload-free variants) without re-summing on every check.
    enum_occurs_cost: Vec<u64>,
    generic_enum_occurs_cost: Vec<u64>,
    /// The parameter bounds of the generic function whose body is currently being checked (empty when not
    /// inside a generic body). `Ty::Param(k)` draws its capabilities from `current_generic_bounds[k]`.
    current_generic_bounds: Vec<crate::identity::CapabilitySet>,
    /// The source names of the current generic body's parameters (parallel to `current_generic_bounds`),
    /// for diagnostics only.
    current_generic_names: Vec<String>,
    /// Concrete generic instantiations (A1.3); `instances[i]` ↔ `Ty::Instance(i)`.
    instances: Vec<InstanceData>,
    /// The semantic instantiation **depth** of each concrete instance (parallel to `instances`):
    /// `1 + the deepest concrete-instance argument's depth`. Lets the L4 depth limit be enforced at the
    /// single concrete-instance creation point, reflecting inference/substitution nesting, not only syntax.
    instance_depths: Vec<u32>,
    /// Structural interning key `(base, args)` → index into `instances`.
    instance_index: HashMap<(GenericBase, Vec<Ty>), u32>,
    /// Ratified generics resource limits.
    generics_limits: crate::generics::GenericsLimits,
    /// Memoized capability derivation: each type's effective `CapabilitySet` is computed once and
    /// cached, so shared DAG descendants are visited once (no exponential re-traversal). Valid only after a
    /// type's structure is final (records/enums after member resolution; instances at creation).
    caps_memo: HashMap<Ty, crate::identity::CapabilitySet>,
    /// True while resolving composite members: capability gating is **deferred** during this phase
    /// because a referenced declaration may not have its members resolved yet (its emptiness is not a valid
    /// empty declaration). Instances interned during this phase are validated by a dedicated later pass.
    in_member_resolution: bool,
    /// Bound checks deferred during member resolution: `(base, args, span)`. Validated once every
    /// declaration's members are resolved, so capability derivation never runs over an incomplete type.
    deferred_bound_checks: Vec<(GenericBase, Vec<Ty>, Span)>,
    /// Generic bases already reported as recursively instantiated (so the member-resolution and the
    /// post-body occurs-check sweeps report each offending base at most once).
    recursive_reported: Vec<GenericBase>,
    /// Body-scoped arena of open generic applications (`Ty::OpenApp(i)` indexes this), with a structural
    /// interning index. Cleared at the start of each generic function body (open apps are body-scoped).
    open_apps: Vec<OpenAppData>,
    open_app_index: HashMap<(GenericBase, Vec<Ty>), u32>,
    /// The semantic nesting **depth** of each open application (parallel to `open_apps`), so the symbolic
    /// universe enforces the same depth limit (L4) as the concrete universe — covering nesting produced by
    /// inference and substitution inside a generic body, not only explicit syntax.
    open_app_depths: Vec<u32>,
    /// Body-scoped arena of open function types (`Ty::OpenFunc(i)` indexes this), with its structural interning
    /// index and per-entry depth (L4); cleared with the open applications at the start of each generic body.
    open_funcs: Vec<FuncTypeData>,
    open_func_index: HashMap<(Vec<Ty>, Ty), u32>,
    open_func_depths: Vec<u32>,
    /// Aggregate count of **generated** `TypeExpr` nodes retained as symbolic open applications, charged
    /// against L5 (`max_type_expr_nodes`). The per-expression node check at declaration resolution bounds
    /// explicit syntax; this bounds the symbolic nodes created by inference/substitution across the module.
    type_expr_nodes: u64,
    /// Set once the L5 retained-node budget is exceeded: symbolic-application creation then fails **closed**.
    type_expr_exhausted: bool,
    /// Deferred symbolic bound-entailment obligations for open-application arguments, validated after
    /// member resolution (so derivation never runs over an incomplete declaration).
    deferred_open_app_checks: Vec<DeferredOpenAppBound>,
    /// Aggregate capability-derivation work charged so far (L9). Every query (including a memoized hit and
    /// every edge traversed) charges this counter, so the total derivation work is
    /// globally bounded, not just per path.
    caps_work: u64,
    /// Set once the capability-derivation budget (L9) is exceeded: derivation then fails **closed** (no
    /// capabilities) and one controlled diagnostic is emitted. An exhausted analysis is never satisfaction.
    caps_exhausted: bool,
    /// Memoizes types **proven finite** by the occurs-check so a shared component graph (DAG) is visited
    /// once, not exponentially re-traversed. A type's finiteness is intrinsic (path-independent), so only
    /// `false` (finite) is cached; a cycle is detected via the on-path set.
    finite_memo: HashMap<Ty, bool>,
    /// Aggregate occurs-check (substitution/traversal) work charged so far (L7).
    subst_work: u64,
    /// Set once the L7 substitution/traversal budget is exceeded: the occurs-check then fails **closed**
    /// (treats the type as potentially infinite / unverifiable) with one controlled diagnostic.
    subst_exhausted: bool,
    /// Aggregate generic-call inference work charged so far (L8). Each generic call charges the size of its
    /// complete inference operation (value parameters scanned + type parameters bound-checked) **before**
    /// doing it, so total inference work across all call sites is globally bounded — not merely bounded
    /// per call by L1.
    infer_work: u64,
    /// Set once the L8 inference-work budget is exceeded: generic-call inference then fails **closed**
    /// (the call resolves to `Ty::Error`) with one controlled diagnostic.
    infer_exhausted: bool,
    /// Interned function types (A2); `func_types[i]` ↔ `Ty::Func(i)`.
    func_types: Vec<FuncTypeData>,
    /// Structural interning key `(params, ret)` → index into `func_types`.
    func_type_index: HashMap<(Vec<Ty>, Ty), u32>,
    /// The nesting depth of each function type (parallel to `func_types`), counted like an application.
    func_type_depths: Vec<u32>,
    /// Every closed type in creation order (instances and function types).
    closed_order: Vec<ClosedTypeRef>,
    /// A4: canonical name and entry flag of each module, in canonical order (single-unit analysis has one entry
    /// module).
    unit_names: Vec<String>,
    unit_is_entry: Vec<bool>,
    /// A4: the module whose maps are swapped in, and whether one is.
    cur_unit: usize,
    unit_entered: bool,
    views: Vec<NameView>,
    /// A4: each module's scope (imports, aliases, exports, wildcard tiers) from [`modules::bind`].
    unit_scopes: Vec<modules::UnitScope>,
    /// A4: each module's own top-level names → whether `pub` (for E0043 on qualified access).
    unit_decls: Vec<HashMap<String, bool>>,
    decl_targets: HashMap<DeclRef, DeclTarget>,
    /// The member tables of the user-declared record and enum members.
    members: members::MemberTables,
    /// A4: the declaring module and visibility of each nominal type, parallel to the tables (the prelude enums are
    /// public).
    record_owner: Vec<(u32, bool)>,
    enum_owner: Vec<(u32, bool)>,
    generic_record_owner: Vec<(u32, bool)>,
    generic_enum_owner: Vec<(u32, bool)>,
    /// A4: per module, which intrinsic prelude types (`Option`, `Result`, `Error`) its strong names shadow, and
    /// whether E0050 was already reported for each.
    shadows_intrinsic: Vec<[bool; 3]>,
    intrinsic_reported: Vec<[bool; 3]>,
    intrinsic_memo: HashMap<(Ty, u8), bool>,
    /// A4: for each closed type examined by the private-in-public check, its first non-public nominal type.
    private_memo: HashMap<Ty, Option<String>>,
    binding_limits: BindingLimits,
    /// A4: name-binding bytes charged so far (by name binding, then by the imported bindings of each kind), and
    /// whether a binding budget ran out (reported once; nothing further is bound).
    binding_bytes: u64,
    binding_exhausted: bool,
    /// A4: per target module and binding phase, its export tables for qualified access, built once and shared by
    /// every module that aliases it.
    qual_tables: HashMap<(usize, u8), QualTables>,
    /// A4: the prelude enum of each constructor shorthand, by the shorthand's node (see [`Self::generic_enum_named`]).
    prelude_ctor_enum: HashMap<NodeId, u32>,
    /// A4: candidates examined by lookups of ambiguous names (charged before the lookup).
    lookup_work: u64,
    lookup_exhausted: bool,
    ambiguity_reported: HashSet<Span>,
}

/// Analyzes a parsed program (M0.2 checks + M0.3 resolved model). Returns the semantic
/// diagnostics and, only when there are no errors, the consumable [`SemanticModel`].
#[must_use]
pub fn analyze(program: &Program) -> Analysis {
    analyze_with_budget(program, DEFAULT_DIAGNOSTIC_BUDGET)
}

/// Analyzes a parsed program under an explicit compilation-wide diagnostic budget.
///
/// The pipeline threads the **remaining** shared budget here so semantic diagnostics draw on the single
/// compilation-wide budget together with the other stages rather than a fresh per-stage budget.
/// `analyze` is the default-budget form.
#[must_use]
pub fn analyze_with_budget(program: &Program, budget: usize) -> Analysis {
    analyze_with_options(program, budget, AnalysisOptions::default())
}

/// Analyzes a parsed program under an explicit diagnostic budget and [`AnalysisOptions`] (the native catalog).
#[must_use]
pub fn analyze_with_options(
    program: &Program,
    budget: usize,
    options: AnalysisOptions,
) -> Analysis {
    let mut a = Analyzer::new(budget, crate::generics::GenericsLimits::DEFAULT);
    a.options = options;
    a.register_natives();
    a.run(program);
    let model = if a.diags.has_errors() {
        None
    } else {
        Some(a.model)
    };
    Analysis {
        diagnostics: a.diags,
        model,
    }
}

/// Analyzes a whole program of several modules (A4): the modules in canonical order (every import target before its
/// importer, the entry module last), each with the import targets the module resolver established. All modules are
/// analyzed into one semantic model: one declaration identity per declaration, however many paths name it.
#[must_use]
pub fn analyze_modules(
    units: &[UnitInput<'_>],
    budget: usize,
    options: AnalysisOptions,
    limits: BindingLimits,
) -> Analysis {
    let mut a = Analyzer::new(budget, crate::generics::GenericsLimits::DEFAULT);
    a.options = options;
    // The limits are validated at this public boundary, before any work, like the resolver validates its own.
    if let Err((limit, value, ceiling)) = limits.validate() {
        a.diags.push(Diagnostic::error(
            Category::Module,
            "M0010",
            format!("unsupported resolution limit `{limit}` = {value} (supported: 1 to {ceiling})"),
            Span::point(0),
        ));
        return Analysis {
            diagnostics: a.diags,
            model: None,
        };
    }
    a.register_natives();
    a.binding_limits = limits;
    a.run_units(units);
    let model = if a.diags.has_errors() {
        None
    } else {
        Some(a.model)
    };
    Analysis {
        diagnostics: a.diags,
        model,
    }
}

/// Analyzes a parsed program, returning only the semantic diagnostics (back-compat helper).
#[must_use]
pub fn analyze_program(program: &Program) -> Diagnostics {
    analyze(program).diagnostics
}

/// Test-only analysis that injects custom generics limits and exposes the final aggregate work counters
/// and the finiteness-cache keys, so resource-safety properties can be asserted **deterministically**
/// (bounded work, fail-closed exhaustion, cache contents) rather than by wall-clock or non-overflow.
#[cfg(test)]
struct TestRun {
    diagnostics: Diagnostics,
    subst_work: u64,
    caps_work: u64,
    infer_work: u64,
    finite_memo_keys: Vec<Ty>,
    instances: usize,
    /// Precomputed signature cost of each generic function (parallel to its declaration order).
    generic_func_costs: Vec<u64>,
    /// Retained open-application arena size of each generic function (its exported `open_apps.len()`).
    generic_func_arena_sizes: Vec<usize>,
    /// Aggregate L5 retained TypeExpr nodes charged (declaration + generated).
    type_expr_nodes: u64,
}

#[cfg(test)]
fn analyze_for_test(program: &Program, limits: crate::generics::GenericsLimits) -> TestRun {
    let mut a = Analyzer::new(DEFAULT_DIAGNOSTIC_BUDGET, limits);
    a.run(program);
    TestRun {
        diagnostics: a.diags,
        subst_work: a.subst_work,
        caps_work: a.caps_work,
        infer_work: a.infer_work,
        finite_memo_keys: a.finite_memo.keys().copied().collect(),
        instances: a.instances.len(),
        generic_func_costs: a.generic_func_cost.clone(),
        generic_func_arena_sizes: a.generic_funcs.iter().map(|f| f.open_apps.len()).collect(),
        type_expr_nodes: a.type_expr_nodes,
    }
}

/// Convenience: lex, parse, and (only if the front end produced no errors) run semantic
/// analysis, returning the source file and the merged diagnostics. Phase gating avoids
/// cascading semantic noise from a malformed parse.
#[must_use]
pub fn check_source(name: impl Into<String>, src: impl Into<String>) -> (SourceFile, Diagnostics) {
    let (sf, parsed) = pura_parser::parse_source(name, src);
    let mut diags = parsed.diagnostics;
    if !diags.has_errors() {
        let sema = analyze_program(&parsed.program);
        for d in sema.items() {
            diags.push(d.clone());
        }
    }
    (sf, diags)
}

impl Analyzer {
    /// Constructs a fresh analyzer with the given diagnostic budget and generics resource limits, the
    /// global scope registered and the native builtins seeded. The generics limits are a parameter so
    /// tests can inject small budgets and exercise the fail-closed exhaustion paths deterministically
    /// (production always uses [`crate::generics::GenericsLimits::DEFAULT`]).
    fn new(budget: usize, generics_limits: crate::generics::GenericsLimits) -> Self {
        let mut a = Analyzer {
            exhaust_work: 0,
            exhaust_exceeded: false,
            exhaust_depth_exceeded: false,
            exhaust_depth: 0,
            exhaust_depth_limit: MAX_EXHAUSTIVENESS_DEPTH,
            exhaust_work_limit: MAX_EXHAUSTIVENESS_WORK,
            closure_limits: ClosureLimits::DEFAULT,
            closure_frames: Vec::new(),
            capture_work: 0,
            capture_work_reported: false,
            closure_bound: HashMap::new(),
            ff_memo: HashMap::new(),
            ff_rejected: std::collections::HashSet::new(),
            expected_fn: None,
            expected_ctor: None,
            expected_coll: None,
            loop_depth: 0,
            ctor_need_memo: std::cell::RefCell::new(HashMap::new()),
            prelude_shorthands: HashMap::new(),
            prelude_enums: Vec::new(),
            generic_enum_emitted: Vec::new(),
            diags: Diagnostics::with_budget(budget),
            functions: names::NameMap::default(),
            func_ids: names::NameMap::default(),
            native_ids: HashMap::new(),
            options: AnalysisOptions::default(),
            catalog: Catalog::EMPTY,
            resource_ok: std::collections::HashSet::new(),
            inst_res: Vec::new(),
            func_res: Vec::new(),
            open_app_res: Vec::new(),
            open_func_res: Vec::new(),
            allow_resource_instance: false,
            resource_position_reported: std::collections::HashSet::new(),
            error_shadowed: false,
            global_consts: names::NameMap::default(),
            global_const_ids: names::NameMap::default(),
            scopes: Vec::new(),
            current_ret: Ty::Unit,
            const_depth: 0,
            model: SemanticModel::default(),
            next_symbol: 0,
            records: Vec::new(),
            record_index: names::NameMap::default(),
            record_spans: Vec::new(),
            enums: Vec::new(),
            enum_index: names::NameMap::default(),
            enum_spans: Vec::new(),
            generic_records: Vec::new(),
            generic_record_index: names::NameMap::default(),
            generic_record_spans: Vec::new(),
            generic_enums: Vec::new(),
            generic_enum_index: names::NameMap::default(),
            generic_enum_spans: Vec::new(),
            generic_funcs: Vec::new(),
            generic_func_index: names::NameMap::default(),
            generic_record_cost: Vec::new(),
            generic_enum_cost: Vec::new(),
            generic_func_cost: Vec::new(),
            enum_occurs_cost: Vec::new(),
            generic_enum_occurs_cost: Vec::new(),
            current_generic_bounds: Vec::new(),
            current_generic_names: Vec::new(),
            instances: Vec::new(),
            instance_depths: Vec::new(),
            instance_index: HashMap::new(),
            generics_limits,
            caps_memo: HashMap::new(),
            in_member_resolution: false,
            deferred_bound_checks: Vec::new(),
            recursive_reported: Vec::new(),
            open_apps: Vec::new(),
            open_app_index: HashMap::new(),
            open_app_depths: Vec::new(),
            open_funcs: Vec::new(),
            open_func_index: HashMap::new(),
            open_func_depths: Vec::new(),
            type_expr_nodes: 0,
            type_expr_exhausted: false,
            deferred_open_app_checks: Vec::new(),
            caps_work: 0,
            caps_exhausted: false,
            finite_memo: HashMap::new(),
            subst_work: 0,
            subst_exhausted: false,
            infer_work: 0,
            infer_exhausted: false,
            func_types: Vec::new(),
            func_type_index: HashMap::new(),
            func_type_depths: Vec::new(),
            closed_order: Vec::new(),
            unit_names: Vec::new(),
            unit_is_entry: Vec::new(),
            cur_unit: 0,
            unit_entered: false,
            views: Vec::new(),
            unit_scopes: Vec::new(),
            unit_decls: Vec::new(),
            decl_targets: HashMap::new(),
            members: members::MemberTables::default(),
            record_owner: Vec::new(),
            enum_owner: Vec::new(),
            generic_record_owner: Vec::new(),
            generic_enum_owner: Vec::new(),
            shadows_intrinsic: Vec::new(),
            intrinsic_reported: Vec::new(),
            intrinsic_memo: HashMap::new(),
            private_memo: HashMap::new(),
            // Single-unit analysis has no module resolver and no binding budget of its own; multi-module analysis
            // sets the resolver's budgets.
            binding_limits: BindingLimits {
                max_binding_work: u64::MAX,
                max_binding_bytes: u64::MAX,
                max_declaration_name_bytes: u64::MAX,
                max_lookup_work: u64::MAX,
            },
            binding_bytes: 0,
            binding_exhausted: false,
            prelude_ctor_enum: HashMap::new(),
            qual_tables: HashMap::new(),
            lookup_work: 0,
            lookup_exhausted: false,
            ambiguity_reported: HashSet::new(),
        };
        a.model.scopes.push(ScopeInfo {
            id: ScopeId(0),
            parent: None,
        });
        a.register_natives();
        a
    }

    fn error(&mut self, code: &'static str, msg: impl Into<String>, span: Span) {
        self.diags
            .push(Diagnostic::error(Category::Semantic, code, msg, span));
    }

    fn warn(&mut self, code: &'static str, msg: impl Into<String>, span: Span) {
        self.diags
            .push(Diagnostic::warning(Category::Semantic, code, msg, span));
    }

    /// Registers the active native catalog (chosen by the analysis options) and its free natives by name, each with
    /// its index in the catalog. Replaces any previous registration.
    ///
    /// A free native is registered only when the analyser can type it: it has no type parameter, no shape names a
    /// type parameter, and every handle type it names belongs to the catalog. Any other free native stays unknown to
    /// programs (a call of it is an unknown function), never typed loosely.
    fn register_natives(&mut self) {
        self.catalog = Catalog::language(self.options.conformance_catalog);
        self.model.catalog = self.catalog;
        self.native_ids.clear();
        for native in self.catalog.functions() {
            let Some(index) = self.catalog.index_of(native) else {
                continue;
            };
            let sig = native.signature();
            let unknown = |s: &Shape| {
                shape_any(s, &|l| match l {
                    Leaf::Handle(h) => self.catalog.handle_id(*h).is_none(),
                    Leaf::Value(v) => self.catalog.value_type_id(*v).is_none(),
                    _ => false,
                }) || shape_has_param(s)
            };
            if !sig.tparams.is_empty() || sig.params.iter().any(unknown) || unknown(&sig.ret) {
                continue;
            }
            self.native_ids.insert(
                native.name(),
                FreeNative {
                    id: NativeId(index),
                    params: sig.params,
                    rest: sig.rest,
                    ret: sig.ret,
                },
            );
        }
    }

    /// The free native named `name`, if the active catalog has one.
    fn native_def(&self, name: &str) -> Option<FreeNative> {
        self.native_ids.get(name).copied()
    }

    /// The semantic type of handle type `h` of the active catalog. The error type when the catalog does not have it,
    /// which no registered native reaches (see [`Analyzer::register_natives`]).
    fn handle_ty(&self, h: HandleType) -> Ty {
        self.catalog.handle_id(h).map_or(Ty::Error, Ty::Handle)
    }

    /// The semantic type of a native leaf.
    fn native_leaf_ty(&self, leaf: Leaf) -> Ty {
        match leaf {
            Leaf::Int => Ty::Int,
            Leaf::Float => Ty::Float,
            Leaf::Bool => Ty::Bool,
            Leaf::Str => Ty::Str,
            Leaf::Unit => Ty::Unit,
            Leaf::Error => Ty::ErrorValue,
            Leaf::Handle(h) => self.handle_ty(h),
            Leaf::Value(v) => self.value_ty(v),
        }
    }

    /// The semantic type of opaque value type `v` of the active catalog; the error type when the catalog does not have
    /// it (no registered native reaches it, see [`Analyzer::register_natives`]).
    fn value_ty(&self, v: ValueType) -> Ty {
        self.catalog.value_type_id(v).map_or(Ty::Error, Ty::Opaque)
    }

    /// The capabilities of opaque value type `id`: exactly the catalog's declaration (none for an id the catalog does
    /// not have — fail closed).
    fn opaque_caps(&self, id: u16) -> crate::identity::CapabilitySet {
        use crate::identity::{Capability, CapabilitySet};
        let Some(v) = self.catalog.value_type_at(id) else {
            return CapabilitySet::EMPTY;
        };
        let caps = v.def().caps;
        let mut out = Vec::with_capacity(4);
        for (c, k) in [
            (Caps::EQ, Capability::Equatable),
            (Caps::HASH, Capability::Hashable),
            (Caps::ORD, Capability::Comparable),
            (Caps::PRINT, Capability::Printable),
        ] {
            if caps.contains(c) {
                out.push(k);
            }
        }
        CapabilitySet::from_slice(&out)
    }

    /// The prelude enum named `name` (`"Option"`/`"Result"`), when this program has it (it is absent when a top-level
    /// item shadows it).
    fn prelude_geid(&self, name: &str) -> Option<u32> {
        self.prelude_enums.iter().copied().find(|&g| {
            self.generic_enums
                .get(g as usize)
                .is_some_and(|e| e.name == name)
        })
    }

    /// The semantic type of a closed shape of a free native's signature: a leaf, a collection type (interned), or the
    /// prelude `Option`/`Result` instance (interned, so it is emitted). When the program shadows the needed prelude
    /// enum the native cannot be used: reported at `span`. A type parameter never reaches here (a free native has none,
    /// see [`Analyzer::register_natives`]); it is the error type.
    fn native_shape_ty(&mut self, name: &str, shape: &Shape, span: Span) -> Ty {
        let (enum_name, args) = match shape {
            Shape::Leaf(l) => return self.native_leaf_ty(*l),
            Shape::Param(_) => return Ty::Error,
            Shape::Coll(c, args) => {
                let mut tys = Vec::with_capacity(args.len());
                for a in *args {
                    tys.push(self.native_shape_ty(name, a, span));
                }
                return self.native_coll_ty(*c, tys, span);
            }
            Shape::Option(a) => ("Option", vec![self.native_shape_ty(name, a, span)]),
            Shape::Result(a, b) => (
                "Result",
                vec![
                    self.native_shape_ty(name, a, span),
                    self.native_shape_ty(name, b, span),
                ],
            ),
        };
        if args.contains(&Ty::Error) {
            return Ty::Error;
        }
        let Some(g) = self.prelude_geid(enum_name) else {
            self.error(
                codes::NOT_CALLABLE,
                format!(
                    "native `{name}` returns the prelude `{enum_name}`, which a declaration in this module shadows"
                ),
                span,
            );
            return Ty::Error;
        };
        self.allow_resource_instance = true;
        let t = self.intern_instance(GenericBase::Enum(g), args, span);
        self.allow_resource_instance = false;
        t
    }

    /// Whether `ty` is resource-bearing: a handle type, or a type mentioning one (instance arguments, function
    /// parameters and returns). O(1): the flag of a composite type was computed when it was created. An unknown index
    /// (never produced by a valid analysis) counts as resource-bearing (fail closed).
    fn resource_bearing(&self, ty: Ty) -> bool {
        match ty {
            Ty::Handle(_) => true,
            Ty::Instance(i) => self.inst_res.get(i as usize).copied().unwrap_or(true),
            Ty::Func(f) => self.func_res.get(f as usize).copied().unwrap_or(true),
            Ty::OpenApp(i) => self.open_app_res.get(i as usize).copied().unwrap_or(true),
            Ty::OpenFunc(f) => self.open_func_res.get(f as usize).copied().unwrap_or(true),
            Ty::Int
            | Ty::Float
            | Ty::Bool
            | Ty::Str
            | Ty::Unit
            | Ty::Record(_)
            | Ty::Enum(_)
            | Ty::Param(_)
            | Ty::ErrorValue
            | Ty::Opaque(_)
            | Ty::Error => false,
        }
    }

    /// Reports a resource-bearing type in a position that would let a resource outlive its `using` scope
    /// (`E0042`): a record field, an enum payload, a function or closure return type, a binding annotation, or a type
    /// argument. Reported once per site.
    fn check_resource_position(&mut self, ty: Ty, what: &str, span: Span) {
        if self.resource_bearing(ty) && self.resource_position_reported.insert(span) {
            self.error(
                codes::RESOURCE_TYPE_POSITION,
                format!(
                    "the native resource type `{}` cannot be used as {what}",
                    self.ty_display(ty)
                ),
                span,
            );
        }
    }

    /// [`Analyzer::check_resource_position`] for a declared (possibly open) slot type: its closed components are checked.
    fn check_field_resource_position(&mut self, f: &FieldTy, what: &str, span: Span) {
        match f {
            FieldTy::Closed(t) => self.check_resource_position(*t, what, span),
            FieldTy::Func(params, ret) => {
                for p in params {
                    self.check_field_resource_position(p, what, span);
                }
                self.check_field_resource_position(ret, what, span);
            }
            FieldTy::App(_, args) => {
                for a in args {
                    self.check_field_resource_position(a, what, span);
                }
            }
            FieldTy::Param(_) => {}
        }
    }

    /// Whether `ty` is a prelude `Result<T, Error>` (the return types in which a fallible cleanup can report its
    /// failure).
    fn is_result_with_error(&self, ty: Ty) -> bool {
        matches!(self.prelude_kind(ty), Some(("Result", args)) if args.get(1) == Some(&Ty::ErrorValue))
    }

    fn fresh_symbol(&mut self) -> SymbolId {
        let id = SymbolId(self.next_symbol);
        self.next_symbol += 1;
        id
    }

    /// Pushes a fresh lexical scope and records it in the scope tree.
    fn push_scope(&mut self) {
        let parent = Some(self.scopes.last().map_or(ScopeId(0), |s| s.id));
        let id = ScopeId(self.model.scopes.len() as u32);
        self.model.scopes.push(ScopeInfo { id, parent });
        self.scopes.push(Scope {
            id,
            bindings: HashMap::new(),
        });
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn run(&mut self, program: &Program) {
        // A4: single-unit analysis has no module resolver, so an import can never be resolved here. Each one is
        // rejected explicitly (never ignored); names it would have imported are then reported as unresolved by the
        // ordinary checks.
        for import in &program.imports {
            self.error(
                codes::IMPORT_WITHOUT_RESOLVER,
                "import declarations need multi-module compilation, which this entry point does not perform",
                import.span,
            );
        }
        let units = [UnitInput {
            canonical: "$entry".to_string(),
            is_entry: true,
            program,
            targets: Vec::new(),
        }];
        self.run_units(&units);
    }

    /// Analyzes a whole program of one or more modules (A4), in canonical order: every target of an import precedes
    /// its importer, and the entry module comes last. All modules share one set of declaration tables; each module
    /// resolves names through its own scope.
    fn run_units(&mut self, units: &[UnitInput<'_>]) {
        self.unit_names = units.iter().map(|u| u.canonical.clone()).collect();
        self.unit_is_entry = units.iter().map(|u| u.is_entry).collect();
        self.views = units.iter().map(|_| NameView::default()).collect();
        self.unit_decls = units
            .iter()
            .map(|u| {
                u.program
                    .items
                    .iter()
                    .map(|it| (modules::item_name(it).name.to_string(), item_is_pub(it)))
                    .collect()
            })
            .collect();
        self.shadows_intrinsic = vec![[false; 3]; units.len()];
        self.intrinsic_reported = vec![[false; 3]; units.len()];
        // (0) Name binding: module scopes, imports, aliases, exports and wildcard tiers (no type is resolved yet).
        let binding = modules::bind(units, self.binding_limits, &mut self.diags);
        self.unit_scopes = binding.scopes;
        self.model.binding_work_used = binding.binding_work;
        self.binding_bytes = binding.binding_bytes;
        self.binding_exhausted = binding.exhausted;
        // (0b) The program-wide names of non-entry declarations, charged before any declaration is registered.
        if !self.charge_declaration_names(units) {
            return;
        }
        // Composite types first: their names must be known to resolve signatures and each other's members.
        for (u, unit) in units.iter().enumerate() {
            self.enter_unit(u);
            self.collect_composite_names(unit.program); // (1) register all record + enum names (+ generic records)
            self.leave_unit();
        }
        self.bind_imported(BindPhase::Types);
        self.register_prelude(units); // (1b) A3: the intrinsic prelude enums, after every user definition
        self.in_member_resolution = true; // (2) defer capability gating until all members are resolved
        for (u, unit) in units.iter().enumerate() {
            self.enter_unit(u);
            self.resolve_composite_members(unit.program); // resolve record fields, enum payloads, generic fields
            self.leave_unit();
        }
        self.in_member_resolution = false;
        // Composite tables are built; precompute the occurs-check component costs now, before the first
        // occurs-check sweep reads them (so the sweep charges enum component edges O(1), no re-traversal).
        self.precompute_occurs_costs();
        self.reject_recursive_composites(); // (3) reject cyclic composite definitions, generic included
        self.reject_infinite_instances(); // (3b) reject recursive generic instantiations (A1.3)
                                          // (3c/3d) gate the instantiations and open-application argument bounds recorded by member resolution, now
                                          // that members are complete.
        self.discharge_deferred_bounds();
        for (u, unit) in units.iter().enumerate() {
            self.enter_unit(u);
            self.collect_functions(unit.program);
            self.leave_unit();
        }
        self.bind_imported(BindPhase::Functions);
        // (3e) Generic-function signatures record open-application obligations too (`fn f<K>(s: Set<K>)`): gate them
        // here, after every signature is collected and before any body is analyzed, so a signature that violates a
        // declared bound is rejected whether or not the function is ever called, and in the same phase as the
        // bound errors of closed signature types.
        self.discharge_deferred_bounds();
        // Generic declarations are now fully built; precompute their structural costs once so later
        // per-construction/per-call resource charges read an O(1) value instead of re-traversing metadata. This
        // runs before the top-level `const` declarations are checked, because a `const` initializer may name a
        // generic construction or call (which is then rejected as a non-constant expression, but only after the
        // tables it consults exist).
        self.precompute_generic_costs();
        // Constants module by module: a module's initializers may name its dependencies' constants, which canonical
        // order has already registered.
        for (u, unit) in units.iter().enumerate() {
            self.bind_imported_unit(u, BindPhase::Consts);
            self.enter_unit(u);
            self.collect_consts(unit.program);
            self.leave_unit();
        }
        for (u, unit) in units.iter().enumerate() {
            self.enter_unit(u);
            self.check_bodies(unit.program);
            self.leave_unit();
        }
        // A second occurs-check sweep now that body analysis has interned any use-site instances (e.g.
        // `Bad<Int>` from a signature/annotation): a recursive generic instantiated only at a use site is
        // rejected at the semantic level. Deduplicated by base.
        self.reject_infinite_instances();
        if let Some(e) = units.iter().position(|u| u.is_entry) {
            self.enter_unit(e);
            self.check_main(units[e].program);
            self.leave_unit();
        }
        self.check_private_in_public(units);
        self.check_members_private_in_public(units);
        // No obligation may outlive the analysis: every deferred bound recorded after the last scheduled discharge is
        // validated here (fail closed), rather than being dropped with the checker.
        self.discharge_deferred_bounds();
        // Publish the composite tables to the model for lowering.
        self.model.record_defs = self.records.clone();
        self.model.enum_defs = self.enums.clone();
        // Publish the resolved generic model: the generic declarations and the frozen concrete
        // instance universe, so lowering consumes the resolved model and never re-infers. `generic_calls`
        // was recorded per node during checking. All tables keep their declaration/interning order so the
        // identities (`GenericBase`/`GenericFuncId`/`Ty::Instance`) index them directly.
        self.model.generic_records = self.generic_records.clone();
        self.model.generic_enums = self.generic_enums.clone();
        self.model.generic_enum_emitted = self.generic_enum_emitted.clone();
        self.model.prelude_enum_ids = self.prelude_enums.clone();
        self.model.generic_funcs = self.generic_funcs.clone();
        self.model.instances = self.instances.clone();
        self.model.func_types = self.func_types.clone();
        self.model.closed_order = self.closed_order.clone();
        self.model.subst_work_used = self.subst_work;
        self.model.lookup_work_used = self.lookup_work;
    }

    /// Registers the intrinsic prelude enums (A3): `Option<T> { None, Some(T) }` and `Result<T, E> { Ok(T), Err(E) }`.
    /// A prelude enum is registered only if no top-level item has its name; it is appended after every user
    /// generic enum, so user definition indices never change, and it is emitted into the module only once used
    /// (`generic_enum_emitted`). A constructor shorthand is available only if its enum is registered and no top-level
    /// item has the shorthand's name. Every top-level item named like a prelude item is reported (warning E0041).
    fn register_prelude(&mut self, units: &[UnitInput<'_>]) {
        // A5 adds the collection type constructors and the `weak` function.
        const PRELUDE_NAMES: [&str; 12] = [
            "Option", "Result", "Some", "None", "Ok", "Err", "Error", "List", "Map", "Set", "Weak",
            "weak",
        ];
        // A module shadows a prelude item with any strong name of that spelling (a declaration or an explicit
        // import, in either namespace), in that module only (A4). A weak name of that spelling is ambiguous with the
        // prelude at use: it also makes the prelude item unavailable there, without shadowing it.
        let shadowed = |sc: &modules::UnitScope, n: &str| {
            sc.types.strong.contains_key(n) || sc.values.strong.contains_key(n)
        };
        let ambiguous = |sc: &modules::UnitScope, n: &str| {
            sc.types.ambiguous.contains_key(n) || sc.values.ambiguous.contains_key(n)
        };
        for (u, unit) in units.iter().enumerate() {
            for import in &unit.program.imports {
                if let pura_ast::ImportKind::Selective(items) = &import.kind {
                    for it in items {
                        let bound = it.alias.as_ref().unwrap_or(&it.name);
                        if PRELUDE_NAMES.contains(&bound.name.as_str()) {
                            self.warn(
                                codes::PRELUDE_SHADOWED,
                                format!(
                                    "`{}` shadows the prelude item of the same name in this module",
                                    bound.name
                                ),
                                bound.span,
                            );
                        }
                    }
                }
            }
            for item in &unit.program.items {
                let name = modules::item_name(item);
                if PRELUDE_NAMES.contains(&name.name.as_str()) {
                    self.warn(
                        codes::PRELUDE_SHADOWED,
                        format!(
                            "`{}` shadows the prelude item of the same name in this module",
                            name.name
                        ),
                        name.span,
                    );
                }
            }
            let sc = &self.unit_scopes[u];
            self.shadows_intrinsic[u] = [
                shadowed(sc, "Option"),
                shadowed(sc, "Result"),
                shadowed(sc, "Error"),
            ];
            let err = shadowed(sc, "Error") || ambiguous(sc, "Error");
            self.views[u].error_shadowed = err;
        }
        type Variants = [(&'static str, Vec<FieldTy>); 2];
        let defs: [(&str, usize, Variants); 2] = [
            (
                "Option",
                1,
                [("None", Vec::new()), ("Some", vec![FieldTy::Param(0)])],
            ),
            (
                "Result",
                2,
                [
                    ("Ok", vec![FieldTy::Param(0)]),
                    ("Err", vec![FieldTy::Param(1)]),
                ],
            ),
        ];
        for (name, nparams, variants) in defs {
            // One intrinsic identity per program, registered when at least one module leaves the name unshadowed.
            if self.unit_scopes.iter().all(|sc| shadowed(sc, name)) {
                continue;
            }
            let geid = self.generic_enums.len() as u32;
            let mut def = GenericEnumDef::new(
                name.to_string(),
                vec![crate::identity::CapabilitySet::EMPTY; nparams],
            );
            def.set_variants(
                variants
                    .iter()
                    .map(|(v, p)| ((*v).to_string(), p.clone()))
                    .collect(),
            );
            self.generic_enums.push(def);
            self.generic_enum_spans.push(Span::point(0));
            self.generic_enum_emitted.push(false);
            self.generic_enum_owner.push((u32::MAX, true));
            self.prelude_enums.push(geid);
            for (u, sc) in self.unit_scopes.iter().enumerate() {
                // A strong name of the enum's spelling shadows the intrinsic type in this module: neither its name nor
                // its constructor shorthands are available there (values of it are E0050).
                if shadowed(sc, name) {
                    continue;
                }
                // A weak name of that spelling makes only the type *name* ambiguous at use (E0047). The constructor
                // shorthands are value names of their own: each stays available unless it is itself shadowed or
                // ambiguous.
                if !ambiguous(sc, name) {
                    self.views[u]
                        .generic_enum_index
                        .insert(name.to_string(), geid);
                }
                for (v, _) in &variants {
                    if !shadowed(sc, v) && !ambiguous(sc, v) {
                        self.views[u].prelude_shorthands.insert(v, geid);
                    }
                }
            }
        }
    }

    // ---- A4: modules ---------------------------------------------------------------------

    /// Swaps the maps of module `u` with the analyzer's current maps.
    fn swap_view(&mut self, u: usize) {
        let mut v = std::mem::take(&mut self.views[u]);
        std::mem::swap(&mut self.functions, &mut v.functions);
        std::mem::swap(&mut self.func_ids, &mut v.func_ids);
        std::mem::swap(&mut self.global_consts, &mut v.global_consts);
        std::mem::swap(&mut self.global_const_ids, &mut v.global_const_ids);
        std::mem::swap(&mut self.record_index, &mut v.record_index);
        std::mem::swap(&mut self.enum_index, &mut v.enum_index);
        std::mem::swap(&mut self.generic_record_index, &mut v.generic_record_index);
        std::mem::swap(&mut self.generic_enum_index, &mut v.generic_enum_index);
        std::mem::swap(&mut self.generic_func_index, &mut v.generic_func_index);
        std::mem::swap(&mut self.prelude_shorthands, &mut v.prelude_shorthands);
        std::mem::swap(&mut self.error_shadowed, &mut v.error_shadowed);
        self.views[u] = v;
    }

    /// Makes module `u` current: its names are now the ones every lookup sees.
    fn enter_unit(&mut self, u: usize) {
        assert!(!self.unit_entered, "a module is already current");
        self.swap_view(u);
        self.cur_unit = u;
        self.unit_entered = true;
    }

    fn leave_unit(&mut self) {
        assert!(self.unit_entered, "no module is current");
        self.swap_view(self.cur_unit);
        self.unit_entered = false;
    }

    /// The program-wide name of a declaration of the current module: the bare name in the entry module, otherwise
    /// `<canonical module name>.<name>`. Distinct modules never produce equal names.
    fn decl_name(&self, name: &str) -> String {
        if self
            .unit_is_entry
            .get(self.cur_unit)
            .copied()
            .unwrap_or(true)
        {
            name.to_string()
        } else {
            qualified_decl_name(&self.unit_names[self.cur_unit], name)
        }
    }

    fn owner(&self, vis: pura_ast::Visibility) -> (u32, bool) {
        (
            u32::try_from(self.cur_unit).unwrap_or(u32::MAX),
            vis == pura_ast::Visibility::Public,
        )
    }

    fn note_decl(&mut self, item: usize, target: DeclTarget) {
        let d = DeclRef {
            unit: u32::try_from(self.cur_unit).unwrap_or(u32::MAX),
            item: u32::try_from(item).unwrap_or(u32::MAX),
        };
        self.decl_targets.insert(d, target);
    }

    /// Binds, in every module, the imported names of the kind `phase` registers.
    fn bind_imported(&mut self, phase: BindPhase) {
        for u in 0..self.unit_scopes.len() {
            self.bind_imported_unit(u, phase);
        }
    }

    /// Binds module `u`'s imported names of one kind: strong imports and re-exports, and resolving weak names. Every
    /// binding is the original declaration's registered identity and shares its interned name; the name's length is
    /// charged (name-binding bytes) before it is hashed into the view. Qualified names `m.x` are not stored: each
    /// module alias is bound to its target's export table of this kind, built once per target ([`Self::qual_tables`]).
    /// A name already bound in the module is kept (a clash was reported by name binding).
    fn bind_imported_unit(&mut self, u: usize, phase: BindPhase) {
        if self.binding_exhausted {
            return;
        }
        let scope = &self.unit_scopes[u];
        let mut binds: Vec<(modules::Name, DeclRef, Span)> = Vec::new();
        for nss in [&scope.types, &scope.values] {
            for (name, (d, site)) in &nss.strong {
                if d.unit as usize != u {
                    binds.push((Rc::clone(name), *d, *site));
                }
            }
            for (name, d) in &nss.weak {
                binds.push((Rc::clone(name), *d, Span::point(0)));
            }
        }
        let aliases: Vec<(modules::Name, usize, Span)> = scope
            .aliases
            .iter()
            .map(|(a, (t, site))| (Rc::clone(a), *t, *site))
            .collect();
        for (name, d, site) in binds {
            let Some(t) = self.decl_targets.get(&d).cloned() else {
                continue; // the declaration itself was rejected
            };
            let kind_matches = matches!(
                (phase, &t),
                (
                    BindPhase::Types,
                    DeclTarget::Record(_)
                        | DeclTarget::Enum(_)
                        | DeclTarget::GenericRecord(_)
                        | DeclTarget::GenericEnum(_)
                ) | (
                    BindPhase::Functions,
                    DeclTarget::Func(..) | DeclTarget::GenericFunc(_)
                ) | (BindPhase::Consts, DeclTarget::Const(..))
            );
            if !kind_matches {
                continue;
            }
            if !self.charge_binding_bytes(name.len() as u64, site) {
                return;
            }
            let view = &mut self.views[u];
            match t {
                DeclTarget::Record(i) => view.record_index.or_insert(name, i),
                DeclTarget::Enum(i) => view.enum_index.or_insert(name, i),
                DeclTarget::GenericRecord(i) => view.generic_record_index.or_insert(name, i),
                DeclTarget::GenericEnum(i) => view.generic_enum_index.or_insert(name, i),
                DeclTarget::Func(fid, sig) => {
                    if !view.func_ids.contains_key(&*name) {
                        view.func_ids.insert(Rc::clone(&name), fid);
                        view.functions.insert(name, sig);
                    }
                }
                DeclTarget::GenericFunc(i) => view.generic_func_index.or_insert(name, i),
                DeclTarget::Const(sym, ty) => {
                    if !view.global_const_ids.contains_key(&*name) {
                        view.global_const_ids.insert(Rc::clone(&name), sym);
                        view.global_consts.insert(name, ty);
                    }
                }
            }
        }
        for (alias, t, site) in aliases {
            let Some(tables) = self.qual_tables(t, phase, site) else {
                return;
            };
            let view = &mut self.views[u];
            match phase {
                BindPhase::Types => {
                    view.record_index
                        .bind_alias(Rc::clone(&alias), tables.record);
                    view.enum_index.bind_alias(Rc::clone(&alias), tables.enums);
                    view.generic_record_index
                        .bind_alias(Rc::clone(&alias), tables.generic_record);
                    view.generic_enum_index
                        .bind_alias(alias, tables.generic_enum);
                }
                BindPhase::Functions => {
                    view.func_ids.bind_alias(Rc::clone(&alias), tables.func_ids);
                    view.functions
                        .bind_alias(Rc::clone(&alias), tables.functions);
                    view.generic_func_index
                        .bind_alias(alias, tables.generic_func);
                }
                BindPhase::Consts => {
                    view.global_const_ids
                        .bind_alias(Rc::clone(&alias), tables.const_ids);
                    view.global_consts.bind_alias(alias, tables.consts);
                }
            }
        }
    }

    /// Module `t`'s export tables of the kinds `phase` binds, for qualified access through a module alias. Built once
    /// per target and phase (its export names' lengths charged as name-binding bytes before they are hashed) and
    /// shared by every importer; `None` once a binding budget is exhausted.
    fn qual_tables(&mut self, t: usize, phase: BindPhase, site: Span) -> Option<QualTables> {
        let key = (t, phase as u8);
        if let Some(tables) = self.qual_tables.get(&key) {
            return Some(tables.clone());
        }
        let exports: Vec<(modules::Name, DeclRef)> = {
            let sc = &self.unit_scopes[t];
            sc.types
                .exports
                .iter()
                .chain(sc.values.exports.iter())
                .map(|(n, d)| (Rc::clone(n), *d))
                .collect()
        };
        let bytes = exports
            .iter()
            .fold(0u64, |acc, (n, _)| acc.saturating_add(n.len() as u64));
        if !self.charge_binding_bytes(bytes, site) {
            return None;
        }
        let mut record = HashMap::new();
        let mut enums = HashMap::new();
        let mut generic_record = HashMap::new();
        let mut generic_enum = HashMap::new();
        let mut func_ids = HashMap::new();
        let mut functions = HashMap::new();
        let mut generic_func = HashMap::new();
        let mut const_ids = HashMap::new();
        let mut consts = HashMap::new();
        for (name, d) in exports {
            match (phase, self.decl_targets.get(&d)) {
                (BindPhase::Types, Some(DeclTarget::Record(i))) => {
                    record.insert(name, *i);
                }
                (BindPhase::Types, Some(DeclTarget::Enum(i))) => {
                    enums.insert(name, *i);
                }
                (BindPhase::Types, Some(DeclTarget::GenericRecord(i))) => {
                    generic_record.insert(name, *i);
                }
                (BindPhase::Types, Some(DeclTarget::GenericEnum(i))) => {
                    generic_enum.insert(name, *i);
                }
                (BindPhase::Functions, Some(DeclTarget::Func(fid, sig))) => {
                    func_ids.insert(Rc::clone(&name), *fid);
                    functions.insert(name, Rc::clone(sig));
                }
                (BindPhase::Functions, Some(DeclTarget::GenericFunc(i))) => {
                    generic_func.insert(name, *i);
                }
                (BindPhase::Consts, Some(DeclTarget::Const(sym, ty))) => {
                    const_ids.insert(Rc::clone(&name), *sym);
                    consts.insert(name, *ty);
                }
                _ => {}
            }
        }
        let tables = QualTables {
            record: Rc::new(record),
            enums: Rc::new(enums),
            generic_record: Rc::new(generic_record),
            generic_enum: Rc::new(generic_enum),
            func_ids: Rc::new(func_ids),
            functions: Rc::new(functions),
            generic_func: Rc::new(generic_func),
            const_ids: Rc::new(const_ids),
            consts: Rc::new(consts),
        };
        self.qual_tables.insert(key, tables.clone());
        Some(tables)
    }

    /// Preflight of the program-wide declaration names (A4): for every declaration of a non-entry module, the length of
    /// `<canonical module name>.<name>` times the copies the pipeline materializes ([`modules::declaration_name_copies`]),
    /// summed with checked arithmetic and compared with the limit before any declaration is registered. Reads lengths
    /// only; nothing is materialized. An excess (or an overflow) is `module:M0008`, reported at the first declaration
    /// that crosses the limit, and stops the analysis.
    fn charge_declaration_names(&mut self, units: &[UnitInput<'_>]) -> bool {
        let limit = self.binding_limits.max_declaration_name_bytes;
        let mut total: u64 = 0;
        for unit in units.iter().filter(|u| !u.is_entry) {
            let prefix = (unit.canonical.len() as u64).saturating_add(1);
            // Each declaration with its name length and copies: every item, then (at the type's position) each
            // member function, whose program-wide name is `<module>.Type::member`.
            let decls = unit.program.items.iter().flat_map(|item| {
                let name = modules::item_name(item);
                let members: &[pura_ast::MemberDecl] = match item {
                    Item::Record(r) => &r.members,
                    Item::Enum(e) => &e.members,
                    _ => &[],
                };
                std::iter::once((
                    name,
                    name.name.len() as u64,
                    modules::declaration_name_copies(item),
                ))
                .chain(members.iter().map(move |m| {
                    let len = (name.name.len() as u64)
                        .saturating_add(2)
                        .saturating_add(m.func.name.name.len() as u64);
                    (&m.func.name, len, modules::function_name_copies(&m.func))
                }))
            });
            for (name, len, copies) in decls {
                let cost = prefix.checked_add(len).and_then(|q| q.checked_mul(copies));
                match cost.and_then(|c| total.checked_add(c)) {
                    Some(t) if t <= limit => total = t,
                    _ => {
                        self.diags.push(Diagnostic::error(
                            Category::Module,
                            modules::codes::RESOLUTION_LIMIT,
                            format!(
                                "module resolution limit exceeded: declaration-name bytes (at most {limit})"
                            ),
                            name.span,
                        ));
                        return false;
                    }
                }
            }
        }
        self.model.declaration_name_bytes_used = total;
        true
    }

    /// Charges name-binding bytes before the operation; the first excess is reported once (`module:M0008`) and nothing
    /// further is bound.
    fn charge_binding_bytes(&mut self, bytes: u64, span: Span) -> bool {
        if self.binding_exhausted {
            return false;
        }
        match self.binding_bytes.checked_add(bytes) {
            Some(b) if b <= self.binding_limits.max_binding_bytes => {
                self.binding_bytes = b;
                self.model.binding_bytes_used = b;
                true
            }
            _ => {
                self.binding_exhausted = true;
                self.diags.push(Diagnostic::error(
                    Category::Module,
                    modules::codes::RESOLUTION_LIMIT,
                    format!(
                        "module resolution limit exceeded: name-binding bytes (at most {})",
                        self.binding_limits.max_binding_bytes
                    ),
                    span,
                ));
                false
            }
        }
    }

    /// Reports why `name` does not resolve when the module system explains it, returning whether it did: a qualified
    /// name naming a private (E0043) or missing (E0044) item, a name ambiguous at use (E0047, its candidate lookup
    /// charged first), or a module alias used where a value or type is expected.
    fn name_failure(&mut self, name: &str, span: Span, ns: Ns) -> bool {
        let Some(scope) = self.unit_scopes.get(self.cur_unit) else {
            return false;
        };
        if let Some((m, member)) = name.split_once('.') {
            if let Some(&(t, _)) = scope.aliases.get(m) {
                let exported = self.unit_scopes[t].types.exports.contains_key(member)
                    || self.unit_scopes[t].values.exports.contains_key(member);
                if exported {
                    // A public item of the other kind (a function where a constant or a type is expected, …): the
                    // caller reports its own diagnostic.
                    return false;
                }
                let target = &self.unit_names[t];
                let (code, msg) = if self.unit_decls[t].contains_key(member) {
                    (
                        modules::codes::PRIVATE_DECL,
                        format!("`{member}` is private to module `{target}`"),
                    )
                } else {
                    (
                        modules::codes::UNKNOWN_EXPORT,
                        format!("module `{target}` has no public item `{member}`"),
                    )
                };
                self.error(code, msg, span);
                return true;
            }
        }
        if let Some(cands) = scope.ns(ns).ambiguous.get(name).cloned() {
            if !self.charge_lookup_work(cands.len() as u64, span) {
                return true;
            }
            if self.ambiguity_reported.insert(span) {
                let mut shown: Vec<String> = cands
                    .iter()
                    .map(|c| match c {
                        // The listed copies are presented within the diagnostic name budget; the name itself is
                        // written at the use and shown as written.
                        Candidate::Decl(d) => format!(
                            "`{}` from `{}`",
                            pura_diagnostics::presented(name),
                            self.unit_names[d.unit as usize]
                        ),
                        Candidate::Prelude => {
                            format!("`{}` from the prelude", pura_diagnostics::presented(name))
                        }
                    })
                    .collect();
                shown.sort();
                let more = shown.len().saturating_sub(MD_CANDIDATES);
                shown.truncate(MD_CANDIDATES);
                let mut list = shown.join(", ");
                if more > 0 {
                    list.push_str(&format!(", … and {more} more"));
                }
                self.error(
                    modules::codes::AMBIGUOUS_NAME,
                    format!(
                        "`{name}` is ambiguous here: {list}; import it explicitly or qualify it"
                    ),
                    span,
                );
            }
            return true;
        }
        if scope.aliases.contains_key(name) {
            let what = match ns {
                Ns::Type => "a type",
                Ns::Value => "a value",
            };
            self.error(
                codes::UNRESOLVED_NAME,
                format!("`{name}` is a module alias, not {what}; name one of its items as `{name}.<item>`"),
                span,
            );
            return true;
        }
        false
    }

    /// Charges ambiguous-lookup work before the lookup; the first excess is reported once and fails closed.
    fn charge_lookup_work(&mut self, units: u64, span: Span) -> bool {
        if self.lookup_exhausted {
            return false;
        }
        match self.lookup_work.checked_add(units) {
            Some(w) if w <= self.binding_limits.max_lookup_work => {
                self.lookup_work = w;
                true
            }
            _ => {
                self.lookup_exhausted = true;
                self.diags.push(Diagnostic::error(
                    Category::Module,
                    modules::codes::RESOLUTION_LIMIT,
                    format!(
                        "module resolution limit exceeded: ambiguous-name lookup work (at most {})",
                        self.binding_limits.max_lookup_work
                    ),
                    span,
                ));
                false
            }
        }
    }

    /// E0050 (A4): in a module whose strong names shadow the intrinsic prelude type `Option`, `Result` or `Error`, a
    /// value whose resolved type contains that intrinsic type is rejected, at the first such site in source order.
    fn check_intrinsic_use(&mut self, ty: Ty, span: Span) {
        let u = self.cur_unit;
        let Some(sh) = self.shadows_intrinsic.get(u).copied() else {
            return;
        };
        for (k, name) in ["Option", "Result", "Error"].into_iter().enumerate() {
            if !sh[k] || self.intrinsic_reported[u][k] || !self.ty_contains_intrinsic(ty, k as u8) {
                continue;
            }
            self.intrinsic_reported[u][k] = true;
            self.error(
                modules::codes::INTRINSIC_IN_SHADOWING_MODULE,
                format!(
                    "a value of the prelude type `{name}` (here `{}`) cannot appear in this module, which declares or \
                     imports its own `{name}`",
                    self.ty_display(ty)
                ),
                span,
            );
        }
    }

    /// The component types of a type: type arguments and function-type components. Nominal records and enums
    /// have none (their members are separate declarations).
    fn type_components(&self, t: Ty) -> Vec<Ty> {
        match t {
            Ty::Instance(i) => self
                .instances
                .get(i as usize)
                .map(|d| d.args.clone())
                .unwrap_or_default(),
            Ty::OpenApp(i) => self
                .open_apps
                .get(i as usize)
                .map(|d| d.args.clone())
                .unwrap_or_default(),
            Ty::Func(i) => self
                .func_types
                .get(i as usize)
                .map(|f| f.params.iter().copied().chain([f.ret]).collect())
                .unwrap_or_default(),
            Ty::OpenFunc(i) => self
                .open_funcs
                .get(i as usize)
                .map(|f| f.params.iter().copied().chain([f.ret]).collect())
                .unwrap_or_default(),
            _ => Vec::new(),
        }
    }

    /// Whether the type itself (not its components) is the intrinsic prelude type `k`.
    fn is_intrinsic_node(&self, t: Ty, k: u8) -> bool {
        let base = match t {
            Ty::ErrorValue => return k == 2,
            Ty::Instance(i) => self.instances.get(i as usize).map(|d| d.base),
            Ty::OpenApp(i) => self.open_apps.get(i as usize).map(|d| d.base),
            _ => None,
        };
        let Some(GenericBase::Enum(g)) = base else {
            return false;
        };
        if !self.prelude_enums.contains(&g) {
            return false;
        }
        let n = self.generic_enums[g as usize].name.as_str();
        (k == 0 && n == "Option") || (k == 1 && n == "Result")
    }

    /// Whether `ty` contains the intrinsic prelude type `k` (0 `Option`, 1 `Result`, 2 `Error`) through its type
    /// arguments or function components. Iterative post-order with every closed node memoized, so a shared component
    /// is examined once per program; body-scoped open types are memoized only for this query (their indices are
    /// reused by the next generic body).
    fn ty_contains_intrinsic(&mut self, ty: Ty, k: u8) -> bool {
        if let Some(&r) = self.intrinsic_memo.get(&(ty, k)) {
            return r;
        }
        let is_open = |t: Ty| matches!(t, Ty::OpenApp(_) | Ty::OpenFunc(_) | Ty::Param(_));
        let mut local: HashMap<Ty, bool> = HashMap::new();
        let mut expanded: HashSet<Ty> = HashSet::new();
        let mut stack = vec![(ty, false)];
        while let Some((t, done)) = stack.pop() {
            let known = |a: &Self, local: &HashMap<Ty, bool>, t: Ty| {
                a.intrinsic_memo
                    .get(&(t, k))
                    .or_else(|| local.get(&t))
                    .copied()
            };
            if known(self, &local, t).is_some() {
                continue;
            }
            let comps = self.type_components(t);
            if !done {
                if !expanded.insert(t) {
                    continue; // already in progress (cannot happen for interned types; guards termination)
                }
                stack.push((t, true));
                for c in comps {
                    if known(self, &local, c).is_none() {
                        stack.push((c, false));
                    }
                }
                continue;
            }
            let r = self.is_intrinsic_node(t, k)
                || comps
                    .iter()
                    .any(|c| known(self, &local, *c).unwrap_or(false));
            if is_open(t) {
                local.insert(t, r);
            } else {
                self.intrinsic_memo.insert((t, k), r);
            }
        }
        self.intrinsic_memo
            .get(&(ty, k))
            .or_else(|| local.get(&ty))
            .copied()
            .unwrap_or(false)
    }

    /// E0045 (A4): every `pub` declaration's resolved signature (parameter and return types, a constant's
    /// inferred type, field and payload types, and every nested type argument and function-type component) may only
    /// mention public nominal types.
    fn check_private_in_public(&mut self, units: &[UnitInput<'_>]) {
        for (u, unit) in units.iter().enumerate() {
            for (i, item) in unit.program.items.iter().enumerate() {
                if !item_is_pub(item) {
                    continue;
                }
                let d = DeclRef {
                    unit: u as u32,
                    item: i as u32,
                };
                let Some(target) = self.decl_targets.get(&d).cloned() else {
                    continue;
                };
                let mut tys: Vec<Ty> = Vec::new();
                let mut fields: Vec<FieldTy> = Vec::new();
                match target {
                    // A private field may have a non-public type: only the declaring module can name it.
                    DeclTarget::Record(r) => {
                        let def = &self.records[r as usize];
                        tys.extend(
                            def.fields()
                                .iter()
                                .enumerate()
                                .filter(|&(k, _)| !def.field_is_private(k))
                                .map(|(_, f)| f.1),
                        );
                    }
                    DeclTarget::Enum(e) => {
                        for v in self.enums[e as usize].variants() {
                            tys.extend(v.payloads.iter().copied());
                        }
                    }
                    DeclTarget::GenericRecord(g) => {
                        let def = &self.generic_records[g as usize];
                        fields.extend(
                            def.fields()
                                .iter()
                                .enumerate()
                                .filter(|&(k, _)| !def.field_is_private(k))
                                .map(|(_, f)| f.1.clone()),
                        );
                    }
                    DeclTarget::GenericEnum(g) => {
                        for (_, ps) in self.generic_enums[g as usize].variants() {
                            fields.extend(ps.iter().cloned());
                        }
                    }
                    DeclTarget::Func(_, sig) => {
                        tys.extend(sig.params.iter().copied());
                        tys.push(sig.ret);
                    }
                    DeclTarget::GenericFunc(g) => {
                        let f = &self.generic_funcs[g as usize];
                        fields.extend(f.param_types.iter().cloned());
                        fields.push(f.ret.clone());
                    }
                    DeclTarget::Const(_, ty) => tys.push(ty),
                }
                // Flatten the open field types into their closed leaves and nominal bases.
                let mut bases: Vec<GenericBase> = Vec::new();
                while let Some(f) = fields.pop() {
                    match f {
                        FieldTy::Param(_) => {}
                        FieldTy::Closed(t) => tys.push(t),
                        FieldTy::App(b, args) => {
                            bases.push(b);
                            fields.extend(args);
                        }
                        FieldTy::Func(ps, r) => {
                            fields.extend(ps);
                            fields.push(*r);
                        }
                    }
                }
                if let Some(private) = self.first_private_nominal(&tys, &bases) {
                    let name = modules::item_name(item);
                    self.error(
                        modules::codes::PRIVATE_IN_PUBLIC,
                        format!(
                            "public `{}` exposes the non-public type `{private}`",
                            name.name
                        ),
                        name.span,
                    );
                }
            }
        }
    }

    /// The first non-public nominal type reachable from `tys` (through type arguments and function components) or
    /// among `bases`, by name. Every closed type's answer is memoized (post-order), so a component shared by many
    /// public signatures is examined once per program.
    fn first_private_nominal(&mut self, tys: &[Ty], bases: &[GenericBase]) -> Option<String> {
        for b in bases {
            if let Some(n) = self.private_base(*b) {
                return Some(n);
            }
        }
        for &root in tys {
            let mut stack = vec![(root, false)];
            let mut expanded: HashSet<Ty> = HashSet::new();
            while let Some((t, done)) = stack.pop() {
                if self.private_memo.contains_key(&t) {
                    continue;
                }
                let comps = self.type_components(t);
                if !done {
                    if !expanded.insert(t) {
                        continue;
                    }
                    stack.push((t, true));
                    for c in comps {
                        if !self.private_memo.contains_key(&c) {
                            stack.push((c, false));
                        }
                    }
                    continue;
                }
                let own = match t {
                    Ty::Record(r) if !self.record_owner[r as usize].1 => {
                        Some(self.records[r as usize].name.clone())
                    }
                    Ty::Enum(e) if !self.enum_owner[e as usize].1 => {
                        Some(self.enums[e as usize].name.clone())
                    }
                    Ty::Instance(i) => self.private_base(self.instances[i as usize].base),
                    _ => None,
                };
                let r = own.or_else(|| {
                    comps
                        .iter()
                        .find_map(|c| self.private_memo.get(c).cloned().flatten())
                });
                self.private_memo.insert(t, r);
            }
            if let Some(Some(n)) = self.private_memo.get(&root) {
                return Some(n.clone());
            }
        }
        None
    }

    fn private_base(&self, b: GenericBase) -> Option<String> {
        match b {
            GenericBase::Record(g) => (!self.generic_record_owner[g as usize].1)
                .then(|| self.generic_records[g as usize].name.clone()),
            GenericBase::Enum(g) => (!self.generic_enum_owner[g as usize].1)
                .then(|| self.generic_enums[g as usize].name.clone()),
            GenericBase::Coll(_) => None,
        }
    }

    /// The capability bounds of a generic base's type parameters (a collection's are checked by
    /// [`Analyzer::check_coll_args`], which also checks well-formedness; here: none).
    fn base_bounds(&self, base: GenericBase) -> Vec<crate::identity::CapabilitySet> {
        match base {
            GenericBase::Record(r) => self.generic_records[r as usize].params.clone(),
            GenericBase::Enum(e) => self.generic_enums[e as usize].params.clone(),
            GenericBase::Coll(k) => vec![crate::identity::CapabilitySet::EMPTY; k.arity()],
        }
    }

    /// The source name of a generic base.
    fn base_name(&self, base: GenericBase) -> String {
        match base {
            GenericBase::Record(r) => self.generic_records[r as usize].name.clone(),
            GenericBase::Enum(e) => self.generic_enums[e as usize].name.clone(),
            GenericBase::Coll(k) => k.name().to_string(),
        }
    }

    /// The open slot types of a generic base (substituted with an application's arguments to get its components):
    /// a record's fields, every variant payload of an enum, and a collection's type arguments.
    fn base_slots(&self, base: GenericBase) -> Vec<FieldTy> {
        match base {
            GenericBase::Record(r) => self.generic_records[r as usize]
                .fields()
                .iter()
                .map(|(_, f)| f.clone())
                .collect(),
            GenericBase::Enum(e) => self.generic_enums[e as usize]
                .variants()
                .iter()
                .flat_map(|(_, payloads)| payloads.iter().cloned())
                .collect(),
            GenericBase::Coll(k) => (0..k.arity() as u32).map(FieldTy::Param).collect(),
        }
    }

    /// The collection constructor of a type, if it is a collection or weak type (closed or open).
    fn coll_kind_of(&self, ty: Ty) -> Option<CollKind> {
        let base = match ty {
            Ty::Instance(i) => self.instances.get(i as usize)?.base,
            Ty::OpenApp(j) => self.open_apps.get(j as usize)?.base,
            _ => return None,
        };
        match base {
            GenericBase::Coll(k) => Some(k),
            _ => None,
        }
    }

    /// The collection constructor and type arguments of a type, if it is a collection or weak type.
    fn coll_parts(&self, ty: Ty) -> Option<(CollKind, Vec<Ty>)> {
        let (base, args) = match ty {
            Ty::Instance(i) => {
                let d = self.instances.get(i as usize)?;
                (d.base, d.args.clone())
            }
            Ty::OpenApp(j) => {
                let d = self.open_apps.get(j as usize)?;
                (d.base, d.args.clone())
            }
            _ => return None,
        };
        match base {
            GenericBase::Coll(k) => Some((k, args)),
            _ => None,
        }
    }

    /// Checks a collection application's type arguments (E0031): a map key and a set element are `Hashable`;
    /// a weak reference's target is a collection type. Returns whether they are admissible.
    fn check_coll_args(&mut self, k: CollKind, args: &[Ty], span: Span) -> bool {
        use crate::identity::Capability;
        let mut ok = true;
        // A native resource never lives in a collection.
        for &a in args {
            if a != Ty::Error && self.resource_bearing(a) {
                self.error(
                    codes::RESOURCE_TYPE_POSITION,
                    format!(
                        "a native resource type cannot be a type argument of `{}` (`{}`)",
                        k.name(),
                        self.ty_display(a)
                    ),
                    span,
                );
                ok = false;
            }
        }
        match k {
            CollKind::Map | CollKind::Set => {
                let a = args[0];
                if a != Ty::Error && !self.ty_capabilities(a).contains(Capability::Hashable) {
                    self.error(
                        codes::GENERICS_SEMA_PENDING,
                        format!(
                            "type argument `{}` of `{}` must be Hashable (it is used as a {})",
                            self.ty_display(a),
                            k.name(),
                            if k == CollKind::Map {
                                "key"
                            } else {
                                "set element"
                            }
                        ),
                        span,
                    );
                    ok = false;
                }
            }
            CollKind::Weak => {
                let a = args[0];
                if a != Ty::Error
                    && !matches!(
                        self.coll_kind_of(a),
                        Some(CollKind::List | CollKind::Map | CollKind::Set)
                    )
                {
                    self.error(
                        codes::GENERICS_SEMA_PENDING,
                        format!(
                            "`Weak<{}>`: a weak reference's target must be a `List`, `Map` or `Set` type",
                            self.ty_display(a)
                        ),
                        span,
                    );
                    ok = false;
                }
            }
            CollKind::List => {}
        }
        ok
    }

    /// Marks a generic base as emitted: every type with that base (concrete instance or open application) is
    /// interned through [`Analyzer::intern_instance`] or [`Analyzer::intern_open_app`], so a prelude enum is emitted
    /// exactly when some type of it exists (central demand-materialization invariant).
    fn mark_emitted(&mut self, base: GenericBase) {
        if let GenericBase::Enum(g) = base {
            if let Some(e) = self.generic_enum_emitted.get_mut(g as usize) {
                *e = true;
            }
        }
    }

    /// The prelude enum denoted at this point by the constructor shorthand `name` (`Some`, `None`, `Ok`, `Err`): the
    /// shorthand must be available and the name must resolve to nothing else — no local, parameter, enclosing
    /// binding, top-level `const`, function, generic function or native (the prelude is the outermost scope). A pure
    /// lookup.
    fn prelude_shorthand(&self, name: &str) -> Option<u32> {
        let geid = *self.prelude_shorthands.get(name)?;
        if self.lookup(name).is_some()
            || self.functions.contains_key(name)
            || self.generic_func_index.contains_key(name)
            || self.native_def(name).is_some()
        {
            return None;
        }
        Some(geid)
    }

    /// If `ty` is a prelude `Option` or `Result` (a concrete instance or an open application), its name and type
    /// arguments. Identity is the prelude declaration, never a user type with the same name.
    fn prelude_kind(&self, ty: Ty) -> Option<(&'static str, Vec<Ty>)> {
        let (base, args) = match ty {
            Ty::Instance(i) => {
                let d = self.instances.get(i as usize)?;
                (d.base, d.args.clone())
            }
            Ty::OpenApp(j) => {
                let d = self.open_apps.get(j as usize)?;
                (d.base, d.args.clone())
            }
            _ => return None,
        };
        let GenericBase::Enum(g) = base else {
            return None;
        };
        if !self.prelude_enums.contains(&g) {
            return None;
        }
        match self.generic_enums.get(g as usize)?.name.as_str() {
            "Option" => Some(("Option", args)),
            "Result" => Some(("Result", args)),
            _ => None,
        }
    }

    /// Types `expr?`: the operand must be a prelude `Result<T, E>` or `Option<T>`; the enclosing function or closure
    /// must return a prelude `Result` with the identical error type `E` (for a `Result` operand) or a prelude `Option`
    /// (for an `Option` operand). The expression has type `T`; on failure it exits the enclosing function or closure.
    /// There is no implicit conversion of any kind.
    fn infer_try(&mut self, id: NodeId, inner: &Expr, span: Span) -> Ty {
        let ty = self.infer_expr(inner);
        if self.closure_frames.last().is_some_and(|f| f.is_defer) {
            self.error(
                codes::DEFER_CONTROL,
                "the `?` operator cannot leave a `defer` body; handle the value inside it (e.g. with `match`)",
                span,
            );
            return Ty::Error;
        }
        if self.const_depth > 0 {
            self.error(
                codes::NON_CONST,
                "the `?` operator is not a constant expression",
                span,
            );
            return Ty::Error;
        }
        if ty == Ty::Error {
            return Ty::Error;
        }
        let Some((kind, args)) = self.prelude_kind(ty) else {
            self.error(
                codes::TRY_OPERAND,
                format!(
                    "the `?` operator needs a `Result` or `Option` operand, found `{}`",
                    self.ty_display(ty)
                ),
                span,
            );
            return Ty::Error;
        };
        let ret = self.current_ret;
        if ret == Ty::Error {
            return Ty::Error;
        }
        let compatible = match (kind, self.prelude_kind(ret)) {
            ("Result", Some(("Result", rargs))) => rargs.get(1) == args.get(1),
            ("Option", Some(("Option", _))) => true,
            _ => false,
        };
        if !compatible {
            let why = match kind {
                "Result" => format!(
                    "a `Result` operand can only propagate from a function or closure returning `Result<…, {}>`",
                    args.get(1).map_or_else(String::new, |e| self.ty_display(*e))
                ),
                _ => "an `Option` operand can only propagate from a function or closure returning `Option<…>`"
                    .to_string(),
            };
            self.error(
                codes::TRY_CONTEXT,
                format!(
                    "the `?` operator cannot be used here: {why}, but the return type is `{}`",
                    self.ty_display(ret)
                ),
                span,
            );
            return Ty::Error;
        }
        self.model.try_returns.insert(id, ret);
        args.first().copied().unwrap_or(Ty::Error)
    }

    /// Types a prelude constructor shorthand (`Some(x)`, `None`, `Ok(x)`, `Err(e)`) exactly as the qualified
    /// constructor of its prelude enum without type arguments (`Option::Some(x)`), including expected-type
    /// completion, and records the node for lowering.
    fn infer_prelude_ctor(&mut self, id: NodeId, variant: &Ident, args: &[Expr], geid: u32) -> Ty {
        self.charge_closure_lookup(variant.span);
        self.model.prelude_ctors.insert(id);
        let enum_name = Ident {
            id: variant.id,
            name: self.generic_enums[geid as usize].name.clone().into(),
            span: variant.span,
        };
        // The shorthand denotes the prelude enum by identity: the constructor path resolves this synthesized name
        // through its node, never by looking the spelling up (in a module where a wildcard-imported type of the same
        // spelling makes the *type name* ambiguous, the shorthand still has one candidate).
        self.prelude_ctor_enum.insert(variant.id, geid);
        self.infer_enum_ctor(&enum_name, &[], variant, args)
    }

    /// Reports that the type name of an enum path (`Name::Variant`, in a constructor or a pattern) does not name an
    /// enum: a record, a name the module system explains (private, missing or ambiguous), or no enum type at all.
    fn report_not_an_enum(&mut self, enum_name: &Ident) {
        // Distinguish "not an enum at all" from "exists but is a record" for a clearer message.
        let msg = if self.record_index.contains_key(&enum_name.name) {
            format!("`{}` is a record, not an enum", enum_name.name)
        } else {
            if self.name_failure(&enum_name.name, enum_name.span, Ns::Type) {
                return;
            }
            format!("`{}` is not an enum type", enum_name.name)
        };
        self.error(codes::ENUM_SHAPE, msg, enum_name.span);
    }

    /// Checks the type name of a qualified variant pattern `Type::Variant…` against the scrutinee type `ety`: `Type`
    /// must resolve, as a constructor's enum name does, to an enum, and to the scrutinee's own enum — the same
    /// declaration, not merely the same spelling (a generic enum's arguments come from the scrutinee and are not
    /// written in a pattern). Reports and returns `false` otherwise. A scrutinee that is not an enum (or already in
    /// error) is left to the variant lookup, which reports it once.
    fn pattern_qualifier_matches(&mut self, enum_name: &Ident, ety: Ty) -> bool {
        // (generic?, index) of the named enum, resolved exactly as for a constructor.
        let named = if let Some(g) = self.generic_enum_named(enum_name) {
            (true, g)
        } else if let Some(&e) = self.enum_index.get(&enum_name.name) {
            (false, e)
        } else {
            self.report_not_an_enum(enum_name);
            return false;
        };
        let generic_base = |b: GenericBase| match b {
            GenericBase::Enum(ge) => Some((true, ge)),
            _ => None,
        };
        let scrutinee = match ety {
            Ty::Enum(e) => Some((false, e)),
            Ty::Instance(id) => generic_base(self.instances[id as usize].base),
            Ty::OpenApp(j) => self
                .open_apps
                .get(j as usize)
                .and_then(|d| generic_base(d.base)),
            _ => None,
        };
        match scrutinee {
            Some(s) if s != named => {
                self.error(
                    codes::MATCH_PATTERN,
                    format!(
                        "pattern names enum `{}`, but the scrutinee has type `{}`",
                        enum_name.name,
                        self.ty_display(ety)
                    ),
                    enum_name.span,
                );
                false
            }
            _ => true,
        }
    }

    /// The generic enum an enum constructor names: the prelude enum for a constructor shorthand (by identity, recorded
    /// on the shorthand's node), otherwise the enum its spelling denotes in the current module.
    fn generic_enum_named(&self, enum_name: &Ident) -> Option<u32> {
        if let Some(&g) = self.prelude_ctor_enum.get(&enum_name.id) {
            return Some(g);
        }
        self.generic_enum_index.get(&enum_name.name).copied()
    }

    /// Whether the constructor expression `e` needs its expected type (A3 expected-type completion): it is an enum
    /// constructor without type arguments (qualified, or a prelude shorthand) whose variant leaves some type
    /// parameter unfixed by a bare-parameter payload, or one of whose payloads needs it. Constructors that do not
    /// need it keep the inherited typing path exactly (same inference order, same interning order). Memoized by
    /// node, so a nested constructor chain is examined once (it is bounded by the syntax-depth guard).
    fn ctor_needs_expected(&self, e: &Expr) -> bool {
        if let Some(&v) = self.ctor_need_memo.borrow().get(&e.id()) {
            return v;
        }
        let (known, enum_name, variant, args): (Option<u32>, String, &str, &[Expr]) = match e {
            Expr::EnumCtor {
                enum_name,
                type_args,
                variant,
                args,
                ..
            } if type_args.is_empty() => (
                None,
                enum_name.name.to_string(),
                variant.name.as_str(),
                args,
            ),
            Expr::Call {
                callee,
                type_args,
                args,
                ..
            } if type_args.is_empty() => match self.prelude_shorthand(&callee.name) {
                Some(g) => (
                    Some(g),
                    self.generic_enums[g as usize].name.clone(),
                    callee.name.as_str(),
                    args,
                ),
                None => return false,
            },
            Expr::Name(id) => match self.prelude_shorthand(&id.name) {
                Some(g) => (
                    Some(g),
                    self.generic_enums[g as usize].name.clone(),
                    id.name.as_str(),
                    &[],
                ),
                None => return false,
            },
            _ => return false,
        };
        let need = (|| {
            let g = match known {
                Some(g) => g,
                None => *self.generic_enum_index.get(&enum_name)?,
            };
            let def = self.generic_enums.get(g as usize)?;
            let (_, payloads) = &def.variants()[def.variant_position(variant)?];
            if payloads.len() != args.len() {
                return Some(false);
            }
            let unfixed = (0..def.params.len() as u32).any(|k| {
                !payloads
                    .iter()
                    .any(|p| matches!(p, FieldTy::Param(j) if *j == k))
            });
            Some(unfixed || args.iter().any(|a| self.ctor_needs_expected(a)))
        })()
        .unwrap_or(false);
        self.ctor_need_memo.borrow_mut().insert(e.id(), need);
        need
    }

    /// Registers every record and enum declaration with a nominal index. A name may be declared only
    /// once across records and enums (I2 nominal identity). Members are resolved in a second pass
    /// ([`Self::resolve_composite_members`]) so composites may reference one another (acyclically,
    /// checked in [`Self::reject_recursive_composites`]). Generic parameters are not in the grammar.
    fn collect_composite_names(&mut self, program: &Program) {
        for (item_ix, item) in program.items.iter().enumerate() {
            match item {
                Item::Record(r) => {
                    if is_primitive_type_name(&r.name.name) {
                        self.error(
                            codes::REDECLARATION,
                            format!(
                                "`{}` is a built-in type and cannot be redeclared",
                                r.name.name
                            ),
                            r.name.span,
                        );
                        continue;
                    }
                    if !self.members_fit(r.fields.len(), "fields", &r.name) {
                        continue;
                    }
                    if self.is_composite_name(&r.name.name) {
                        self.error(
                            codes::REDECLARATION,
                            format!("`{}` is already declared", r.name.name),
                            r.name.span,
                        );
                        continue;
                    }
                    if r.generic_params.is_empty() {
                        let idx = self.records.len() as u32;
                        self.record_index.insert(r.name.name.clone(), idx);
                        self.records
                            .push(RecordDef::new(self.decl_name(&r.name.name)));
                        self.record_spans.push(r.name.span);
                        self.record_owner.push(self.owner(r.vis));
                        self.note_decl(item_ix, DeclTarget::Record(idx));
                    } else {
                        // Generic record (A1.3): register its parameter bounds; fields (as open field
                        // types) are resolved in the second pass.
                        let params = self.resolve_param_bounds(&r.generic_params);
                        let gid = self.generic_records.len() as u32;
                        self.generic_record_index.insert(r.name.name.clone(), gid);
                        self.generic_records
                            .push(GenericRecordDef::new(self.decl_name(&r.name.name), params));
                        self.generic_record_spans.push(r.name.span);
                        self.generic_record_owner.push(self.owner(r.vis));
                        self.note_decl(item_ix, DeclTarget::GenericRecord(gid));
                    }
                }
                Item::Enum(e) => {
                    if is_primitive_type_name(&e.name.name) {
                        self.error(
                            codes::REDECLARATION,
                            format!(
                                "`{}` is a built-in type and cannot be redeclared",
                                e.name.name
                            ),
                            e.name.span,
                        );
                        continue;
                    }
                    if !self.members_fit(e.variants.len(), "variants", &e.name)
                        || !e
                            .variants
                            .iter()
                            .all(|v| self.members_fit(v.payloads.len(), "payloads", &v.name))
                    {
                        continue;
                    }
                    if self.is_composite_name(&e.name.name) {
                        self.error(
                            codes::REDECLARATION,
                            format!("`{}` is already declared", e.name.name),
                            e.name.span,
                        );
                        continue;
                    }
                    if e.generic_params.is_empty() {
                        let idx = self.enums.len() as u32;
                        self.enum_index.insert(e.name.name.clone(), idx);
                        self.enums.push(EnumDef::new(self.decl_name(&e.name.name)));
                        self.enum_spans.push(e.name.span);
                        self.enum_owner.push(self.owner(e.vis));
                        self.note_decl(item_ix, DeclTarget::Enum(idx));
                    } else {
                        // Generic enum (A1.3): register parameter bounds; variants resolved in pass 2.
                        let params = self.resolve_param_bounds(&e.generic_params);
                        let geid = self.generic_enums.len() as u32;
                        self.generic_enum_index.insert(e.name.name.clone(), geid);
                        self.generic_enums
                            .push(GenericEnumDef::new(self.decl_name(&e.name.name), params));
                        self.generic_enum_spans.push(e.name.span);
                        self.generic_enum_emitted.push(true);
                        self.generic_enum_owner.push(self.owner(e.vis));
                        self.note_decl(item_ix, DeclTarget::GenericEnum(geid));
                    }
                }
                _ => {}
            }
        }
    }

    fn is_composite_name(&self, name: &str) -> bool {
        self.record_index.contains_key(name)
            || self.enum_index.contains_key(name)
            || self.generic_record_index.contains_key(name)
            || self.generic_enum_index.contains_key(name)
    }

    /// Resolves the declared bounds of a generic parameter list into an ordered `Vec<CapabilitySet>`,
    /// validating each bound name against the closed capability set and the per-declaration parameter
    /// count (L1). Unknown bound names and over-arity are controlled diagnostics (fail-closed).
    fn resolve_param_bounds(
        &mut self,
        params: &[pura_ast::GenericParam],
    ) -> Vec<crate::identity::CapabilitySet> {
        use crate::identity::{Capability, CapabilitySet};
        if self
            .generics_limits
            .check_type_params(params.len() as u32)
            .is_err()
        {
            if let Some(p) = params.first() {
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!(
                        "too many type parameters (limit {})",
                        self.generics_limits.max_type_params_per_decl
                    ),
                    p.span,
                );
            }
        }
        let mut out = Vec::with_capacity(params.len());
        let mut seen: Vec<&str> = Vec::new();
        for p in params {
            // A type parameter name must be unique within the declaration (a `HashMap` of names
            // would otherwise silently let a duplicate shadow an earlier one) and must not collide with a
            // primitive type name (which would make the name ambiguous in the body/signatures).
            if seen.contains(&p.name.name.as_str()) {
                self.error(
                    codes::REDECLARATION,
                    format!("duplicate type parameter `{}`", p.name.name),
                    p.name.span,
                );
            } else {
                seen.push(p.name.name.as_str());
            }
            if matches!(
                p.name.name.as_str(),
                "Int" | "Float" | "Bool" | "String" | "Unit"
            ) {
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!(
                        "type parameter `{}` collides with a primitive type name",
                        p.name.name
                    ),
                    p.name.span,
                );
            }
            let mut set = CapabilitySet::EMPTY;
            for b in &p.bounds {
                let cap = match b.name.as_str() {
                    "Equatable" => Some(Capability::Equatable),
                    "Hashable" => Some(Capability::Hashable),
                    "Comparable" => Some(Capability::Comparable),
                    "Printable" => Some(Capability::Printable),
                    other => {
                        self.error(
                            codes::GENERICS_SEMA_PENDING,
                            format!("unknown bound `{other}` (expected Equatable, Hashable, Comparable, or Printable)"),
                            b.span,
                        );
                        None
                    }
                };
                if let Some(c) = cap {
                    set = set.with(c);
                }
            }
            out.push(set);
        }
        out
    }

    /// Resolves record field types and enum variant payload types now that every composite name is known,
    /// rejecting duplicate field names and duplicate variant names. Unknown member types are diagnosed by
    /// [`Self::resolve_type`].
    fn resolve_composite_members(&mut self, program: &Program) {
        for item in &program.items {
            match item {
                Item::Record(r) if r.generic_params.is_empty() => {
                    let Some(&idx) = self.record_index.get(&r.name.name) else {
                        continue; // a duplicate-name record was skipped above
                    };
                    let mut fields: Vec<(String, Ty, bool)> = Vec::new();
                    // Names seen so far (a set: duplicate detection is linear in the member count).
                    let mut seen: HashSet<&str> = HashSet::new();
                    for fd in &r.fields {
                        if seen.contains(fd.name.name.as_str()) {
                            self.error(
                                codes::REDECLARATION,
                                format!(
                                    "duplicate field `{}` in record `{}`",
                                    fd.name.name,
                                    presented(&r.name.name)
                                ),
                                fd.name.span,
                            );
                            continue;
                        }
                        let fty = self.resolve_type(&fd.ty);
                        self.check_resource_position(fty, "a record field type", fd.ty.span);
                        seen.insert(fd.name.name.as_str());
                        fields.push((
                            fd.name.name.to_string(),
                            fty,
                            fd.vis == pura_ast::Visibility::Private,
                        ));
                    }
                    self.records[idx as usize].set_fields(fields);
                }
                Item::Record(r) => {
                    // Generic record (A1.3): resolve each field to an open field type (`Param(k)` or a
                    // closed type). A parameter-dependent nested application (`Box<T>`) is fail-closed here.
                    let Some(&gid) = self.generic_record_index.get(&r.name.name) else {
                        continue;
                    };
                    let param_map: HashMap<String, u32> = r
                        .generic_params
                        .iter()
                        .enumerate()
                        .map(|(k, p)| (p.name.name.to_string(), k as u32))
                        .collect();
                    let encl_bounds = self.generic_records[gid as usize].params.clone();
                    let mut fields: Vec<(String, FieldTy, bool)> = Vec::new();
                    // Names seen so far (a set: duplicate detection is linear in the member count).
                    let mut seen: HashSet<&str> = HashSet::new();
                    for fd in &r.fields {
                        if seen.contains(fd.name.name.as_str()) {
                            self.error(
                                codes::REDECLARATION,
                                format!(
                                    "duplicate field `{}` in record `{}`",
                                    fd.name.name,
                                    presented(&r.name.name)
                                ),
                                fd.name.span,
                            );
                            continue;
                        }
                        let fty =
                            self.resolve_generic_field(&fd.ty, &param_map, &encl_bounds, true);
                        self.check_field_resource_position(&fty, "a record field type", fd.ty.span);
                        seen.insert(fd.name.name.as_str());
                        fields.push((
                            fd.name.name.to_string(),
                            fty,
                            fd.vis == pura_ast::Visibility::Private,
                        ));
                    }
                    self.generic_records[gid as usize].set_fields(fields);
                }
                Item::Enum(e) if e.generic_params.is_empty() => {
                    let Some(&idx) = self.enum_index.get(&e.name.name) else {
                        continue; // a duplicate-name enum was skipped above
                    };
                    let mut variants: Vec<EnumVariantDef> = Vec::new();
                    // Names seen so far (a set: duplicate detection is linear in the member count).
                    let mut seen: HashSet<&str> = HashSet::new();
                    for v in &e.variants {
                        if seen.contains(v.name.name.as_str()) {
                            self.error(
                                codes::REDECLARATION,
                                format!(
                                    "duplicate variant `{}` in enum `{}`",
                                    v.name.name,
                                    presented(&e.name.name)
                                ),
                                v.name.span,
                            );
                            continue;
                        }
                        let payloads: Vec<Ty> =
                            v.payloads.iter().map(|p| self.resolve_type(p)).collect();
                        for (t, p) in payloads.iter().zip(&v.payloads) {
                            self.check_resource_position(*t, "an enum payload type", p.span);
                        }
                        seen.insert(v.name.name.as_str());
                        variants.push(EnumVariantDef {
                            name: v.name.name.to_string(),
                            payloads,
                        });
                    }
                    self.enums[idx as usize].set_variants(variants);
                }
                Item::Enum(e) => {
                    // Generic enum (A1.3): resolve each variant's payloads to open field types.
                    let Some(&geid) = self.generic_enum_index.get(&e.name.name) else {
                        continue;
                    };
                    let param_map: HashMap<String, u32> = e
                        .generic_params
                        .iter()
                        .enumerate()
                        .map(|(k, p)| (p.name.name.to_string(), k as u32))
                        .collect();
                    let encl_bounds = self.generic_enums[geid as usize].params.clone();
                    let mut variants: Vec<(String, Vec<FieldTy>)> = Vec::new();
                    // Names seen so far (a set: duplicate detection is linear in the member count).
                    let mut seen: HashSet<&str> = HashSet::new();
                    for v in &e.variants {
                        if seen.contains(v.name.name.as_str()) {
                            self.error(
                                codes::REDECLARATION,
                                format!(
                                    "duplicate variant `{}` in enum `{}`",
                                    v.name.name,
                                    presented(&e.name.name)
                                ),
                                v.name.span,
                            );
                            continue;
                        }
                        let payloads: Vec<FieldTy> = v
                            .payloads
                            .iter()
                            .map(|p| self.resolve_generic_field(p, &param_map, &encl_bounds, true))
                            .collect();
                        for (t, p) in payloads.iter().zip(&v.payloads) {
                            self.check_field_resource_position(t, "an enum payload type", p.span);
                        }
                        seen.insert(v.name.name.as_str());
                        variants.push((v.name.name.to_string(), payloads));
                    }
                    self.generic_enums[geid as usize].set_variants(variants);
                }
                _ => {}
            }
        }
    }

    /// Rejects any cycle in the composite type graph — a record or enum reaching itself through
    /// value-typed record fields or enum variant payloads, directly or indirectly. Recursive composites
    /// are rejected in this batch: a finite representation would need an indirection/memory contract
    /// introduced later. The graph spans both kinds, so a `record → enum → record` cycle is detected too.
    fn reject_recursive_composites(&mut self) {
        // The composite-definition graph must be acyclic, for generic and non-generic definitions
        // alike and whether or not a definition is ever instantiated: a definition references every base
        // named in its fields/payloads, including bases nested inside type arguments (`Box<Node>` inside
        // `Node` references both `Box` and `Node`) — the same rule the bytecode verifier enforces.
        //
        // Nodes: `0..n_r` records, then enums, generic records, generic enums (definition nodes), then one
        // node per interned concrete instance. An instance node links to its base and its arguments, so a
        // definition naming `Box<Node>` reaches `Node` through it; instances are shared nodes, so the graph
        // (and the work) stays linear in the declared structure.
        let n_r = self.records.len();
        let n_e = self.enums.len();
        let n_gr = self.generic_records.len();
        let n_ge = self.generic_enums.len();
        let n_defs = n_r + n_e + n_gr + n_ge;
        let n_inst = self.instances.len();
        // One node per function type too: a definition naming a function type reaches the bases named in its
        // parameter and return types (no recursion through a function type is accepted).
        let n = n_defs + n_inst + self.func_types.len();
        // A collection constructor has no definition node: an edge through it goes to its type arguments, so a
        // definition reaching itself through a collection or weak type argument is a cycle (E0024, provisional).
        let base_node = |b: GenericBase| match b {
            GenericBase::Record(r) => Some(n_r + n_e + r as usize),
            GenericBase::Enum(e) => Some(n_r + n_e + n_gr + e as usize),
            GenericBase::Coll(_) => None,
        };
        let ty_node = |t: &Ty| match t {
            Ty::Record(j) => Some(*j as usize),
            Ty::Enum(j) => Some(n_r + *j as usize),
            Ty::Instance(i) => Some(n_defs + *i as usize),
            Ty::Func(f) => Some(n_defs + n_inst + *f as usize),
            _ => None,
        };
        // Edges of a definition: walk its open field types with an explicit stack (bounded by the syntax).
        let field_edges = |slots: &mut dyn Iterator<Item = &FieldTy>| {
            let mut out = Vec::new();
            let mut stack: Vec<&FieldTy> = slots.collect();
            while let Some(f) = stack.pop() {
                match f {
                    FieldTy::Param(_) => {}
                    FieldTy::Closed(t) => out.extend(ty_node(t)),
                    FieldTy::App(b, args) => {
                        out.extend(base_node(*b));
                        stack.extend(args.iter());
                    }
                    FieldTy::Func(ps, r) => {
                        stack.extend(ps.iter());
                        stack.push(r);
                    }
                }
            }
            out
        };
        let mut adj: Vec<Vec<usize>> = Vec::with_capacity(n);
        for r in &self.records {
            adj.push(r.fields().iter().filter_map(|(_, t)| ty_node(t)).collect());
        }
        for e in &self.enums {
            adj.push(
                e.variants()
                    .iter()
                    .flat_map(|v| v.payloads.iter())
                    .filter_map(ty_node)
                    .collect(),
            );
        }
        for g in &self.generic_records {
            adj.push(field_edges(&mut g.fields().iter().map(|(_, f)| f)));
        }
        for g in &self.generic_enums {
            adj.push(field_edges(
                &mut g.variants().iter().flat_map(|(_, ps)| ps.iter()),
            ));
        }
        for inst in &self.instances {
            let mut out: Vec<usize> = base_node(inst.base).into_iter().collect();
            out.extend(inst.args.iter().filter_map(ty_node));
            adj.push(out);
        }
        for ft in &self.func_types {
            adj.push(
                ft.params
                    .iter()
                    .chain(std::iter::once(&ft.ret))
                    .filter_map(ty_node)
                    .collect(),
            );
        }
        // 0 = unvisited, 1 = on current path, 2 = done. Iterative DFS; the first cycle is reported at a
        // definition on it (instances alone cannot form a cycle: their arguments are earlier instances).
        let mut color = vec![0u8; n];
        for start in 0..n {
            if color[start] != 0 {
                continue;
            }
            let mut stack = vec![(start, 0usize)];
            color[start] = 1;
            while let Some(&(node, ei)) = stack.last() {
                if ei < adj[node].len() {
                    if let Some(top) = stack.last_mut() {
                        top.1 += 1;
                    }
                    let j = adj[node][ei];
                    match color[j] {
                        0 => {
                            color[j] = 1;
                            stack.push((j, 0));
                        }
                        1 => {
                            let at = stack.iter().position(|&(k, _)| k == j).unwrap_or(0);
                            let cycle: Vec<usize> = stack[at..].iter().map(|&(k, _)| k).collect();
                            // One diagnostic per cycle: every generic base on it (a generic definition, or
                            // the base of an instance on it) is marked reported, so the instantiation
                            // occurs-check does not report the same cycle again.
                            for &k in &cycle {
                                let base = if k >= n_defs + n_inst {
                                    None
                                } else if k >= n_defs {
                                    Some(self.instances[k - n_defs].base)
                                        .filter(|b| !matches!(b, GenericBase::Coll(_)))
                                } else if k >= n_r + n_e + n_gr {
                                    Some(GenericBase::Enum((k - n_r - n_e - n_gr) as u32))
                                } else if k >= n_r + n_e {
                                    Some(GenericBase::Record((k - n_r - n_e) as u32))
                                } else {
                                    None
                                };
                                if let Some(b) = base {
                                    if !self.recursive_reported.contains(&b) {
                                        self.recursive_reported.push(b);
                                    }
                                }
                            }
                            if let Some(&def) = cycle.iter().find(|&&k| k < n_defs) {
                                self.report_recursive_composite(def, n_r, n_e, n_gr);
                            }
                            return;
                        }
                        _ => {}
                    }
                } else {
                    color[node] = 2;
                    stack.pop();
                }
            }
        }
    }

    /// Reports a recursive-composite diagnostic (E0024) for a definition node of the unified graph,
    /// naming the record or enum (generic or not) at its declaration span.
    fn report_recursive_composite(&mut self, node: usize, n_r: usize, n_e: usize, n_gr: usize) {
        let (kind, name, span) = if node < n_r {
            (
                "record",
                self.records[node].name.clone(),
                self.record_spans[node],
            )
        } else if node < n_r + n_e {
            let j = node - n_r;
            ("enum", self.enums[j].name.clone(), self.enum_spans[j])
        } else if node < n_r + n_e + n_gr {
            let j = node - n_r - n_e;
            (
                "generic record",
                self.generic_records[j].name.clone(),
                self.generic_record_spans[j],
            )
        } else {
            let j = node - n_r - n_e - n_gr;
            (
                "generic enum",
                self.generic_enums[j].name.clone(),
                self.generic_enum_spans[j],
            )
        };
        self.error(
            codes::RECURSIVE_RECORD,
            format!(
                "recursive {kind} definition involving `{}` is not supported",
                presented(&name)
            ),
            span,
        );
    }

    /// Reports a declaration with more members than the bytecode can count (`MAX_COMPOSITE_MEMBERS`); `true` when the
    /// count is within the limit.
    fn members_fit(&mut self, count: usize, what: &str, owner: &Ident) -> bool {
        if count <= MAX_COMPOSITE_MEMBERS {
            return true;
        }
        self.error(
            codes::REPRESENTATION_LIMIT,
            format!(
                "`{}` has {count} {what}; at most {MAX_COMPOSITE_MEMBERS} are supported (the bytecode stores the \
                 count in 16 bits)",
                owner.name
            ),
            owner.span,
        );
        false
    }

    /// A member index (variant tag, field or payload slot) as its 16-bit bytecode operand. Admission keeps every
    /// declaration within `MAX_COMPOSITE_MEMBERS`, so this cannot fail for an admitted program; if it ever did, the
    /// program is rejected — never silently truncated.
    fn member_index(&mut self, index: usize, span: Span) -> Option<u16> {
        let narrowed = u16::try_from(index)
            .ok()
            .filter(|&i| usize::from(i) < MAX_COMPOSITE_MEMBERS);
        if narrowed.is_none() {
            self.error(
                codes::REPRESENTATION_LIMIT,
                format!("member index {index} does not fit the bytecode's 16-bit member operands"),
                span,
            );
        }
        narrowed
    }

    // ---- pass 1: function signatures (forward references) ------------------------------

    fn collect_functions(&mut self, program: &Program) {
        // Functions are numbered in the canonical order of `Program::functions` (a type's members at the type's
        // position), which lowering also follows.
        for (item_ix, item) in program.items.iter().enumerate() {
            let f = match item {
                Item::Func(f) => f,
                Item::Record(r) => {
                    let taken: Vec<&str> = r.fields.iter().map(|f| f.name.name.as_str()).collect();
                    self.collect_members(item_ix, &r.name, &taken, false, &r.members);
                    continue;
                }
                Item::Enum(e) => {
                    let taken: Vec<&str> =
                        e.variants.iter().map(|v| v.name.name.as_str()).collect();
                    self.collect_members(item_ix, &e.name, &taken, true, &e.members);
                    continue;
                }
                Item::Const(_) => continue,
            };
            if !self.members_fit(f.params.len(), "parameters", &f.name) {
                continue;
            }
            if !f.generic_params.is_empty() {
                if self.native_def(&f.name.name).is_some() {
                    self.error(
                        codes::RESERVED_NATIVE,
                        format!("`{}` is a reserved native function name", f.name.name),
                        f.name.span,
                    );
                    continue;
                }
                if self.functions.contains_key(&f.name.name)
                    || self.generic_func_index.contains_key(&f.name.name)
                {
                    self.error(
                        codes::DUP_FUNCTION,
                        format!("function `{}` is declared more than once", f.name.name),
                        f.name.span,
                    );
                    continue;
                }
                let params = self.resolve_param_bounds(&f.generic_params);
                let param_map: HashMap<String, u32> = f
                    .generic_params
                    .iter()
                    .enumerate()
                    .map(|(k, p)| (p.name.name.to_string(), k as u32))
                    .collect();
                let param_types: Vec<FieldTy> = f
                    .params
                    .iter()
                    .map(|p| self.resolve_generic_field(&p.ty, &param_map, &params, true))
                    .collect();
                let ret = f.ret.as_ref().map_or(FieldTy::Closed(Ty::Unit), |t| {
                    self.resolve_generic_field(t, &param_map, &params, true)
                });
                if let Some(t) = &f.ret {
                    self.check_field_resource_position(&ret, "a function return type", t.span);
                }
                let geid = self.generic_funcs.len() as u32;
                self.generic_func_index.insert(f.name.name.clone(), geid);
                self.note_decl(item_ix, DeclTarget::GenericFunc(geid));
                self.generic_funcs.push(GenericFuncDef {
                    name: self.decl_name(&f.name.name),
                    params,
                    param_types,
                    ret,
                    open_apps: Vec::new(), // filled when the body is checked (check_generic_func)
                    open_funcs: Vec::new(),
                });
                continue;
            }
            let params: Vec<Ty> = f.params.iter().map(|p| self.resolve_type(&p.ty)).collect();
            let ret = f.ret.as_ref().map_or(Ty::Unit, |t| self.resolve_type(t));
            if let Some(t) = &f.ret {
                self.check_resource_position(ret, "a function return type", t.span);
            }
            if self.native_def(&f.name.name).is_some() {
                self.error(
                    codes::RESERVED_NATIVE,
                    format!("`{}` is a reserved native function name", f.name.name),
                    f.name.span,
                );
                continue;
            }
            if self.functions.contains_key(&f.name.name)
                || self.generic_func_index.contains_key(&f.name.name)
            {
                self.error(
                    codes::DUP_FUNCTION,
                    format!("function `{}` is declared more than once", f.name.name),
                    f.name.span,
                );
                continue;
            }
            let fid = FuncId(self.model.functions.len() as u32);
            self.model.functions.push(FuncInfo {
                id: fid,
                name: self.decl_name(&f.name.name),
                params: params.clone(),
                ret,
                decl_span: f.name.span,
            });
            self.func_ids.insert(f.name.name.clone(), fid);
            self.model.func_decls.insert(f.name.id, fid);
            let sig = FuncSig { params, ret };
            let sig = Rc::new(sig);
            self.note_decl(item_ix, DeclTarget::Func(fid, Rc::clone(&sig)));
            self.functions.insert(f.name.name.clone(), sig);
        }
    }

    // ---- pass 2: top-level const types (source order) ----------------------------------

    fn collect_consts(&mut self, program: &Program) {
        for (item_ix, item) in program.items.iter().enumerate() {
            let Item::Const(c) = item else { continue };
            // A top-level const initializer is a constant expression evaluated with no locals;
            // names may only resolve to earlier top-level consts (source order).
            let ty = self.check_const_decl(c);
            if self.native_def(&c.name.name).is_some() {
                self.error(
                    codes::RESERVED_NATIVE,
                    format!("`{}` is a reserved native function name", c.name.name),
                    c.name.span,
                );
                continue;
            }
            // A constant may not share its name with a function, generic or not, nor with another constant.
            if self.functions.contains_key(&c.name.name)
                || self.generic_func_index.contains_key(&c.name.name)
                || self.global_consts.contains_key(&c.name.name)
            {
                self.error(
                    codes::DUP_CONST,
                    format!("`{}` is already declared at the top level", c.name.name),
                    c.name.span,
                );
                continue;
            }
            let sym = self.fresh_symbol();
            self.model.symbols.push(SymbolInfo {
                id: sym,
                name: c.name.name.to_string(),
                ty,
                kind: SymbolKind::Const,
                scope: ScopeId(0),
                decl_node: c.name.id,
                decl_span: c.name.span,
            });
            self.model.decls.insert(c.name.id, sym);
            self.global_const_ids.insert(c.name.name.clone(), sym);
            self.global_consts.insert(c.name.name.clone(), ty);
            self.note_decl(item_ix, DeclTarget::Const(sym, ty));
            self.check_intrinsic_use(ty, c.name.span);
        }
    }

    // ---- pass 3: function bodies -------------------------------------------------------

    fn check_bodies(&mut self, program: &Program) {
        for (f, _) in program.functions() {
            self.check_func(f);
        }
    }

    fn check_func(&mut self, f: &FuncDecl) {
        if !f.generic_params.is_empty() {
            self.check_generic_func(f);
            return;
        }
        self.current_ret = f.ret.as_ref().map_or(Ty::Unit, |t| self.resolve_type(t));
        self.scopes.clear();
        self.push_scope(); // parameter scope
        for p in &f.params {
            let ty = self.resolve_type(&p.ty);
            self.declare(&p.name, ty, BindKind::Param);
        }
        let terminates = self.check_block(&f.body);
        if self.current_ret != Ty::Unit && !terminates {
            self.error(
                codes::MISSING_RETURN,
                format!(
                    "function `{}` must return a value of type `{}` on all paths",
                    presented(&f.name.name),
                    self.ty_display(self.current_ret)
                ),
                f.name.span,
            );
        }
        self.scopes.clear();
    }

    /// The abstract body type of an open function parameter/return type: a type parameter becomes the
    /// abstract `Ty::Param(k)`, a closed type is itself, and an open application becomes a body-scoped
    /// `Ty::OpenApp` (via [`Analyzer::subst_field_open`] with identity arguments `Param(0..n)`). Valid
    /// only inside the generic body; never interned into the concrete universe.
    fn field_to_abstract(&mut self, fty: &FieldTy, n_params: usize) -> Ty {
        let ident: Vec<Ty> = (0..n_params as u32).map(Ty::Param).collect();
        self.subst_field_open(fty, &ident, Span::point(0))
    }

    /// Checks a **generic** function body once, with each type parameter as an abstract `Ty::Param` bounded
    /// by its declared capabilities (the "verify once, generically" rule). Capability-gated operations on a
    /// parameter are allowed only if the bound provides the capability; type-agnostic operations preserve
    /// the parameter's identity, so returning the wrong parameter is a type error (the pass-through
    /// class). Call-site substitution (`infer_generic_call`) checks concrete arguments separately.
    fn check_generic_func(&mut self, f: &FuncDecl) {
        // A member function is found by its declaration (its name is bound in no scope); a top-level one by name.
        let geid = match self.members.generic_of(f.name.id) {
            Some(g) => g,
            None => match self.generic_func_index.get(&f.name.name) {
                Some(&g) => g,
                None => return, // a duplicate/native-named generic function was skipped at collection
            },
        };
        let def = self.generic_funcs[geid as usize].clone();
        self.current_generic_bounds = def.params.clone();
        self.current_generic_names = f
            .generic_params
            .iter()
            .map(|p| p.name.name.to_string())
            .collect();
        // Open applications are body-scoped: start this body with a fresh open-application arena so
        // `Ty::OpenApp` indices (and their `Param(k)`) are scoped to this function's parameters.
        self.open_apps.clear();
        self.open_app_index.clear();
        self.open_app_depths.clear();
        self.open_funcs.clear();
        self.open_func_index.clear();
        self.open_func_depths.clear();
        self.open_app_res.clear();
        self.open_func_res.clear();
        // Capabilities of `Ty::Param`/`Ty::OpenApp` depend on THIS body's bounds and arena, so purge any
        // memoized body-scoped capability entries from a previous body (concrete-type caps are stable and
        // kept). Without this, e.g. an unbounded `T` would inherit a prior body's `T: Equatable` caps.
        self.caps_memo.retain(|k, _| !k.is_symbolic());
        let n = def.params.len();
        self.current_ret = self.field_to_abstract(&def.ret, n);
        self.scopes.clear();
        self.push_scope();
        for (p, pty) in f.params.iter().zip(def.param_types.iter()) {
            let ty = self.field_to_abstract(pty, n);
            self.declare(&p.name, ty, BindKind::Param);
        }
        let terminates = self.check_block(&f.body);
        if self.current_ret != Ty::Unit && !terminates {
            self.error(
                codes::MISSING_RETURN,
                format!(
                    "function `{}` must return a value of type `{}` on all paths",
                    presented(&f.name.name),
                    self.ty_display(self.current_ret)
                ),
                f.name.span,
            );
        }
        // Persist this body's open-application arena onto the declaration, so the symbolic identities
        // (`Ty::OpenApp(i)`) recorded in the resolved model for this function's expressions remain
        // resolvable for the life of the model — declaration-scoped and self-contained, not a transient
        // arena that the next generic body overwrites.
        self.generic_funcs[geid as usize].open_apps = self.open_apps.clone();
        self.generic_funcs[geid as usize].open_funcs = self.open_funcs.clone();
        self.scopes.clear();
        self.current_generic_bounds.clear();
        self.current_generic_names.clear();
        self.current_ret = Ty::Unit;
    }

    // ---- entry point check (§1) --------------------------------------------------------

    fn check_main(&mut self, program: &Program) {
        let mains: Vec<&FuncDecl> = program
            .items
            .iter()
            .filter_map(|it| match it {
                Item::Func(f) if f.name.name == "main" => Some(f),
                _ => None,
            })
            .collect();
        match mains.as_slice() {
            [] => self.error(
                codes::MAIN_MISSING,
                "no `fn main()` found (a program needs exactly one entry point)",
                Span::point(0),
            ),
            [first, rest @ ..] => {
                for extra in rest {
                    self.error(
                        codes::MAIN_DUPLICATE,
                        "`main` is declared more than once",
                        extra.name.span,
                    );
                }
                let ret = first
                    .ret
                    .as_ref()
                    .map_or(Ty::Unit, |t| self.resolve_type(t));
                if !first.generic_params.is_empty() {
                    // The application entry point is never generic.
                    self.error(
                        codes::MAIN_SIGNATURE,
                        "`main` must not be generic: it takes no type parameters, no parameters and returns `Unit`",
                        first.name.span,
                    );
                } else if !first.params.is_empty() || ret != Ty::Unit {
                    self.error(
                        codes::MAIN_SIGNATURE,
                        "`main` must take no parameters and return `Unit`",
                        first.name.span,
                    );
                }
            }
        }
    }

    // ---- scopes ------------------------------------------------------------------------

    fn declare(&mut self, ident: &Ident, ty: Ty, kind: BindKind) {
        let scope_id = self.scopes.last().expect("a scope must be active").id;
        if self
            .unit_scopes
            .get(self.cur_unit)
            .is_some_and(|sc| sc.aliases.contains_key(ident.name.as_str()))
        {
            self.error(
                modules::codes::ALIAS_SHADOWED,
                format!(
                    "`{}` is a module alias in this module and cannot be shadowed",
                    ident.name
                ),
                ident.span,
            );
            return;
        }
        self.check_intrinsic_use(ty, ident.span);
        if self
            .scopes
            .last()
            .is_some_and(|s| s.bindings.contains_key(ident.name.as_str()))
        {
            self.error(
                codes::REDECLARATION,
                format!("`{}` is already declared in this scope", ident.name),
                ident.span,
            );
            return;
        }
        let sym = self.fresh_symbol();
        self.model.symbols.push(SymbolInfo {
            id: sym,
            name: ident.name.to_string(),
            ty,
            kind,
            scope: scope_id,
            decl_node: ident.id,
            decl_span: ident.span,
        });
        self.model.decls.insert(ident.id, sym);
        self.scopes.last_mut().expect("scope").bindings.insert(
            ident.name.to_string(),
            Binding {
                ty,
                kind,
                symbol: sym,
            },
        );
    }

    /// The innermost **local** binding of `name` (parameters and `let`/`var`/`const` in the enclosing scopes) and
    /// the index of its scope. A pure lookup: it records no reference and no capture.
    fn lookup_local(&self, name: &str) -> Option<(usize, Resolved)> {
        for (i, scope) in self.scopes.iter().enumerate().rev() {
            if let Some(b) = scope.bindings.get(name) {
                return Some((
                    i,
                    Resolved {
                        ty: b.ty,
                        mutable: b.kind.is_mutable(),
                        is_global_const: false,
                        symbol: b.symbol,
                    },
                ));
            }
        }
        None
    }

    /// The binding `name` denotes as a value (a local, else a top-level `const`), without recording anything.
    fn lookup(&self, name: &str) -> Option<Resolved> {
        if let Some((_, r)) = self.lookup_local(name) {
            return Some(r);
        }
        self.global_const_ids.get(name).map(|&symbol| Resolved {
            ty: self.global_consts[name],
            mutable: false,
            is_global_const: true,
            symbol,
        })
    }

    /// Resolves a reference to a **local** binding only — never a top-level item — recording the capture it makes
    /// when it crosses closure boundaries.
    fn resolve_local(&mut self, name: &str, span: Span) -> Option<Resolved> {
        let Some((i, r)) = self.lookup_local(name) else {
            self.charge_closure_lookup(span);
            return None;
        };
        self.note_reference(i, &r, span);
        Some(r)
    }

    /// Charges one unit of capture-analysis work for a name lookup inside a closure body that finds no local
    /// binding (a top-level item, a native, or nothing): every lookup there is charged, found or not.
    fn charge_closure_lookup(&mut self, span: Span) {
        if !self.closure_frames.is_empty() {
            self.charge_capture_work(1, span);
        }
    }

    /// A pure lookup of the constant a pattern name may denote, charged like any other name lookup inside a
    /// closure body (`1 + b`), but never recorded as a capture: a pattern references only constants.
    fn lookup_pattern_const(&mut self, name: &str, span: Span) -> Option<Resolved> {
        if !self.closure_frames.is_empty() {
            let units = match self.lookup_local(name) {
                Some((i, _)) => {
                    1 + self.closure_frames.iter().filter(|f| f.floor > i).count() as u64
                }
                None => 1,
            };
            self.charge_capture_work(units, span);
        }
        self.lookup(name)
    }

    /// Resolves a reference to a value binding (a local, else a top-level `const`), recording the capture it makes
    /// when it crosses closure boundaries.
    fn resolve(&mut self, name: &str, span: Span) -> Option<Resolved> {
        if let Some((i, r)) = self.lookup_local(name) {
            self.note_reference(i, &r, span);
            return Some(r);
        }
        self.charge_closure_lookup(span);
        self.lookup(name)
    }

    /// Charges `units` of capture-analysis work (L18) before the work; the first excess is reported once.
    fn charge_capture_work(&mut self, units: u64, span: Span) -> bool {
        match self.capture_work.checked_add(units) {
            Some(w) if w <= self.closure_limits.max_capture_analysis_work => {
                self.capture_work = w;
                true
            }
            _ => {
                if !self.capture_work_reported {
                    self.capture_work_reported = true;
                    self.error(
                        codes::FUNCTION_LIMIT,
                        format!(
                            "capture analysis exceeded its work limit ({})",
                            self.closure_limits.max_capture_analysis_work
                        ),
                        span,
                    );
                }
                false
            }
        }
    }

    /// A reference, inside the closures being checked, to the local binding `r` declared in scope `scope_idx`:
    /// charges the lookup (`1 + b` units, `b` closure boundaries crossed) and records the capture in every closure
    /// it crosses, outermost first, so a nested closure captures through its parent. A local `const` is a constant,
    /// never captured; a `var` cannot be captured yet.
    fn note_reference(&mut self, scope_idx: usize, r: &Resolved, span: Span) {
        if self.closure_frames.is_empty() {
            return;
        }
        let crossed = self
            .closure_frames
            .iter()
            .filter(|f| f.floor > scope_idx)
            .count();
        if !self.charge_capture_work(1 + crossed as u64, span) || crossed == 0 {
            return;
        }
        let sym = r.symbol;
        if self.resource_bearing(self.model.symbol(sym).ty) {
            let name = presented(&self.model.symbol(sym).name).into_owned();
            let what = if self.closure_frames.last().is_some_and(|f| f.is_defer) {
                "a `defer` body"
            } else {
                "a closure"
            };
            self.error(
                codes::RESOURCE_ESCAPE,
                format!("{what} cannot capture the resource `{name}`"),
                span,
            );
            return;
        }
        match self.model.symbol(sym).kind {
            SymbolKind::Const => return,
            SymbolKind::Var => {
                // A captured `var` becomes a shared cell, which may hold only a function-free value (so the heap
                // stays acyclic). Classified once per binding.
                if self.ff_rejected.contains(&sym) {
                    return;
                }
                if !self.model.cell_vars.contains(&sym) {
                    let ty = self.model.symbol(sym).ty;
                    match self.function_free(ty) {
                        Some(ff::Ff::Free) => {
                            self.model.cell_vars.insert(sym);
                        }
                        // The type reaches a recursive definition, already rejected (`E0024`): no second diagnostic.
                        Some(ff::Ff::Recursive) => {
                            self.ff_rejected.insert(sym);
                            return;
                        }
                        Some(ff::Ff::NotFree) => {
                            self.ff_rejected.insert(sym);
                            let name = presented(&self.model.symbol(sym).name).into_owned();
                            // A type that mentions a type parameter is not function-free: the parameter may be
                            // instantiated with a function type.
                            let why = if matches!(ty, Ty::Param(_) | Ty::OpenApp(_)) {
                                "mentions a type parameter, which may stand for a function type"
                            } else {
                                "contains a function"
                            };
                            self.error(
                                codes::CAPTURED_VAR_NOT_FUNCTION_FREE,
                                format!(
                                    "a closure cannot capture the mutable binding `{name}` of type `{}`: its type \
                                     {why} (only function-free values can be shared mutably)",
                                    self.ty_display(ty)
                                ),
                                span,
                            );
                            return;
                        }
                        None => return, // the capability-derivation budget ran out (reported)
                    }
                }
            }
            SymbolKind::Let | SymbolKind::Param => {}
        }
        let n = self.closure_frames.len();
        let limit = self.closure_limits.max_captures_per_closure;
        for k in (n - crossed)..n {
            if self.closure_frames[k].index.contains_key(&sym) {
                continue;
            }
            if self.closure_frames[k].captures.len() >= limit {
                if !self.closure_frames[k].over_limit {
                    self.closure_frames[k].over_limit = true;
                    let at = self.closure_frames[k].span;
                    self.error(
                        codes::FUNCTION_LIMIT,
                        format!("a closure captures more than {limit} bindings"),
                        at,
                    );
                }
                continue;
            }
            if !self.charge_capture_work(1, span) {
                return;
            }
            let frame = &mut self.closure_frames[k];
            let slot = u16::try_from(frame.captures.len()).unwrap_or(u16::MAX);
            frame.index.insert(sym, slot);
            frame.captures.push(sym);
        }
    }

    // ---- types -------------------------------------------------------------------------

    fn resolve_type(&mut self, t: &pura_ast::TypeRef) -> Ty {
        // A function type `fn(P…) -> R` (A2).
        if let Some(f) = &t.func {
            return self.resolve_fn_type(f, t);
        }
        // A type application `Name<…>` (A1.3): resolved to a concrete generic instance below.
        if !t.args.is_empty() {
            return self.resolve_generic_application(t);
        }
        match t.name.as_str() {
            "Int" => Ty::Int,
            "Float" => Ty::Float,
            "Bool" => Ty::Bool,
            "String" => Ty::Str,
            "Unit" => Ty::Unit,
            other => {
                if let Some(k) = self.current_generic_names.iter().position(|n| n == other) {
                    // A reference to the enclosing generic body's own type parameter (e.g. `::<U>`).
                    Ty::Param(k as u32)
                } else if let Some(&idx) = self.record_index.get(other) {
                    Ty::Record(idx)
                } else if let Some(&idx) = self.enum_index.get(other) {
                    Ty::Enum(idx)
                } else if self.generic_record_index.contains_key(other)
                    || self.generic_enum_index.contains_key(other)
                {
                    // A generic type used without type arguments: missing instantiation.
                    self.error(
                        codes::GENERICS_SEMA_PENDING,
                        format!("generic type `{other}` is used without type arguments"),
                        t.span,
                    );
                    Ty::Error
                } else if other == "Error" && !self.error_shadowed {
                    // The prelude error type (A3); a user type of that name shadows it (above).
                    Ty::ErrorValue
                } else if let Some(h) = self.catalog.handle_type_named(other) {
                    // A handle type of the active native catalog (conformance only in A3).
                    self.handle_ty(h)
                } else if let Some(v) = self.catalog.value_type_named(other) {
                    // An opaque value type of the active native catalog (conformance only).
                    self.value_ty(v)
                } else {
                    if !self.name_failure(other, t.span, Ns::Type) {
                        self.error(
                            codes::UNKNOWN_TYPE,
                            format!("unknown type `{other}`"),
                            t.span,
                        );
                    }
                    Ty::Error
                }
            }
        }
    }

    /// Resolves a function type `fn(P…) -> R` (A2). The parameter count is checked against the function-type
    /// parameter limit and the nesting depth against L4 (a function type adds one level, like an application)
    /// **before** any component is resolved. Every component must be a closed type: a function type over a type
    /// parameter is not supported by this build (fail-closed `E0031`).
    fn resolve_fn_type(&mut self, f: &pura_ast::FnTypeRef, t: &pura_ast::TypeRef) -> Ty {
        if f.params.len() > MAX_FUNCTION_TYPE_PARAMS {
            self.error(
                codes::FUNCTION_LIMIT,
                format!(
                    "function type has {} parameters (limit {MAX_FUNCTION_TYPE_PARAMS})",
                    f.params.len()
                ),
                t.span,
            );
            return Ty::Error;
        }
        if self
            .generics_limits
            .check_depth(Self::type_app_depth(t))
            .is_err()
        {
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "type nesting too deep (limit {})",
                    self.generics_limits.max_instantiation_depth
                ),
                t.span,
            );
            return Ty::Error;
        }
        let params: Vec<Ty> = f.params.iter().map(|p| self.resolve_type(p)).collect();
        let ret = self.resolve_type(&f.ret);
        if params.contains(&Ty::Error) || ret == Ty::Error {
            return Ty::Error;
        }
        self.intern_func_type(params, ret, t.span)
    }

    /// Interns the function type `fn(params) -> ret`, the single creation point of function types: equal
    /// structures share one index. A function type with a symbolic component (one that mentions a type
    /// parameter) is routed to the body-scoped open function-type arena ([`Analyzer::intern_open_func`]) and never
    /// enters the concrete table; the parameter limit (L15) and the nesting depth (L4) are checked before creation
    /// on both paths.
    fn intern_func_type(&mut self, params: Vec<Ty>, ret: Ty, span: Span) -> Ty {
        if params
            .iter()
            .chain(std::iter::once(&ret))
            .any(|c| c.is_symbolic())
        {
            return self.intern_open_func(params, ret, span);
        }
        if let Some(&id) = self.func_type_index.get(&(params.clone(), ret)) {
            return Ty::Func(id);
        }
        // The parameter limit is enforced here, at the single creation point, so no path (a function type
        // written in source, or the signature of a function used as a value) can create a function type
        // that the bytecode layers would reject.
        if params.len() > MAX_FUNCTION_TYPE_PARAMS {
            self.error(
                codes::FUNCTION_LIMIT,
                format!(
                    "function type has {} parameters (limit {MAX_FUNCTION_TYPE_PARAMS})",
                    params.len()
                ),
                span,
            );
            return Ty::Error;
        }
        let depth = 1 + params
            .iter()
            .chain(std::iter::once(&ret))
            .map(|c| self.closed_depth(*c))
            .max()
            .unwrap_or(0);
        if self.generics_limits.check_depth(depth).is_err() {
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "type nesting too deep (limit {})",
                    self.generics_limits.max_instantiation_depth
                ),
                span,
            );
            return Ty::Error;
        }
        let id = self.func_types.len() as u32;
        self.func_types.push(FuncTypeData {
            params: params.clone(),
            ret,
        });
        self.func_type_depths.push(depth);
        let res = params.iter().any(|&p| self.resource_bearing(p)) || self.resource_bearing(ret);
        self.func_res.push(res);
        self.func_type_index.insert((params, ret), id);
        self.closed_order.push(ClosedTypeRef::Func(id));
        Ty::Func(id)
    }

    /// The nesting depth of a closed type: 0 for a primitive or a non-generic composite, the recorded depth of
    /// an instance or a function type.
    fn closed_depth(&self, ty: Ty) -> u32 {
        match ty {
            Ty::Instance(j) => self.instance_depths[j as usize],
            Ty::Func(f) => self.func_type_depths[f as usize],
            _ => 0,
        }
    }

    /// The nesting depth of any type of the current scope: a closed type's ([`Analyzer::closed_depth`]), or the
    /// recorded depth of a body-scoped open application or open function type (0 for a parameter).
    fn type_depth(&self, ty: Ty) -> u32 {
        match ty {
            Ty::OpenApp(j) => self.open_app_depths[j as usize],
            Ty::OpenFunc(j) => self.open_func_depths[j as usize],
            _ => self.closed_depth(ty),
        }
    }

    /// Interns a body-scoped **open** function type (at least one component is symbolic), returning its
    /// `Ty::OpenFunc` index: equal structures reuse one index. Before retention it checks the parameter limit
    /// (L15), the depth limit (L4) and charges the aggregate retained-node budget (L5) — as for open applications;
    /// every check fails closed. Never enters the concrete function-type table.
    fn intern_open_func(&mut self, params: Vec<Ty>, ret: Ty, span: Span) -> Ty {
        if let Some(&i) = self.open_func_index.get(&(params.clone(), ret)) {
            return Ty::OpenFunc(i);
        }
        if params.len() > MAX_FUNCTION_TYPE_PARAMS {
            self.error(
                codes::FUNCTION_LIMIT,
                format!(
                    "function type has {} parameters (limit {MAX_FUNCTION_TYPE_PARAMS})",
                    params.len()
                ),
                span,
            );
            return Ty::Error;
        }
        let depth = 1 + params
            .iter()
            .chain(std::iter::once(&ret))
            .map(|c| self.type_depth(*c))
            .max()
            .unwrap_or(0);
        if self.generics_limits.check_depth(depth).is_err() {
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "type nesting too deep (limit {})",
                    self.generics_limits.max_instantiation_depth
                ),
                span,
            );
            return Ty::Error;
        }
        if !self.charge_type_expr_nodes(2 + params.len() as u64) {
            return Ty::Error;
        }
        let i = self.open_funcs.len() as u32;
        self.open_funcs.push(FuncTypeData {
            params: params.clone(),
            ret,
        });
        self.open_func_depths.push(depth);
        let res = params.iter().any(|&p| self.resource_bearing(p)) || self.resource_bearing(ret);
        self.open_func_res.push(res);
        self.open_func_index.insert((params, ret), i);
        Ty::OpenFunc(i)
    }

    /// The parameter and return types of a function type (closed or open), or `None` for any other type.
    fn func_parts(&self, ty: Ty) -> Option<(Vec<Ty>, Ty)> {
        let d = match ty {
            Ty::Func(f) => self.func_types.get(f as usize)?,
            Ty::OpenFunc(f) => self.open_funcs.get(f as usize)?,
            _ => return None,
        };
        Some((d.params.clone(), d.ret))
    }

    /// Resolves a type application `Base<arg, …>` (A1.3). The base must be a **generic record or generic
    /// enum**; every argument must be a **closed** type; the arity must match; and
    /// each argument must satisfy its parameter's declared bounds (capability gating, via `caps_sym`).
    /// Returns a structurally-interned [`Ty::Instance`], or `Ty::Error` (fail-closed) on any violation.
    fn resolve_generic_application(&mut self, t: &pura_ast::TypeRef) -> Ty {
        // L4 (explicit syntax): reject an over-deep application **before** recursively resolving its
        // arguments (the guarded descent). Inference-/substitution-produced depth is enforced centrally at
        // the concrete-instance creation point (`intern_instance`).
        let depth = 1 + t.args.iter().map(Self::type_app_depth).max().unwrap_or(0);
        if self.generics_limits.check_depth(depth).is_err() {
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "generic instantiation nesting too deep (limit {})",
                    self.generics_limits.max_instantiation_depth
                ),
                t.span,
            );
            return Ty::Error;
        }
        // Resolve arguments (closed; nested applications resolve recursively).
        let args: Vec<Ty> = t.args.iter().map(|a| self.resolve_type(a)).collect();
        // A5: a prelude collection or weak type (unless a declaration or type parameter has its name).
        if let Some(k) = self.coll_ctor_named(&t.name) {
            if args.len() != k.arity() {
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!(
                        "generic type `{}` expects {} type argument(s), found {}",
                        t.name,
                        k.arity(),
                        args.len()
                    ),
                    t.span,
                );
                return Ty::Error;
            }
            return self.coll_ty(k, args, t.span);
        }
        let (base, bounds) = if let Some(&gid) = self.generic_record_index.get(&t.name) {
            (
                GenericBase::Record(gid),
                self.generic_records[gid as usize].params.clone(),
            )
        } else if let Some(&geid) = self.generic_enum_index.get(&t.name) {
            (
                GenericBase::Enum(geid),
                self.generic_enums[geid as usize].params.clone(),
            )
        } else {
            if self.record_index.contains_key(&t.name) || self.enum_index.contains_key(&t.name) {
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!(
                        "type `{}` is not generic and takes no type arguments",
                        t.name
                    ),
                    t.span,
                );
            } else if !self.name_failure(&t.name, t.span, Ns::Type) {
                self.error(
                    codes::UNKNOWN_TYPE,
                    format!("unknown generic type `{}`", t.name),
                    t.span,
                );
            }
            return Ty::Error;
        };
        if args.len() != bounds.len() {
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "generic type `{}` expects {} type argument(s), found {}",
                    t.name,
                    bounds.len(),
                    args.len()
                ),
                t.span,
            );
            return Ty::Error;
        }
        if args.contains(&Ty::Error) {
            return Ty::Error;
        }
        // Capability gating is deferred during member resolution — a referenced declaration may not
        // have its members resolved yet, so its capabilities are not derivable without risking vacuous
        // truth over an empty declaration. Such instances are validated by `validate_deferred_bounds` once
        // all members are resolved. Outside member resolution (function bodies / annotations), gate now.
        if self.in_member_resolution {
            self.deferred_bound_checks
                .push((base, args.clone(), t.span));
        } else {
            let mut ok = true;
            for (i, (&arg, &need)) in args.iter().zip(bounds.iter()).enumerate() {
                if !need.is_subset_of(self.ty_capabilities(arg)) {
                    self.error(
                        codes::GENERICS_SEMA_PENDING,
                        format!(
                            "type argument #{} of `{}` does not satisfy its declared bounds",
                            i + 1,
                            t.name
                        ),
                        t.args[i].span,
                    );
                    ok = false;
                }
            }
            if !ok {
                return Ty::Error;
            }
        }
        self.intern_instance(base, args, t.span)
    }

    /// Validates the capability bounds of every instantiation whose gating was deferred during member
    /// resolution. Runs after all composite members are resolved, so capability derivation is
    /// performed over complete declarations only (never vacuously over an empty field/payload list).
    fn validate_deferred_bounds(&mut self) {
        let checks = std::mem::take(&mut self.deferred_bound_checks);
        for (base, args, span) in checks {
            if let GenericBase::Coll(k) = base {
                self.check_coll_args(k, &args, span);
                continue;
            }
            let bounds = self.base_bounds(base);
            let name = self.base_name(base);
            for (i, (&arg, &need)) in args.iter().zip(bounds.iter()).enumerate() {
                if arg == Ty::Error {
                    continue;
                }
                if !need.is_subset_of(self.ty_capabilities(arg)) {
                    self.error(
                        codes::GENERICS_SEMA_PENDING,
                        format!(
                            "type argument #{} of `{}` does not satisfy its declared bounds",
                            i + 1,
                            presented(&name)
                        ),
                        span,
                    );
                }
            }
        }
    }

    /// Syntactic `App`-nesting depth of a type reference (0 for a leaf, 1 + deepest arg for an application).
    fn type_app_depth(t: &pura_ast::TypeRef) -> u32 {
        if let Some(f) = &t.func {
            // A function type adds one nesting level, shared with applications.
            return 1 + f
                .params
                .iter()
                .chain(std::iter::once(&f.ret))
                .map(Self::type_app_depth)
                .max()
                .unwrap_or(0);
        }
        if t.args.is_empty() {
            0
        } else {
            1 + t.args.iter().map(Self::type_app_depth).max().unwrap_or(0)
        }
    }

    /// Resolves a declaration slot (record field, enum payload, or generic-function parameter/return)
    /// into an open [`FieldTy`] — the `TypeExpr` model. A bare parameter name → `Param(k)`; a fully
    /// closed type → `Closed(ty)`; an **open** application (`Box<T>`, mentioning a parameter) →
    /// `App(base, args)` when `allow_open_app` (records/enums). `encl_bounds` are the enclosing
    /// declaration's parameter bounds, used for the symbolic bound entailment of open applications.
    /// In a generic **function** signature (`!allow_open_app`) an open application is fail-closed (the
    /// body type-checker works with concrete `Ty`, which cannot hold an open application — a later
    /// checkpoint). `App` nesting depth (L4) and node count (L5) are enforced before construction.
    fn resolve_generic_field(
        &mut self,
        t: &pura_ast::TypeRef,
        param_map: &HashMap<String, u32>,
        encl_bounds: &[crate::identity::CapabilitySet],
        allow_open_app: bool,
    ) -> FieldTy {
        // L5 (semantic defensive retained-node budget): charge **exactly one** node for the `FieldTy` node
        // produced at THIS level, before branching. `build_open_app` resolves every argument through this
        // same function, so each node of the type expression is charged exactly once — no recursive double
        // charging, and standalone leaves (`Param`/`Closed`) are counted. This is the semantic defensive
        // budget; the normative L5 enforcement is at bytecode decode/verify, a separate later obligation.
        if !self.charge_type_expr_nodes(1) {
            return FieldTy::Closed(Ty::Error);
        }
        if let Some(f) = &t.func {
            // A closed function type resolves eagerly; an open one (mentioning a parameter) becomes an open
            // `FieldTy::Func`, its parameter count (L15) and nesting depth (L4) checked before its components are
            // resolved.
            if !Self::type_ref_mentions_param(t, param_map) {
                return FieldTy::Closed(self.resolve_type(t));
            }
            if f.params.len() > MAX_FUNCTION_TYPE_PARAMS {
                self.error(
                    codes::FUNCTION_LIMIT,
                    format!(
                        "function type has {} parameters (limit {MAX_FUNCTION_TYPE_PARAMS})",
                        f.params.len()
                    ),
                    t.span,
                );
                return FieldTy::Closed(Ty::Error);
            }
            if self
                .generics_limits
                .check_depth(Self::type_app_depth(t))
                .is_err()
            {
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!(
                        "generic type nesting too deep (limit {})",
                        self.generics_limits.max_instantiation_depth
                    ),
                    t.span,
                );
                return FieldTy::Closed(Ty::Error);
            }
            let params: Vec<FieldTy> = f
                .params
                .iter()
                .map(|p| self.resolve_generic_field(p, param_map, encl_bounds, allow_open_app))
                .collect();
            let ret = self.resolve_generic_field(&f.ret, param_map, encl_bounds, allow_open_app);
            if params
                .iter()
                .chain(std::iter::once(&ret))
                .any(|c| matches!(c, FieldTy::Closed(Ty::Error)))
            {
                return FieldTy::Closed(Ty::Error);
            }
            return FieldTy::Func(params, Box::new(ret));
        }
        if t.args.is_empty() {
            if let Some(&k) = param_map.get(t.name.as_str()) {
                return FieldTy::Param(k);
            }
            return FieldTy::Closed(self.resolve_type(t));
        }
        // Application. A CLOSED application (no parameter mentioned) resolves eagerly to a concrete type.
        if !Self::type_ref_mentions_param(t, param_map) {
            return FieldTy::Closed(self.resolve_type(t));
        }
        // OPEN application (mentions a parameter).
        if !allow_open_app {
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "parameter-dependent generic type `{}` is not yet supported in a generic function signature (A1.3 in progress)",
                    t.render()
                ),
                t.span,
            );
            return FieldTy::Closed(Ty::Error);
        }
        // Enforce the App-nesting depth (L4) and node-count (L5) limits BEFORE building (checks precede
        // construction and interning).
        let depth = Self::type_app_depth(t);
        if self.generics_limits.check_depth(depth).is_err() {
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "generic type nesting too deep (limit {})",
                    self.generics_limits.max_instantiation_depth
                ),
                t.span,
            );
            return FieldTy::Closed(Ty::Error);
        }
        self.build_open_app(t, param_map, encl_bounds)
    }

    /// Builds an open application `TypeExpr` (`App(base, args)`), resolving the base to a generic
    /// record/enum, checking arity, recursing into arguments, and discharging the **symbolic** bound
    /// entailment: each argument's symbolic capabilities (a `Param(k)` provides the enclosing
    /// declaration's k-th bound; a closed type its derived capabilities; a nested open application the
    /// capabilities derived from its base and its arguments' symbolic capabilities) must
    /// satisfy the base parameter's declared bound. Depth/node limits were already enforced by the caller.
    fn build_open_app(
        &mut self,
        t: &pura_ast::TypeRef,
        param_map: &HashMap<String, u32>,
        encl_bounds: &[crate::identity::CapabilitySet],
    ) -> FieldTy {
        let (base, base_bounds) = if let Some(k) = self.coll_ctor_named(&t.name) {
            // A5: a prelude collection. A map key or set element must be Hashable (a deferred bound, as for a
            // declared bound); a weak reference's target must be a collection type (syntactically, as the verifier).
            let mut b = vec![crate::identity::CapabilitySet::EMPTY; k.arity()];
            if matches!(k, CollKind::Map | CollKind::Set) {
                b[0] = crate::identity::CapabilitySet::from_slice(&[
                    crate::identity::Capability::Hashable,
                ]);
            }
            if k == CollKind::Weak {
                let target_is_coll = t.args.first().is_some_and(|a| {
                    !a.args.is_empty()
                        && matches!(
                            self.coll_ctor_named(&a.name),
                            Some(CollKind::List | CollKind::Map | CollKind::Set)
                        )
                });
                if !target_is_coll {
                    self.error(
                        codes::GENERICS_SEMA_PENDING,
                        format!(
                            "`{}`: a weak reference's target must be a `List`, `Map` or `Set` type",
                            t.render()
                        ),
                        t.span,
                    );
                    return FieldTy::Closed(Ty::Error);
                }
            }
            (GenericBase::Coll(k), b)
        } else if let Some(&gid) = self.generic_record_index.get(&t.name) {
            (
                GenericBase::Record(gid),
                self.generic_records[gid as usize].params.clone(),
            )
        } else if let Some(&geid) = self.generic_enum_index.get(&t.name) {
            (
                GenericBase::Enum(geid),
                self.generic_enums[geid as usize].params.clone(),
            )
        } else {
            let msg = if self.record_index.contains_key(&t.name)
                || self.enum_index.contains_key(&t.name)
            {
                format!(
                    "type `{}` is not generic and takes no type arguments",
                    t.name
                )
            } else {
                if self.name_failure(&t.name, t.span, Ns::Type) {
                    return FieldTy::Closed(Ty::Error);
                }
                format!("unknown generic type `{}`", t.name)
            };
            self.error(codes::GENERICS_SEMA_PENDING, msg, t.span);
            return FieldTy::Closed(Ty::Error);
        };
        // A declared slot that applies a generic base needs that base in the module (a prelude enum is emitted only
        // when some type mentions it; an open application in a slot is such a mention).
        self.mark_emitted(base);
        if t.args.len() != base_bounds.len() {
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "generic type `{}` expects {} type argument(s), found {}",
                    t.name,
                    base_bounds.len(),
                    t.args.len()
                ),
                t.span,
            );
            return FieldTy::Closed(Ty::Error);
        }
        let sub: Vec<FieldTy> = t
            .args
            .iter()
            .map(|a| self.resolve_generic_field(a, param_map, encl_bounds, true))
            .collect();
        // Defer the symbolic bound entailment: the referenced declarations' members may still be
        // incomplete during this resolution pass, so deriving an argument's capabilities now could be
        // vacuous. Validate after member resolution (`validate_deferred_open_app_bounds`).
        for (i, (arg, need)) in sub.iter().zip(base_bounds.iter()).enumerate() {
            if *need == crate::identity::CapabilitySet::EMPTY {
                continue; // an unbounded parameter position needs no entailment
            }
            self.deferred_open_app_checks.push(DeferredOpenAppBound {
                base,
                arg_text: t.args[i].render(),
                need: *need,
                arg: arg.clone(),
                encl_bounds: encl_bounds.to_vec(),
                span: t.args[i].span,
                base_name: t.name.to_string(),
                position: i,
            });
        }
        FieldTy::App(base, sub)
    }

    /// Validates (and drains) every deferred bound obligation recorded so far: the closed instantiations deferred
    /// during member resolution and the symbolic open-application obligations of generic declarations. Called once
    /// member resolution is complete, again after the generic-function signatures are collected, and a last time at
    /// the end of the analysis, so no recorded obligation is ever left unvalidated. Draining makes each call
    /// validate an obligation exactly once.
    fn discharge_deferred_bounds(&mut self) {
        self.validate_deferred_bounds();
        self.validate_deferred_open_app_bounds();
    }

    /// Validates every deferred open-application bound-entailment obligation now that all declaration
    /// members are resolved (so symbolic capability derivation is performed over complete declarations).
    fn validate_deferred_open_app_bounds(&mut self) {
        let checks = std::mem::take(&mut self.deferred_open_app_checks);
        for c in checks {
            let provided = self.field_symbolic_caps(&c.arg, &c.encl_bounds);
            if c.need.is_subset_of(provided) {
                continue;
            }
            let message = match c.base {
                GenericBase::Coll(k @ (CollKind::Map | CollKind::Set)) => format!(
                    "type argument `{}` of `{}` must be Hashable (it is used as a {})",
                    c.arg_text,
                    k.name(),
                    if k == CollKind::Map {
                        "key"
                    } else {
                        "set element"
                    }
                ),
                _ => format!(
                    "type argument #{} of `{}` does not satisfy its declared bounds",
                    c.position + 1,
                    c.base_name
                ),
            };
            self.error(codes::GENERICS_SEMA_PENDING, message, c.span);
        }
    }

    /// The **symbolic** capability set an open type expression provides at declaration time: a `Param(k)`
    /// provides the enclosing declaration's declared k-th bound; a closed type its derived capabilities; a
    /// nested open application provides what its base derives from its arguments' symbolic capabilities.
    fn field_symbolic_caps(
        &mut self,
        fty: &FieldTy,
        encl_bounds: &[crate::identity::CapabilitySet],
    ) -> crate::identity::CapabilitySet {
        match fty {
            FieldTy::Param(k) => encl_bounds
                .get(*k as usize)
                .copied()
                .unwrap_or(crate::identity::CapabilitySet::EMPTY),
            FieldTy::Closed(t) => self.ty_capabilities(*t),
            // A function type provides `Equatable` and `Printable`, whatever its components.
            FieldTy::Func(..) => crate::identity::CapabilitySet::from_slice(&[
                crate::identity::Capability::Equatable,
                crate::identity::Capability::Printable,
            ]),
            FieldTy::App(..) => {
                // A nested open application's symbolic capabilities = those of the open application built
                // with abstract arguments `Param(k)` carrying the enclosing declaration's bounds. Reuses
                // the memoized, cycle-safe, aggregate-budgeted derivation (termination + L9 bound). The
                // body-scoped memo (`Ty::Param`/`Ty::OpenApp`) is purged BEFORE and AFTER so this
                // declaration-time computation neither reads nor leaves capabilities scoped to a different
                // declaration/body.
                let n = encl_bounds.len();
                let ident: Vec<Ty> = (0..n as u32).map(Ty::Param).collect();
                let open_ty = self.subst_field_open(fty, &ident, Span::point(0));
                let saved =
                    std::mem::replace(&mut self.current_generic_bounds, encl_bounds.to_vec());
                self.caps_memo.retain(|k, _| !k.is_symbolic());
                let caps = self.ty_capabilities(open_ty);
                self.current_generic_bounds = saved;
                self.caps_memo.retain(|k, _| !k.is_symbolic());
                caps
            }
        }
    }

    /// Whether a type reference mentions any of the enclosing declaration's type parameters (a bare
    /// parameter name anywhere in the application tree).
    fn type_ref_mentions_param(t: &pura_ast::TypeRef, param_map: &HashMap<String, u32>) -> bool {
        if let Some(f) = &t.func {
            return f
                .params
                .iter()
                .chain(std::iter::once(&f.ret))
                .any(|a| Self::type_ref_mentions_param(a, param_map));
        }
        (t.args.is_empty() && param_map.contains_key(t.name.as_str()))
            || t.args
                .iter()
                .any(|a| Self::type_ref_mentions_param(a, param_map))
    }

    /// The declared bounds of the k-th parameter of the generic function body currently being checked
    /// (empty outside a generic body, or for an out-of-range index — fail-safe).
    fn param_bound(&self, k: u32) -> crate::identity::CapabilitySet {
        self.current_generic_bounds
            .get(k as usize)
            .copied()
            .unwrap_or(crate::identity::CapabilitySet::EMPTY)
    }

    /// The structural component types of a composite: a record's field types, every payload of every
    /// variant of an enum, or a generic instance's substituted components. Primitives/params/`Error` have
    /// none. Deterministic order.
    fn structural_components(&mut self, ty: Ty) -> Vec<Ty> {
        match ty {
            Ty::Record(i) => self.records[i as usize]
                .fields()
                .iter()
                .map(|(_, t)| *t)
                .collect(),
            Ty::Enum(i) => self.enums[i as usize]
                .variants()
                .iter()
                .flat_map(|v| v.payloads.iter().copied())
                .collect(),
            Ty::Instance(id) => self.instance_field_types(id),
            Ty::OpenApp(id) => self.open_app_component_types(id),
            _ => Vec::new(),
        }
    }

    /// The component types of a body-scoped open application `OpenApp(base, args)`: the base's fields (or
    /// every variant payload) substituted with the open `args` via the open (non-interning) substitution,
    /// so the components may themselves be `Param`/`OpenApp`. Used by the symbolic capability derivation.
    fn open_app_component_types(&mut self, id: u32) -> Vec<Ty> {
        let base = self.open_apps[id as usize].base;
        let args = self.open_apps[id as usize].args.clone();
        let slots: Vec<FieldTy> = self.base_slots(base);
        slots
            .iter()
            .map(|f| self.subst_field_open(f, &args, Span::point(0)))
            .collect()
    }

    /// Charges one unit of capability-derivation work against the aggregate budget (L9). Charged on **every**
    /// query and every edge traversed, **including memoized hits**, so repeated or
    /// shared lookups cannot escape the global budget. On exceed, sets `caps_exhausted` once (one controlled
    /// diagnostic) and derivation thereafter fails closed. Returns whether work may continue.
    fn charge_caps_work(&mut self) -> bool {
        if self.caps_exhausted {
            return false;
        }
        self.caps_work = self.caps_work.saturating_add(1);
        if self.caps_work > self.generics_limits.max_capability_derivation_work {
            self.caps_exhausted = true;
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "capability-derivation work limit exceeded (limit {})",
                    self.generics_limits.max_capability_derivation_work
                ),
                Span::point(0),
            );
            return false;
        }
        true
    }

    /// The effective capability set a type provides — the **memoized, iterative, cycle-safe, globally
    /// budgeted** structural derivation. Each distinct type is computed
    /// once (`caps_memo`); a bounded explicit work-stack keeps derivation **stack-safe** regardless of
    /// nesting depth; cycles fail **closed** (no capabilities); every query/edge charges the aggregate L9
    /// budget. An exhausted or cyclic derivation is **never** reported as satisfying a bound. `Error` is
    /// poison (all capabilities, so a prior diagnostic does not cascade into a spurious bound violation).
    fn ty_capabilities(&mut self, ty: Ty) -> crate::identity::CapabilitySet {
        use crate::identity::CapabilitySet;
        if !self.charge_caps_work() {
            return CapabilitySet::EMPTY; // budget exhausted: fail closed (not satisfaction)
        }
        if let Some(&c) = self.caps_memo.get(&ty) {
            return c;
        }
        self.ensure_caps(ty);
        self.caps_memo
            .get(&ty)
            .copied()
            .unwrap_or(CapabilitySet::EMPTY)
    }

    /// Fills `caps_memo` for `root` and all its dependencies **iteratively** (explicit work-stack, no native
    /// recursion — stack-safe for any nesting depth). Post-order: a composite is computed only once every
    /// component is memoized. Cycles (a type reachable from itself) fail closed. Charges L9 per edge.
    fn ensure_caps(&mut self, root: Ty) {
        use crate::identity::{primitive_capabilities, Capability, CapabilitySet};
        if self.caps_memo.contains_key(&root) {
            return;
        }
        let composite_supported = CapabilitySet::from_slice(&[
            Capability::Equatable,
            Capability::Hashable,
            Capability::Printable,
        ]);
        // Stack frames: (type, expanded?). `on_path` (a set → O(1) membership) holds composites currently
        // being expanded, for cycle detection. `expanded == false` pushes children; `true` computes after
        // children are memoized. Each composite's structural components are materialized **once** (cached in
        // `components`) and reused at the compute step, so the substitution work they entail is done — and
        // charged — once per node, not twice.
        let mut stack: Vec<(Ty, bool)> = vec![(root, false)];
        let mut on_path: HashSet<Ty> = HashSet::new();
        let mut components: HashMap<Ty, Vec<Ty>> = HashMap::new();
        while let Some((ty, expanded)) = stack.pop() {
            if self.caps_memo.contains_key(&ty) {
                continue;
            }
            let is_composite = matches!(
                ty,
                Ty::Record(_) | Ty::Enum(_) | Ty::Instance(_) | Ty::OpenApp(_)
            );
            if !expanded {
                if !is_composite {
                    let leaf = match ty {
                        Ty::Param(k) => self.param_bound(k),
                        Ty::Error => CapabilitySet::all(),
                        // A function type is Equatable (by value identity) and Printable (opaque
                        // rendering), never Hashable or Comparable, whatever its components.
                        Ty::Func(_) | Ty::OpenFunc(_) => CapabilitySet::from_slice(&[
                            Capability::Equatable,
                            Capability::Printable,
                        ]),
                        // An opaque value type: exactly its declared capabilities, never derived.
                        Ty::Opaque(v) => self.opaque_caps(v),
                        prim => primitive_capabilities(prim),
                    };
                    self.caps_memo.insert(ty, leaf);
                    continue;
                }
                if on_path.contains(&ty) {
                    // Cycle: ill-formed (occurs-check rejects it); fail closed — never "satisfies".
                    self.caps_memo.insert(ty, CapabilitySet::EMPTY);
                    continue;
                }
                on_path.insert(ty);
                stack.push((ty, true));
                let comps = self.structural_components(ty);
                for comp in &comps {
                    if !self.charge_caps_work() {
                        // Budget exhausted mid-traversal: fail closed for everything still on the path.
                        self.caps_memo.insert(ty, CapabilitySet::EMPTY);
                        return;
                    }
                    if !self.caps_memo.contains_key(comp) {
                        stack.push((*comp, false));
                    }
                }
                components.insert(ty, comps);
            } else {
                on_path.remove(&ty);
                // A collection is Equatable and Printable as far as its type arguments are, never Hashable;
                // a weak reference is Equatable and Printable whatever its target.
                let coll = self.coll_kind_of(ty);
                let mut result = if coll.is_some() {
                    CapabilitySet::from_slice(&[Capability::Equatable, Capability::Printable])
                } else {
                    composite_supported
                };
                let comps_matter = coll != Some(CollKind::Weak);
                for comp in components
                    .get(&ty)
                    .into_iter()
                    .flatten()
                    .filter(|_| comps_matter)
                {
                    let cc = self
                        .caps_memo
                        .get(comp)
                        .copied()
                        .unwrap_or(CapabilitySet::EMPTY);
                    result = result.intersect(cc);
                }
                self.caps_memo.insert(ty, result);
            }
        }
    }

    fn ty_is_equatable(&mut self, ty: Ty) -> bool {
        self.ty_capabilities(ty)
            .contains(crate::identity::Capability::Equatable)
    }

    fn ty_is_printable(&mut self, ty: Ty) -> bool {
        self.ty_capabilities(ty)
            .contains(crate::identity::Capability::Printable)
    }

    /// Whether `ty` has the capability a native catalog bound requires.
    fn ty_has_bound(&mut self, ty: Ty, bound: Bound) -> bool {
        match bound {
            Bound::Any => true,
            Bound::Printable => self.ty_is_printable(ty),
            Bound::Hashable => self
                .ty_capabilities(ty)
                .contains(crate::identity::Capability::Hashable),
        }
    }

    fn ty_is_comparable(&mut self, ty: Ty) -> bool {
        self.ty_capabilities(ty)
            .contains(crate::identity::Capability::Comparable)
    }

    /// Whether a type's structural expansion is **infinite** (its component graph reaches itself). Explicit
    /// cycle detection via an on-path set `visiting`: a type revisited on the current path is
    /// infinite. Used to reject recursive generic instantiations (`record Loop<T>{x:Loop<Int>}`), which a
    /// finite value representation cannot hold (the generic analogue of the non-generic recursion ban).
    /// Charges one unit of occurs-check (substitution/traversal) work against the aggregate L7 budget.
    /// Returns whether work may continue; on exceed, sets `subst_exhausted` once and emits one controlled
    /// diagnostic. The occurs-check fails **closed** once exhausted (treats the type as unverifiable).
    fn charge_subst_work(&mut self) -> bool {
        self.charge_subst_work_n(1)
    }

    /// Charges `n` units of L7 substitution/traversal work at once (used to meter all component edges of a
    /// node up front, including non-generic Record/Enum components whose materialization does no
    /// substitution). Fails **closed** on exhaustion.
    fn charge_subst_work_n(&mut self, n: u64) -> bool {
        if self.subst_exhausted {
            return false;
        }
        self.subst_work = self.subst_work.saturating_add(n);
        if self.subst_work > self.generics_limits.max_substitution_work {
            self.subst_exhausted = true;
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "generic finiteness analysis exceeded its work budget (limit {})",
                    self.generics_limits.max_substitution_work
                ),
                Span::point(0),
            );
            return false;
        }
        true
    }

    /// Charges `n` units of generic-call inference work against the aggregate L8 budget **before** the
    /// inference is performed. On exceed (or `u64` saturation), sets `infer_exhausted` once, emits one
    /// controlled diagnostic, and returns `false` so the caller fails **closed** (resolves the call to
    /// `Ty::Error`). Charging the whole operation's size up front bounds the *complete* inference
    /// operation, not merely each per-call step.
    fn charge_infer_work(&mut self, n: u64) -> bool {
        if self.infer_exhausted {
            return false;
        }
        self.infer_work = self.infer_work.saturating_add(n);
        if self.infer_work > self.generics_limits.max_inference_work {
            self.infer_exhausted = true;
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "generic inference work limit exceeded (limit {})",
                    self.generics_limits.max_inference_work
                ),
                Span::point(0),
            );
            return false;
        }
        true
    }

    /// Charges `n` generated symbolic `TypeExpr` nodes against the aggregate L5 (`max_type_expr_nodes`)
    /// budget **before** they are retained. On exceed (or saturation), sets `type_expr_exhausted` once,
    /// emits one controlled diagnostic, and returns `false` so the caller fails **closed**.
    fn charge_type_expr_nodes(&mut self, n: u64) -> bool {
        if self.type_expr_exhausted {
            return false;
        }
        self.type_expr_nodes = self.type_expr_nodes.saturating_add(n);
        if self.type_expr_nodes > u64::from(self.generics_limits.max_type_expr_nodes) {
            self.type_expr_exhausted = true;
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "generic type expressions exceed the node limit ({})",
                    self.generics_limits.max_type_expr_nodes
                ),
                Span::point(0),
            );
            return false;
        }
        true
    }

    /// Number of nodes in an open type expression (`FieldTy`): a leaf is 1, an application is 1 + the
    /// nodes of its arguments. Depth is already bounded (L4) at construction, so this recursion is bounded.
    fn field_ty_nodes(f: &FieldTy) -> u64 {
        match f {
            FieldTy::Param(_) | FieldTy::Closed(_) => 1,
            FieldTy::App(_, sub) => 1 + sub.iter().map(Self::field_ty_nodes).sum::<u64>(),
            FieldTy::Func(ps, r) => {
                1 + ps.iter().map(Self::field_ty_nodes).sum::<u64>() + Self::field_ty_nodes(r)
            }
        }
    }

    /// Precomputes the conservative structural cost of every generic declaration **once**, after the
    /// declarations are built (member resolution + function collection) and before body checking. A later
    /// per-construction/per-call L8 charge reads this O(1) value instead of re-traversing the declaration's
    /// metadata. Function cost is the signature only (params + param_types + return), never the body arena.
    /// Precomputes each enum's occurs-check component cost (variants + total payloads), for both the
    /// non-generic (`enums`) and generic (`generic_enums`) tables, once after member resolution. Read O(1)
    /// by the occurs-check so an enum node's component edges are charged before materialization without
    /// re-summing variant payloads (payload-free variants are accounted via the variant count).
    fn precompute_occurs_costs(&mut self) {
        self.enum_occurs_cost = self
            .enums
            .iter()
            .map(|e| {
                e.variants().len() as u64
                    + e.variants()
                        .iter()
                        .map(|v| v.payloads.len() as u64)
                        .sum::<u64>()
            })
            .collect();
        self.generic_enum_occurs_cost = self
            .generic_enums
            .iter()
            .map(|e| {
                e.variants().len() as u64
                    + e.variants()
                        .iter()
                        .map(|(_, p)| p.len() as u64)
                        .sum::<u64>()
            })
            .collect();
    }

    fn precompute_generic_costs(&mut self) {
        self.generic_record_cost = self
            .generic_records
            .iter()
            .map(|d| {
                (d.params.len() + d.fields().len()) as u64
                    + d.fields()
                        .iter()
                        .map(|(_, f)| Self::field_ty_nodes(f))
                        .sum::<u64>()
            })
            .collect();
        self.generic_enum_cost = self
            .generic_enums
            .iter()
            .map(|d| {
                (d.params.len() + d.variants().len()) as u64
                    + d.variants()
                        .iter()
                        .flat_map(|(_, payloads)| payloads.iter())
                        .map(Self::field_ty_nodes)
                        .sum::<u64>()
            })
            .collect();
        self.generic_func_cost = self
            .generic_funcs
            .iter()
            .map(|d| {
                (d.params.len() + d.param_types.len()) as u64
                    + d.param_types.iter().map(Self::field_ty_nodes).sum::<u64>()
                    + Self::field_ty_nodes(&d.ret)
            })
            .collect();
    }

    /// Whether a composite type is a value-typed component (occurs-check only descends these).
    fn is_occurs_composite(ty: Ty) -> bool {
        matches!(ty, Ty::Record(_) | Ty::Enum(_) | Ty::Instance(_))
    }

    /// The number of value-typed components an occurs-check composite expands into, computed WITHOUT
    /// materializing (or substituting) them — so the occurs-check can charge the component edges of a node
    /// (including non-generic Record/Enum components, whose materialization does no substitution) **before**
    /// traversing them.
    fn occurs_component_count(&self, ty: Ty) -> u64 {
        match ty {
            // Records: field count is O(1). Enums: the precomputed occurs cost (variants + total payloads),
            // so the variant traversal is not repeated and payload-free variants are still accounted.
            Ty::Record(i) => self.records[i as usize].fields().len() as u64,
            Ty::Enum(i) => self.enum_occurs_cost[i as usize],
            Ty::Instance(id) => match self.instances[id as usize].base {
                GenericBase::Record(r) => self.generic_records[r as usize].fields().len() as u64,
                GenericBase::Enum(e) => self.generic_enum_occurs_cost[e as usize],
                GenericBase::Coll(k) => k.arity() as u64,
            },
            _ => 0,
        }
    }

    /// Whether a type's structural expansion is **infinite** — i.e. it can reach a cycle through
    /// value-typed components (`record Loop<T> { x: Loop<Int> }`). A finite value representation cannot
    /// hold such a type, so it is rejected (the generic analogue of the non-generic record recursion ban).
    ///
    /// Implemented as an **iterative, explicit-stack** post-order DFS — stack safety does **not** depend
    /// on native recursion depth or on memoization, so a deep acyclic chain (e.g. 20 000 nested distinct
    /// records reached through one instance) is handled in constant native stack. A back-edge to a node on
    /// the current DFS path (`on_path`) is a cycle (the node, and every ancestor that reaches it, is
    /// infinite). Proven-finite nodes are memoized (`finite_memo`) so a shared DAG is visited once, not
    /// exponentially. Every node expansion charges the aggregate L7 budget; on exhaustion the check fails
    /// **closed** (treats the root as unverifiable → infinite) and **never caches a node as finite**
    /// (`finite_memo` is written only for a node proven finite with the budget intact).
    ///
    /// `finite_memo` / `infinite` keys are only `Record`/`Enum`/`Instance` — all **module-global canonical**
    /// identities. Body-scoped `Param`/`OpenApp` are non-composite here and never descended, so no
    /// body-scoped identity is ever cached (the cache lives for the whole analysis, which is sound only
    /// for path-independent, module-stable identities).
    fn type_is_infinite(&mut self, root: Ty) -> bool {
        if !Self::is_occurs_composite(root) {
            return false;
        }
        if self.finite_memo.get(&root) == Some(&false) {
            return false; // proven finite earlier — do not re-traverse a shared subgraph
        }
        // `false` phase = pre-visit (discover + push children); `true` phase = post-visit (decide). Each
        // composite's components are materialized **once** (cached in `components`) and reused at the decide
        // step, so their substitution work is done — and charged to L7 — once per node, not twice.
        let mut stack: Vec<(Ty, bool)> = vec![(root, false)];
        let mut on_path: HashSet<Ty> = HashSet::new();
        let mut infinite: HashSet<Ty> = HashSet::new();
        let mut components: HashMap<Ty, Vec<Ty>> = HashMap::new();
        while let Some((ty, post)) = stack.pop() {
            if self.finite_memo.get(&ty) == Some(&false) || infinite.contains(&ty) {
                continue; // already decided (finite or infinite) — skip duplicate pushes
            }
            if !post {
                if on_path.contains(&ty) {
                    // Back-edge to a node on the current DFS path: it reaches itself → infinite.
                    infinite.insert(ty);
                    continue;
                }
                // Charge this node's component EDGES against L7 **before** materializing/traversing them
                // (≥ 1 so a leaf composite is still metered). This meters non-generic Record/Enum component
                // traversal — whose materialization performs no L7-charged substitution — in addition to the
                // substitution of generic instances (which `structural_components` charges internally).
                let edges = self.occurs_component_count(ty).max(1);
                if !self.charge_subst_work_n(edges) {
                    return true; // L7 exhausted: fail closed (root treated as unverifiable)
                }
                on_path.insert(ty);
                stack.push((ty, true));
                // Single-stack LIFO DFS fully blackens a shared descendant before any sibling reaches it,
                // so a node is `on_path` iff it is a genuine ancestor (no false cycles from duplicate
                // pushes; the decided-check above skips the duplicates).
                let comps = self.structural_components(ty);
                // Materialization itself charges L7 (generic-instance substitution). If it exhausted the
                // budget, fail **closed** immediately: the components may be incomplete (`Ty::Error`), so an
                // exhausted analysis must NOT continue and be read as a successful finiteness proof.
                if self.subst_exhausted {
                    return true;
                }
                for comp in &comps {
                    if Self::is_occurs_composite(*comp)
                        && self.finite_memo.get(comp) != Some(&false)
                        && !infinite.contains(comp)
                    {
                        stack.push((*comp, false));
                    }
                }
                components.insert(ty, comps);
            } else {
                on_path.remove(&ty);
                let inf = components
                    .get(&ty)
                    .into_iter()
                    .flatten()
                    .any(|c| infinite.contains(c));
                if inf {
                    infinite.insert(ty);
                } else if !self.subst_exhausted {
                    // Cache finite ONLY when proven with the budget intact: an exhausted or incomplete
                    // analysis never becomes cached proof of finiteness.
                    self.finite_memo.insert(ty, false);
                }
            }
        }
        infinite.contains(&root)
    }

    /// Rejects recursive generic instantiations (one controlled diagnostic per offending generic base).
    /// Runs after member resolution so every instance's substituted component graph is known.
    fn reject_infinite_instances(&mut self) {
        let mut seen_bases: Vec<GenericBase> = Vec::new();
        // Checking an instance substitutes its open-application fields, which can intern NEW closed
        // instances (e.g. checking `Wrap<Int>` interns `Box<Int>`). Re-read the length each iteration so
        // those are checked too. Interning is bounded by L3 (fail-closed), so the loop terminates.
        let mut id = 0usize;
        while id < self.instances.len() {
            if self.type_is_infinite(Ty::Instance(id as u32)) {
                let base = self.instances[id].base;
                // A collection is never the offending definition: a cycle through one is reported at the record or
                // enum that reaches itself (the definition-level recursion check).
                if !matches!(base, GenericBase::Coll(_)) && !seen_bases.contains(&base) {
                    seen_bases.push(base);
                }
            }
            id += 1;
        }
        for base in seen_bases {
            // Report each offending base at most once across all occurs-check sweeps.
            if self.recursive_reported.contains(&base) {
                continue;
            }
            self.recursive_reported.push(base);
            let (span, name) = match base {
                GenericBase::Record(r) => (
                    self.generic_record_spans[r as usize],
                    self.generic_records[r as usize].name.clone(),
                ),
                GenericBase::Enum(e) => (
                    self.generic_enum_spans[e as usize],
                    self.generic_enums[e as usize].name.clone(),
                ),
                GenericBase::Coll(_) => continue,
            };
            self.error(
                codes::RECURSIVE_RECORD,
                format!(
                    "generic type `{}` is instantiated recursively; a finite value representation is required",
                    presented(&name)
                ),
                span,
            );
        }
    }

    /// The concrete (substituted) component types of a generic instance: a record's fields, or every
    /// payload of every variant of an enum. Used by the structural capability derivations and the
    /// occurs-check; order is deterministic.
    fn instance_field_types(&mut self, id: u32) -> Vec<Ty> {
        let base = self.instances[id as usize].base;
        let args = self.instances[id as usize].args.clone();
        // Clone the open slots out first (dropping the immutable borrow of `self`), then substitute —
        // substitution needs `&mut self` to intern nested closed applications.
        let slots: Vec<FieldTy> = self.base_slots(base);
        slots
            .iter()
            .map(|f| self.subst_field(f, &args, Span::point(0)))
            .collect()
    }

    /// Substitutes concrete type arguments into an open type expression, yielding a concrete [`Ty`].
    /// `Param(k)` → the k-th argument; `Closed(t)` → `t`; `App(base, sub)` → the interned
    /// `Ty::Instance` of `base` applied to the substituted sub-expressions (so an open application such as
    /// `Box<T>` becomes `Box<Int>` when `T = Int`). Substitution interns (O(1) per node), so an open
    /// application never leaves an un-interned open type in the concrete universe. If any
    /// substituted argument is `Ty::Error`, the application collapses to `Ty::Error`.
    fn subst_field(&mut self, fty: &FieldTy, args: &[Ty], span: Span) -> Ty {
        // Every substitution step is charged against the aggregate L7 budget (not only the occurs-check),
        // so repeated re-substitution of an instance's slots across traversals cannot do unbounded
        // aggregate work. On exhaustion, fail **closed**: collapse to `Ty::Error` (poison) rather than
        // continue building a type on an exhausted analysis.
        if !self.charge_subst_work() {
            return Ty::Error;
        }
        match fty {
            FieldTy::Param(k) => args.get(*k as usize).copied().unwrap_or(Ty::Error),
            FieldTy::Closed(t) => *t,
            FieldTy::App(base, sub) => {
                let sargs: Vec<Ty> = sub
                    .iter()
                    .map(|s| self.subst_field(s, args, span))
                    .collect();
                if sargs.contains(&Ty::Error) {
                    return Ty::Error;
                }
                self.intern_instance(*base, sargs, span)
            }
            FieldTy::Func(ps, r) => self.subst_func(ps, r, args, span, false),
        }
    }

    /// Substitutes into an open function type's components (`open`: through [`Analyzer::subst_field_open`], else
    /// [`Analyzer::subst_field`]) and interns the result, which [`Analyzer::intern_func_type`] routes to the
    /// concrete table or to the body-scoped open arena according to the substituted components.
    fn subst_func(
        &mut self,
        ps: &[FieldTy],
        r: &FieldTy,
        args: &[Ty],
        span: Span,
        open: bool,
    ) -> Ty {
        let mut sp = Vec::with_capacity(ps.len());
        for x in ps.iter().chain(std::iter::once(r)) {
            let t = if open {
                self.subst_field_open(x, args, span)
            } else {
                self.subst_field(x, args, span)
            };
            if t == Ty::Error {
                return Ty::Error;
            }
            sp.push(t);
        }
        let ret = sp.pop().unwrap_or(Ty::Error);
        self.intern_func_type(sp, ret, span)
    }

    /// Interns a body-scoped open application into the open-application arena, returning its
    /// `Ty::OpenApp` index. Equal `(base, args)` reuse one index (structural identity, for the
    /// parameter pass-through rule). Never enters the concrete instance universe.
    /// Interns a **symbolic** open application (at least one argument is `Ty::Param`/`Ty::OpenApp`). Like the
    /// concrete universe, it enforces the depth limit (L4) and the aggregate retained-node budget (L5) —
    /// scope-appropriately: L3 (distinct concrete instances) does **not** apply to symbolic applications.
    /// Checks precede retention; both fail **closed**.
    fn intern_open_app(&mut self, base: GenericBase, args: Vec<Ty>, span: Span) -> Ty {
        self.mark_emitted(base);
        if let Some(&i) = self.open_app_index.get(&(base, args.clone())) {
            return Ty::OpenApp(i); // already interned; its depth/nodes were charged at creation
        }
        // L4 depth (symbolic): `1 + the deepest argument's depth` (open-app or concrete), covering nesting
        // produced by inference/substitution, not only explicit syntax.
        let depth = 1 + args.iter().map(|a| self.type_depth(*a)).max().unwrap_or(0);
        if self.generics_limits.check_depth(depth).is_err() {
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "generic type nesting too deep (limit {})",
                    self.generics_limits.max_instantiation_depth
                ),
                span,
            );
            return Ty::Error;
        }
        // L5 retained nodes (aggregate, generated symbolic): charge this new node + its argument slots
        // before retaining it.
        if !self.charge_type_expr_nodes(1 + args.len() as u64) {
            return Ty::Error;
        }
        let i = self.open_apps.len() as u32;
        self.open_apps.push(OpenAppData {
            base,
            args: args.clone(),
        });
        self.open_app_depths.push(depth);
        let res = args.iter().any(|&a| self.resource_bearing(a));
        self.open_app_res.push(res);
        self.open_app_index.insert((base, args), i);
        Ty::OpenApp(i)
    }

    /// Substitutes a slot's open type expression with a generic BODY's arguments: a parameter `Param(k)`
    /// becomes `args[k]`, a closed type is itself, and an application is **canonicalized** through
    /// [`Analyzer::intern_instance`] — so if the substituted arguments turn out fully concrete it becomes a
    /// concrete `Ty::Instance` (canonical identity), and only a genuinely symbolic result becomes a
    /// body-scoped `Ty::OpenApp`. An application is therefore symbolic because it *is* symbolic, not merely
    /// because substitution happened inside a generic context.
    fn subst_field_open(&mut self, fty: &FieldTy, args: &[Ty], span: Span) -> Ty {
        // Charged against the same aggregate L7 budget as the closed path (fail closed on exhaustion).
        if !self.charge_subst_work() {
            return Ty::Error;
        }
        match fty {
            FieldTy::Param(k) => args.get(*k as usize).copied().unwrap_or(Ty::Error),
            FieldTy::Closed(t) => *t,
            FieldTy::App(base, sub) => {
                let sargs: Vec<Ty> = sub
                    .iter()
                    .map(|s| self.subst_field_open(s, args, span))
                    .collect();
                if sargs.contains(&Ty::Error) {
                    return Ty::Error;
                }
                // Canonical routing: `intern_instance` sends fully-concrete args to the concrete universe
                // and symbolic args to the open-application universe, each depth/limit-checked.
                self.intern_instance(*base, sargs, span)
            }
            FieldTy::Func(ps, r) => self.subst_func(ps, r, args, span, true),
        }
    }

    /// The variant list of an enum-typed `ety` — a concrete `Ty::Enum`, a generic-enum `Ty::Instance`, or a
    /// generic-enum open application `Ty::OpenApp` inside a generic body — as ordered `(variant name, substituted
    /// payload types)`. `None` when `ety` is not an enum type. Used by pattern resolution and exhaustiveness so
    /// concrete, generic and open enums share one code path.
    /// The position and payload types of the variant `name` of the enum type `ety`, without materializing the other
    /// variants: `None` when `ety` is not an enum type, `Some(None)` when it has no such variant. Payloads are
    /// substituted exactly as `enum_view` substitutes them (charged and interned the same way), for this variant only.
    fn variant_position(&mut self, generic: bool, id: u32, name: &str) -> Option<usize> {
        if generic {
            self.generic_enums[id as usize].variant_position(name)
        } else {
            self.enums[id as usize].variant_position(name)
        }
    }

    fn enum_variant_named(&mut self, ety: Ty, name: &str) -> Option<Option<(usize, Vec<Ty>)>> {
        match ety {
            Ty::Enum(e) => {
                let found = self.variant_position(false, e, name);
                Some(found.map(|i| (i, self.enums[e as usize].variants()[i].payloads.clone())))
            }
            Ty::Instance(id) => {
                let base = self.instances[id as usize].base;
                let GenericBase::Enum(ge) = base else {
                    return None;
                };
                let Some(i) = self.variant_position(true, ge, name) else {
                    return Some(None);
                };
                let args = self.instances[id as usize].args.clone();
                let pls = self.generic_enums[ge as usize].variants()[i].1.clone();
                let tys = pls
                    .iter()
                    .map(|p| self.subst_field(p, &args, Span::point(0)))
                    .collect();
                Some(Some((i, tys)))
            }
            Ty::OpenApp(j) => {
                let (base, args) = {
                    let d = self.open_apps.get(j as usize)?;
                    (d.base, d.args.clone())
                };
                let GenericBase::Enum(ge) = base else {
                    return None;
                };
                let Some(i) = self.variant_position(true, ge, name) else {
                    return Some(None);
                };
                let pls = self.generic_enums[ge as usize].variants()[i].1.clone();
                let tys = pls
                    .iter()
                    .map(|p| self.subst_field_open(p, &args, Span::point(0)))
                    .collect();
                Some(Some((i, tys)))
            }
            _ => None,
        }
    }

    /// Whether `enum_view(ety)` is `Some`: an enum, an instance of a generic enum, or an open application of one —
    /// decided without materializing the variants.
    fn is_enum_type(&self, ety: Ty) -> bool {
        match ety {
            Ty::Enum(_) => true,
            Ty::Instance(id) => matches!(self.instances[id as usize].base, GenericBase::Enum(_)),
            Ty::OpenApp(j) => self
                .open_apps
                .get(j as usize)
                .is_some_and(|d| matches!(d.base, GenericBase::Enum(_))),
            _ => false,
        }
    }

    /// Structurally interns a concrete generic instantiation, returning its [`Ty::Instance`] index. Equal
    /// `(base, args)` reuse one index (so `Pair<Int,String>` is one type; swapped args are distinct).
    /// Enforces the aggregate distinct-instantiation limit (L3) fail-closed. On exceeding the limit it
    /// reports a controlled diagnostic at `span` and returns `Ty::Error`.
    /// Interns a generic application into the **concrete** instance universe — the single, central
    /// enforcement point for the closed-universe and depth invariants on every concrete-instance creation
    /// path (explicit annotation, construction, inference, and substitution).
    ///
    /// - **Closed-universe invariant:** the concrete universe holds ONLY closed concrete arguments.
    ///   If any argument is a body-scoped symbolic type (`Ty::Param`/`Ty::OpenApp`), this is a *symbolic*
    ///   application and is routed to the symbolic open-application representation — it NEVER enters
    ///   `instances`.
    /// - **Depth limit (L4):** the semantic instantiation depth is checked **before** the instance is
    ///   created, so inference-/substitution-produced nesting (not only explicit syntax) is bounded.
    fn intern_instance(&mut self, base: GenericBase, args: Vec<Ty>, span: Span) -> Ty {
        if !self.allow_resource_instance {
            for &a in &args {
                self.check_resource_position(a, "a type argument", span);
            }
        }
        self.mark_emitted(base);
        // Closed-universe invariant, centralized: a symbolic argument routes to the open-application table.
        if args.iter().any(|a| a.is_symbolic()) {
            return self.intern_open_app(base, args, span);
        }
        if let Some(&id) = self.instance_index.get(&(base, args.clone())) {
            return Ty::Instance(id); // already interned; its depth was checked at creation
        }
        // Semantic depth (L4) BEFORE creating the concrete instance. Depth is `1 + the deepest
        // concrete-instance argument's depth`, read from the interned arguments — so a chain produced by
        // inference (`Box{..Box{..}}`) or substitution is bounded, not only explicit nesting.
        let depth = 1 + args
            .iter()
            .map(|a| self.closed_depth(*a))
            .max()
            .unwrap_or(0);
        if self.generics_limits.check_depth(depth).is_err() {
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "generic instantiation nesting too deep (limit {})",
                    self.generics_limits.max_instantiation_depth
                ),
                span,
            );
            return Ty::Error;
        }
        if self.instances.len() as u64
            >= u64::from(self.generics_limits.max_distinct_instantiations)
        {
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "too many distinct generic instantiations (limit {})",
                    self.generics_limits.max_distinct_instantiations
                ),
                span,
            );
            return Ty::Error;
        }
        let id = self.instances.len() as u32;
        self.instances.push(InstanceData {
            base,
            args: args.clone(),
        });
        self.instance_depths.push(depth);
        let res = args.iter().any(|&a| self.resource_bearing(a));
        self.inst_res.push(res);
        self.instance_index.insert((base, args), id);
        self.closed_order.push(ClosedTypeRef::Instance(id));
        Ty::Instance(id)
    }

    // ---- const declarations ------------------------------------------------------------

    fn check_const_decl(&mut self, c: &ConstDecl) -> Ty {
        self.const_depth += 1;
        let init_ty = self.infer_expr(&c.init);
        self.const_depth -= 1;
        self.apply_annotation(c.ty.as_deref(), init_ty)
    }

    /// Resolves the declared type (if annotated) and reports a mismatch against the inferred
    /// initializer type. Returns the binding's effective type.
    fn apply_annotation(&mut self, ann: Option<&pura_ast::TypeRef>, init_ty: Ty) -> Ty {
        let Some(t) = ann else { return init_ty };
        let decl = self.resolve_type(t);
        self.check_annotation(t, decl, init_ty)
    }

    /// Checks an initializer's type against the resolved annotation `decl` and returns the declared type.
    fn check_annotation(&mut self, t: &pura_ast::TypeRef, decl: Ty, init_ty: Ty) -> Ty {
        if decl != Ty::Error && init_ty != Ty::Error && decl != init_ty {
            self.error(
                codes::ANNOTATION_MISMATCH,
                format!(
                    "annotation `{}` does not match initializer type `{}`",
                    self.ty_display(decl),
                    self.ty_display(init_ty)
                ),
                t.span,
            );
        }
        decl
    }

    // ---- blocks / statements -----------------------------------------------------------

    /// Checks a block in a fresh lexical scope. Returns `true` if the block definitely returns
    /// or diverges on all paths.
    fn check_block(&mut self, b: &Block) -> bool {
        self.push_scope();
        let mut terminated = false;
        let mut reported_unreachable = false;
        for st in &b.stmts {
            if terminated && !reported_unreachable {
                // Non-blocking warning (D2): the unreachable statement is still checked below,
                // so any type/reference error inside it is still reported as an error.
                self.warn(codes::UNREACHABLE, "unreachable code", stmt_span(st));
                reported_unreachable = true;
            }
            let t = self.check_stmt(st);
            terminated = terminated || t;
        }
        self.pop_scope();
        terminated
    }

    /// Checks a statement. Returns `true` if it is a definite terminator (a `return`, or an
    /// `if` whose branches all terminate).
    fn check_stmt(&mut self, st: &Stmt) -> bool {
        match st {
            Stmt::Binding {
                mutable,
                name,
                ty,
                init,
                ..
            } => {
                // An annotated binding initialized by a generic function used as a value: the annotation is the
                // expected type that fixes its type arguments, so it is resolved first.
                let decl_ty = match ty.as_ref() {
                    Some(t) if self.takes_expected(init) => {
                        let decl = self.resolve_type(t);
                        let init_ty = self.infer_expr_expecting(init, decl);
                        self.check_annotation(t, decl, init_ty)
                    }
                    _ => {
                        let init_ty = self.infer_expr(init);
                        self.apply_annotation(ty.as_deref(), init_ty)
                    }
                };
                if let Some(t) = ty.as_ref() {
                    self.check_resource_position(decl_ty, "the type of a binding", t.span);
                }
                let kind = if *mutable {
                    BindKind::Var
                } else {
                    BindKind::Let
                };
                // `let _ = e` is the explicit discard: it may repeat in one scope, each time a fresh binding `_` that
                // shadows the previous one (a repeated `let _` was previously a redeclaration error).
                if !*mutable && name.name == "_" {
                    // Only a previous `let _` is replaced; a `var _` or `const _` keeps the redeclaration rule.
                    let prev_is_let = self
                        .scopes
                        .last()
                        .and_then(|s| s.bindings.get("_"))
                        .is_some_and(|r| self.model.symbol(r.symbol).kind == SymbolKind::Let);
                    if prev_is_let {
                        if let Some(scope) = self.scopes.last_mut() {
                            scope.bindings.remove("_");
                        }
                    }
                }
                self.declare(name, decl_ty, kind);
                if let (false, Expr::Closure(c)) = (*mutable, init) {
                    if let Some(&sym) = self.model.decls.get(&name.id) {
                        self.closure_bound.insert(sym, c.id);
                    }
                }
                false
            }
            Stmt::Const(c) => {
                let ty = self.check_const_decl(c);
                self.declare(&c.name, ty, BindKind::Const);
                false
            }
            Stmt::Assign { target, value, .. } => {
                self.check_assign(target, value);
                false
            }
            Stmt::SetField { target, value, .. } => {
                self.check_set_field(target, value);
                false
            }
            Stmt::SetIndex { target, value, .. } => {
                self.check_set_index(target, value);
                false
            }
            Stmt::For(f) => {
                self.check_for(f);
                false
            }
            Stmt::Break { span } => {
                self.check_break_continue(true, *span);
                true
            }
            Stmt::Continue { span } => {
                self.check_break_continue(false, *span);
                true
            }
            Stmt::If { .. } => {
                // An `else if` chain may be arbitrarily long: it is checked by a loop, not recursion, in the
                // recursive order (each condition, then its block). The chain terminates (every path returns)
                // iff every then-block terminates and it ends in an `else` block that terminates.
                let mut all_then = true;
                let mut cur = st;
                loop {
                    let Stmt::If {
                        cond,
                        then_block,
                        else_branch,
                        ..
                    } = cur
                    else {
                        let tail = self.check_stmt(cur);
                        return all_then && tail;
                    };
                    self.check_condition(cond);
                    let then_t = self.check_block(then_block);
                    all_then = all_then && then_t;
                    match else_branch.as_deref() {
                        None => return false,
                        Some(ElseBranch::Block(b)) => {
                            let else_t = self.check_block(b);
                            return all_then && else_t;
                        }
                        Some(ElseBranch::If(inner)) => cur = inner,
                    }
                }
            }
            Stmt::While { cond, body, .. } => {
                self.check_condition(cond);
                self.loop_depth += 1;
                self.check_block(body);
                self.loop_depth -= 1;
                false
            }
            Stmt::Return { value, span } => {
                if self.closure_frames.last().is_some_and(|f| f.is_defer) {
                    self.error(
                        codes::DEFER_CONTROL,
                        "`return` cannot leave a `defer` body",
                        *span,
                    );
                }
                self.check_return(value.as_ref());
                if let Some(v) = value {
                    self.note_escape(v, EscapeKind::Returned);
                }
                true
            }
            Stmt::Expr(e) => {
                let ty = self.infer_expr(e);
                if let Some((kind, _)) = self.prelude_kind(ty) {
                    self.warn(
                        codes::UNUSED_FALLIBLE,
                        format!(
                            "this `{kind}` value is not used; handle it, or discard it explicitly with `let _ = …`"
                        ),
                        e.span(),
                    );
                }
                false
            }
            Stmt::Defer(d) => {
                self.check_defer(d);
                false
            }
            Stmt::Using(u) => self.check_using(u),
        }
    }

    /// Checks a `defer` statement (A3). Its body is analyzed as a zero-parameter closure created when the statement
    /// executes (captures follow the closure rules: a `let`/parameter is copied, a `var` is shared through a cell and
    /// must be function-free). A block body is an infallible cleanup; an expression body has type `Unit` (infallible)
    /// or `Result<Unit, Error>` (fallible). No `return` or `?` may leave the body (`E0037`); a fallible cleanup needs an
    /// enclosing function or closure returning `Result<T, Error>` (`E0038`); a resource cannot be captured (`E0040`).
    fn check_defer(&mut self, d: &pura_ast::DeferStmt) {
        let nesting = self.closure_limits.max_closure_nesting;
        if self.closure_frames.len() >= nesting {
            self.error(
                codes::FUNCTION_LIMIT,
                format!("closures are nested more than {nesting} deep"),
                d.span,
            );
            return;
        }
        let outer_ret = std::mem::replace(&mut self.current_ret, Ty::Unit);
        let floor = self.scopes.len();
        self.closure_frames.push(ClosureFrame {
            floor,
            span: d.span,
            captures: Vec::new(),
            index: HashMap::new(),
            over_limit: false,
            is_defer: true,
            outer_loops: std::mem::take(&mut self.loop_depth),
        });
        self.push_scope();
        let body_ty = match &d.body {
            pura_ast::DeferBody::Block(b) => {
                self.check_block(b);
                Ty::Unit
            }
            pura_ast::DeferBody::Expr(e) => self.infer_expr(e),
        };
        self.pop_scope();
        let frame = self.closure_frames.pop().expect("pushed above");
        self.loop_depth = frame.outer_loops;
        self.current_ret = outer_ret;
        let fallible = self.is_result_unit_error(body_ty);
        if body_ty != Ty::Unit && body_ty != Ty::Error && !fallible {
            self.error(
                codes::RETURN_TYPE,
                format!(
                    "a `defer` expression must have type `Unit` or `Result<Unit, Error>`, found `{}`",
                    self.ty_display(body_ty)
                ),
                d.span,
            );
        }
        if fallible && outer_ret != Ty::Error && !self.is_result_with_error(outer_ret) {
            self.error(
                codes::FALLIBLE_CLEANUP_CONTEXT,
                format!(
                    "a fallible `defer` needs an enclosing function or closure returning `Result<T, Error>`, found \
                     `{}`; handle the failure inside the cleanup instead",
                    self.ty_display(outer_ret)
                ),
                d.span,
            );
        }
        let ret = if fallible { body_ty } else { Ty::Unit };
        let ty = self.intern_func_type(Vec::new(), ret, d.span);
        self.model.closures.insert(
            d.id,
            ClosureInfo {
                captures: frame.captures,
                self_symbol: None,
                params: Vec::new(),
                ret,
                ty,
                escapes: Vec::new(),
            },
        );
        self.model.defers.insert(
            d.id,
            DeferInfo {
                fallible,
                ret: outer_ret,
            },
        );
    }

    /// Whether `ty` is exactly the prelude `Result<Unit, Error>`.
    fn is_result_unit_error(&self, ty: Ty) -> bool {
        matches!(self.prelude_kind(ty), Some(("Result", args)) if args == [Ty::Unit, Ty::ErrorValue])
    }

    /// The handle type a `using` initializer acquires, when it has the required shape: a direct call of an acquisition
    /// native returning a handle type, or a call returning `Result<H, Error>`/`Option<H>` immediately followed by `?`.
    fn acquisition_of(&self, init: &Expr) -> Option<u16> {
        let (call, tried) = match init {
            Expr::Try { expr, .. } => (expr.as_ref(), true),
            other => (other, false),
        };
        let Expr::Call { id, .. } = call else {
            return None;
        };
        let Some(Callable::Native(nid)) = self.model.calls.get(id) else {
            return None;
        };
        let ret = self.model.native(*nid)?.native.signature().ret;
        let h = match (ret, tried) {
            (Shape::Leaf(Leaf::Handle(h)), false) => h,
            (Shape::Result(Shape::Leaf(Leaf::Handle(h)), Shape::Leaf(Leaf::Error)), true)
            | (Shape::Option(Shape::Leaf(Leaf::Handle(h))), true) => *h,
            _ => return None,
        };
        self.catalog.handle_id(h)
    }

    /// Checks a `using` statement (A3). The initializer must acquire a resource ([`Analyzer::acquisition_of`];
    /// `E0039` otherwise). The binding is an immutable handle visible in the body; the resource is disposed when the
    /// body's scope exits. A disposer that can fail needs an enclosing function or closure returning
    /// `Result<T, Error>` (`E0038`). Returns whether the body definitely returns.
    fn check_using(&mut self, u: &pura_ast::UsingStmt) -> bool {
        // The initializer (and the call under its `?`) is the one position where an acquisition is expected.
        if let Expr::Try { expr, .. } = &u.init {
            self.resource_ok.insert(expr.id());
        }
        self.resource_ok.insert(u.init.id());
        let init_ty = self.infer_expr(&u.init);
        let handle = self
            .acquisition_of(&u.init)
            .filter(|&h| init_ty == Ty::Handle(h));
        match handle {
            Some(h) => {
                let fallible = self
                    .catalog
                    .handle_type_at(h)
                    .is_some_and(|d| d.def().fallible);
                if fallible
                    && self.current_ret != Ty::Error
                    && !self.is_result_with_error(self.current_ret)
                {
                    self.error(
                        codes::FALLIBLE_CLEANUP_CONTEXT,
                        format!(
                            "the disposal of `{}` can fail, so this `using` needs an enclosing function or closure \
                             returning `Result<T, Error>`, found `{}`",
                            self.ty_display(Ty::Handle(h)),
                            self.ty_display(self.current_ret)
                        ),
                        u.span,
                    );
                }
                if fallible {
                    // The disposal's result type: emitted so the run of the entry has a closed type.
                    if let Some(g) = self.prelude_geid("Result") {
                        self.intern_instance(
                            GenericBase::Enum(g),
                            vec![Ty::Unit, Ty::ErrorValue],
                            u.span,
                        );
                    }
                }
                self.model.usings.insert(
                    u.name.id,
                    UsingInfo {
                        handle: h,
                        fallible,
                        ret: self.current_ret,
                    },
                );
            }
            None if init_ty != Ty::Error => {
                self.error(
                    codes::USING_NOT_ACQUISITION,
                    format!(
                        "the initializer of `using` must acquire a resource: a call of an acquisition native returning \
                         a resource, or returning a `Result`/`Option` of one followed by `?`; found an expression of \
                         type `{}`",
                        self.ty_display(init_ty)
                    ),
                    u.init.span(),
                );
            }
            None => {}
        }
        self.push_scope();
        self.declare(&u.name, handle.map_or(Ty::Error, Ty::Handle), BindKind::Let);
        let terminates = self.check_block(&u.body);
        self.pop_scope();
        terminates
    }

    fn check_condition(&mut self, cond: &Expr) {
        let ty = self.infer_expr(cond);
        if ty != Ty::Error && ty != Ty::Bool {
            self.error(
                codes::COND_NOT_BOOL,
                format!("condition must be `Bool`, found `{}`", self.ty_display(ty)),
                cond.span(),
            );
        }
    }

    /// Checks a field assignment `lvalue.field = value` (A1.1): the lvalue must be a field access whose
    /// field type accepts the value, and the **root binding must be mutable (`var`)** — field mutation is
    /// a mutation of the binding (RFC-0003 C-ALPHA-TYPE-1; mutability is binding-level, enforced here in
    /// semantic analysis, not in the bytecode verifier).
    fn check_set_field(&mut self, target: &Expr, value: &Expr) {
        // A5 (E0064): a field write through an indexed collection element (`xs[i].f = v`, `m[k].f = v`, at any
        // depth of the field chain) is rejected: records are values, and the element would need a write-back.
        let mut cur = target;
        while let Expr::Field { base, .. } = cur {
            if let Expr::Index { span, .. } = &**base {
                self.error(
                    codes::INDEXED_FIELD_WRITE,
                    "cannot assign to a field of an indexed collection element; records are values: write the \
                     element instead (`xs[i] = P { … }`)",
                    *span,
                );
                self.infer_expr(target);
                self.infer_expr(value);
                return;
            }
            cur = base;
        }
        // A generic function used as a value takes its type arguments from the field's type, so the lvalue is
        // inferred first in that case only.
        let (value_ty, target_ty) = if self.takes_expected(value) {
            let target_ty = self.infer_expr(target);
            (self.infer_expr_expecting(value, target_ty), target_ty)
        } else {
            let value_ty = self.infer_expr(value);
            // Infer (and type-check) the lvalue — reports non-record base / unknown field.
            (value_ty, self.infer_expr(target))
        };
        // The root of the lvalue must be a mutable binding.
        if let Some(root) = lvalue_root(target) {
            if let Some(res) = self.resolve(&root.name, root.span) {
                if !res.mutable {
                    self.error(
                        codes::ASSIGN_IMMUTABLE,
                        format!(
                            "cannot assign to a field of immutable `{}` (use `var`)",
                            root.name
                        ),
                        root.span,
                    );
                }
            }
        }
        if target_ty != Ty::Error && value_ty != Ty::Error && target_ty != value_ty {
            self.error(
                codes::ASSIGN_TYPE,
                format!(
                    "cannot assign `{}` to a field of type `{}`",
                    self.ty_display(value_ty),
                    self.ty_display(target_ty)
                ),
                target.span(),
            );
        }
    }

    fn check_assign(&mut self, target: &Ident, value: &Expr) {
        // The target's declared type is the expected type of a generic function used as a value (a pure lookup;
        // the target is resolved and recorded below as usual).
        let value_ty = match self.lookup(&target.name) {
            Some(r) => self.infer_expr_expecting(value, r.ty),
            None => self.infer_expr(value),
        };
        let Some(res) = self.resolve(&target.name, target.span) else {
            self.error(
                codes::ASSIGN_UNKNOWN,
                format!("cannot assign to unknown variable `{}`", target.name),
                target.span,
            );
            return;
        };
        // Record the resolved reference of the assignment target (use site → symbol).
        self.model.uses.insert(target.id, res.symbol);
        if !res.mutable {
            self.error(
                codes::ASSIGN_IMMUTABLE,
                format!("cannot assign to immutable `{}` (use `var`)", target.name),
                target.span,
            );
            return;
        }
        if res.ty != Ty::Error && value_ty != Ty::Error && res.ty != value_ty {
            self.error(
                codes::ASSIGN_TYPE,
                format!(
                    "cannot assign `{}` to variable `{}` of type `{}`",
                    self.ty_display(value_ty),
                    target.name,
                    self.ty_display(res.ty)
                ),
                target.span,
            );
        }
    }

    fn check_return(&mut self, value: Option<&Expr>) {
        let expected = self.current_ret;
        let ty = value.map_or(Ty::Unit, |e| self.infer_expr_expecting(e, expected));
        if ty != Ty::Error && expected != Ty::Error && ty != expected {
            let span = value.map_or_else(|| Span::point(0), Expr::span);
            self.error(
                codes::RETURN_TYPE,
                format!(
                    "return type mismatch: expected `{}`, found `{}`",
                    self.ty_display(expected),
                    self.ty_display(ty)
                ),
                span,
            );
        }
    }

    // ---- expressions -------------------------------------------------------------------

    /// Infers the type of `e` and records it in the model (keyed by the expression's `NodeId`).
    fn infer_expr(&mut self, e: &Expr) -> Ty {
        if matches!(e, Expr::Binary { .. } | Expr::Field { .. }) {
            return self.infer_spine(e);
        }
        let ty = self.infer_expr_inner(e);
        self.model.expr_types.insert(e.id(), ty);
        self.check_intrinsic_use(ty, e.span());
        if self.resource_bearing(ty) && !self.resource_ok.contains(&e.id()) {
            self.error(
                codes::RESOURCE_ESCAPE,
                format!(
                    "a value of type `{}` holds a native resource and cannot be used here: a resource is only \
                     acquired by `using` and passed, by its binding, to a parameter of exactly its type",
                    self.ty_display(ty)
                ),
                e.span(),
            );
        }
        ty
    }

    /// Types a left spine of binary operators and field accesses (`a + b + …`, `r.a.b…`) **iteratively**. Such
    /// a chain is built by a loop in the parser and may be arbitrarily long, so recursing along it would exhaust
    /// the native stack. The innermost operand is typed first, then each link bottom-up — its right operand (a
    /// binary operator) or its field — which is exactly the order of the recursive definition, so diagnostics
    /// and recorded types are unchanged. Right operands are nested expressions, bounded by the syntax-depth
    /// guard.
    fn infer_spine(&mut self, top: &Expr) -> Ty {
        let mut spine: Vec<&Expr> = Vec::new();
        let mut cur = top;
        loop {
            match cur {
                Expr::Binary { lhs, .. } => {
                    spine.push(cur);
                    cur = lhs;
                }
                Expr::Field { base, .. } => {
                    spine.push(cur);
                    cur = base;
                }
                _ => break,
            }
        }
        let mut ty = self.infer_expr(cur);
        for node in spine.iter().rev() {
            ty = match node {
                Expr::Binary { op, rhs, span, .. } => self.infer_binary(*op, ty, rhs, *span),
                Expr::Field { field, span, .. } => self.infer_field(ty, field, *span),
                _ => unreachable!("only binary and field links are collected"),
            };
            self.model.expr_types.insert(node.id(), ty);
            self.check_intrinsic_use(ty, node.span());
        }
        ty
    }

    fn infer_expr_inner(&mut self, e: &Expr) -> Ty {
        match e {
            Expr::Int { .. } => Ty::Int,
            Expr::Float { .. } => Ty::Float,
            Expr::Bool { .. } => Ty::Bool,
            Expr::Str { .. } => Ty::Str,
            Expr::Name(ident) => self.infer_name(ident),
            Expr::Unary { op, expr, span, .. } => self.infer_unary(*op, expr, *span),
            Expr::Binary { .. } | Expr::Field { .. } => {
                unreachable!("binary and field chains are typed by `infer_spine`")
            }
            Expr::Call {
                id,
                callee,
                type_args,
                args,
                ..
            } if type_args.is_empty() && self.weak_is_prelude(&callee.name) => {
                let t = self.infer_weak_call(*id, callee, args);
                self.note_escapes(args, EscapeKind::PassedAsArgument);
                t
            }
            Expr::Call {
                id,
                callee,
                type_args,
                args,
                ..
            } => {
                let t = self.infer_call(*id, callee, type_args, args);
                let kind = if self.model.prelude_ctors.contains(id) {
                    EscapeKind::StoredInComposite
                } else {
                    EscapeKind::PassedAsArgument
                };
                self.note_escapes(args, kind);
                t
            }
            Expr::Apply {
                id,
                callee,
                type_args,
                args,
                span,
            } => {
                // A5: a member call on a collection or weak value is resolved statically on the receiver's type.
                if let Expr::Field {
                    base,
                    field,
                    span: fspan,
                    ..
                } = &**callee
                {
                    let bt = self.infer_expr(base);
                    if self.coll_parts(bt).is_some() {
                        if !type_args.is_empty() {
                            return self.reject_member_type_args(bt, field, args);
                        }
                        return self.infer_coll_method(*id, bt, field, args, *span);
                    }
                    // A method declared by the receiver's type, when the type has no field of that name.
                    if let Some(t) =
                        self.try_infer_method_call(*id, bt, field, type_args, args, *span)
                    {
                        return t;
                    }
                    if !type_args.is_empty() {
                        return self.reject_member_type_args(bt, field, args);
                    }
                    let ct = self.infer_field(bt, field, *fspan);
                    self.model.expr_types.insert(callee.id(), ct);
                    self.check_intrinsic_use(ct, callee.span());
                    let t = self.infer_apply_typed(callee, ct, args, *span);
                    self.note_escapes(args, EscapeKind::PassedAsArgument);
                    return t;
                }
                // The parser attaches type arguments only to a method call (a field callee); a syntax tree built
                // otherwise is rejected, never silently accepted.
                if !type_args.is_empty() {
                    for x in args {
                        self.infer_expr(x);
                    }
                    self.error(
                        codes::GENERICS_SEMA_PENDING,
                        "type arguments are only allowed on a method call, `recv.name::<…>(…)`",
                        *span,
                    );
                    return Ty::Error;
                }
                let t = self.infer_apply(callee, args, *span);
                self.note_escapes(args, EscapeKind::PassedAsArgument);
                t
            }
            Expr::ListLit { elems, span, .. } => {
                if self.const_depth > 0 {
                    self.error(
                        codes::NON_CONST,
                        "a collection literal is not a constant expression",
                        *span,
                    );
                    return Ty::Error;
                }
                self.infer_list_lit(elems, *span)
            }
            Expr::MapLit { entries, span, .. } => {
                if self.const_depth > 0 {
                    self.error(
                        codes::NON_CONST,
                        "a collection literal is not a constant expression",
                        *span,
                    );
                    return Ty::Error;
                }
                self.infer_map_lit(entries, *span)
            }
            Expr::Index {
                base, index, span, ..
            } => {
                if self.const_depth > 0 {
                    self.error(
                        codes::NON_CONST,
                        "an index step is not a constant expression",
                        *span,
                    );
                    return Ty::Error;
                }
                self.infer_index(base, index, *span)
            }
            Expr::GenericName {
                id,
                name,
                type_args,
                ..
            } => self.infer_generic_name(*id, name, type_args),
            Expr::RecordLit {
                type_name,
                type_args,
                fields,
                span,
                ..
            } => {
                // A record literal is not a constant expression (constant expressions are primitive); reported before
                // any (generic) record metadata is consulted.
                if self.const_depth > 0 {
                    self.error(
                        codes::NON_CONST,
                        "a record literal is not a constant expression",
                        *span,
                    );
                    return Ty::Error;
                }
                let t = self.infer_record_lit(type_name, type_args, fields, *span);
                for f in fields {
                    self.note_escape(&f.value, EscapeKind::StoredInComposite);
                }
                t
            }
            Expr::EnumCtor {
                enum_name,
                variant,
                member_type_args,
                args,
                ..
            } if !member_type_args.is_empty()
                && self.assoc_member_of(enum_name, &variant.name).is_none() =>
            {
                for x in args.iter() {
                    self.infer_expr(x);
                }
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!(
                        "`{}::{}` is not a generic associated function: it takes no type arguments of its own",
                        enum_name.name, variant.name
                    ),
                    variant.span,
                );
                Ty::Error
            }
            Expr::EnumCtor {
                id,
                enum_name,
                type_args,
                variant,
                args,
                span,
                ..
            } if self.coll_ctor_named(&enum_name.name).is_some() => {
                let k = self
                    .coll_ctor_named(&enum_name.name)
                    .expect("checked by the guard");
                self.infer_coll_assoc(*id, k, type_args, variant, args, *span)
            }
            Expr::EnumCtor {
                id,
                enum_name,
                type_args,
                variant,
                member_type_args,
                args,
                span,
            } if self.assoc_member_of(enum_name, &variant.name).is_some() => {
                let key = self
                    .assoc_member_of(enum_name, &variant.name)
                    .expect("checked by the guard");
                self.infer_assoc_call(
                    *id,
                    key,
                    enum_name,
                    type_args,
                    variant,
                    member_type_args,
                    args,
                    *span,
                )
            }
            Expr::EnumCtor {
                enum_name,
                type_args,
                variant,
                args,
                ..
            } => {
                let t = self.infer_enum_ctor(enum_name, type_args, variant, args);
                self.note_escapes(args, EscapeKind::StoredInComposite);
                t
            }
            Expr::Match {
                scrutinee,
                arms,
                span,
                ..
            } => self.infer_match(scrutinee, arms, *span),
            Expr::Try { id, expr, span } => self.infer_try(*id, expr, *span),
            Expr::Closure(c) => self.infer_closure(
                c.id,
                c.name.as_ref(),
                &c.params,
                c.ret.as_ref(),
                &c.body,
                c.span,
            ),
        }
    }

    /// Types a closure literal (A2): its parameters and return type are written, so its type is
    /// `fn(params) -> ret` (`Unit` when `-> R` is omitted). Its body is checked once, with `return` returning from
    /// the closure; the bindings of enclosing functions and closures it uses are its captures (see
    /// [`Analyzer::note_reference`]). The literal's own name, if any, is an immutable binding visible only inside
    /// the body. The nesting limit (L17) is checked before the body is entered.
    fn infer_closure(
        &mut self,
        id: NodeId,
        name: Option<&Ident>,
        params: &[pura_ast::Param],
        ret: Option<&pura_ast::TypeRef>,
        body: &Block,
        span: Span,
    ) -> Ty {
        if self.const_depth > 0 {
            self.error(
                codes::NON_CONST,
                "a closure is not a constant expression",
                span,
            );
            return Ty::Error;
        }
        if params.len() > MAX_COMPOSITE_MEMBERS {
            self.error(
                codes::REPRESENTATION_LIMIT,
                format!(
                    "a closure has {} parameters; at most {MAX_COMPOSITE_MEMBERS} are supported (the bytecode stores \
                     the count in 16 bits)",
                    params.len()
                ),
                span,
            );
            return Ty::Error;
        }
        let nesting = self.closure_limits.max_closure_nesting;
        if self.closure_frames.len() >= nesting {
            self.error(
                codes::FUNCTION_LIMIT,
                format!("closures are nested more than {nesting} deep"),
                span,
            );
            return Ty::Error;
        }
        if params.len() > MAX_FUNCTION_TYPE_PARAMS {
            self.error(
                codes::FUNCTION_LIMIT,
                format!(
                    "a closure has {} parameters (limit {MAX_FUNCTION_TYPE_PARAMS})",
                    params.len()
                ),
                span,
            );
            return Ty::Error;
        }
        let ptys: Vec<Ty> = params.iter().map(|p| self.resolve_type(&p.ty)).collect();
        let rty = ret.map_or(Ty::Unit, |t| self.resolve_type(t));
        if let Some(t) = ret {
            self.check_resource_position(rty, "a closure return type", t.span);
        }
        let ty = if ptys.contains(&Ty::Error) || rty == Ty::Error {
            Ty::Error
        } else {
            self.intern_func_type(ptys.clone(), rty, span)
        };
        let saved_ret = std::mem::replace(&mut self.current_ret, rty);
        let floor = self.scopes.len();
        self.closure_frames.push(ClosureFrame {
            floor,
            span,
            captures: Vec::new(),
            index: HashMap::new(),
            over_limit: false,
            is_defer: false,
            outer_loops: std::mem::take(&mut self.loop_depth),
        });
        self.push_scope(); // the literal's own name
        let self_symbol = name.and_then(|n| {
            self.declare(n, ty, BindKind::Let);
            self.model.decls.get(&n.id).copied()
        });
        self.push_scope(); // parameters
        for (p, t) in params.iter().zip(&ptys) {
            self.declare(&p.name, *t, BindKind::Param);
        }
        let terminates = self.check_block(body);
        if rty != Ty::Unit && rty != Ty::Error && !terminates {
            self.error(
                codes::MISSING_RETURN,
                format!(
                    "closure must return a value of type `{}` on all paths",
                    self.ty_display(rty)
                ),
                span,
            );
        }
        self.pop_scope();
        self.pop_scope();
        let frame = self.closure_frames.pop().expect("pushed above");
        self.loop_depth = frame.outer_loops;
        self.current_ret = saved_ret;
        self.model.closures.insert(
            id,
            ClosureInfo {
                captures: frame.captures,
                self_symbol,
                params: ptys,
                ret: rty,
                ty,
                escapes: Vec::new(),
            },
        );
        ty
    }

    /// Records an escape of the closure value `e` denotes, when it is a closure literal or an immutable binding
    /// initialized with one (escape metadata; no effect on typing).
    fn note_escape(&mut self, e: &Expr, kind: EscapeKind) {
        let lit = match e {
            Expr::Closure(c) => Some(c.id),
            Expr::Name(ident) => self
                .model
                .uses
                .get(&ident.id)
                .and_then(|s| self.closure_bound.get(s))
                .copied(),
            _ => None,
        };
        if let Some(info) = lit.and_then(|l| self.model.closures.get_mut(&l)) {
            info.escapes.push(EscapeSite {
                kind,
                span: e.span(),
            });
        }
    }

    fn note_escapes(&mut self, es: &[Expr], kind: EscapeKind) {
        for e in es {
            self.note_escape(e, kind);
        }
    }

    /// Type-checks an enum constructor `EnumName::Variant(args)` (A1.2): `EnumName` must be a known enum,
    /// `Variant` one of its variants, and the arguments must match the variant's positional payload arity
    /// and types (checked at sema). Result type is the enum type. Argument expressions are
    /// always inferred first so their node types are recorded even when the constructor is ill-formed.
    fn infer_enum_ctor(
        &mut self,
        enum_name: &Ident,
        type_args: &[pura_ast::TypeRef],
        variant: &Ident,
        args: &[Expr],
    ) -> Ty {
        // A3 expected-type completion: the expected type supplied by the context (taken at entry, so a payload
        // constructor never sees its parent's), used only when this constructor needs it.
        let expected = self.expected_ctor.take();
        // An enum constructor is not a constant expression (constant expressions are primitive). This is reported
        // before any generic metadata is consulted.
        if self.const_depth > 0 {
            self.error(
                codes::NON_CONST,
                "an enum constructor is not a constant expression",
                variant.span,
            );
            return Ty::Error;
        }
        if let Some(geid) = self.generic_enum_named(enum_name) {
            if type_args.is_empty() {
                if let Some(x) = expected {
                    if let Some(t) =
                        self.infer_generic_ctor_expected(enum_name, variant, args, geid, x)
                    {
                        return t;
                    }
                }
            }
        }
        // A generic function used as a payload value of a non-generic enum's variant takes the declared payload type
        // as its expected type.
        let arg_tys: Vec<(Ty, Span)> = args
            .iter()
            .enumerate()
            .map(|(i, a)| {
                let ty = match self.declared_payload_ty(enum_name, variant, i, a) {
                    Some(t) => self.infer_expr_expecting(a, t),
                    None => self.infer_expr(a),
                };
                (ty, a.span())
            })
            .collect();
        // A1.3: a generic enum constructor (`Opt::Some(1)` inferred, or `Opt::<Int>::None` turbofish).
        if self.generic_enum_named(enum_name).is_some() {
            return self.infer_generic_enum_ctor(enum_name, type_args, variant, &arg_tys, None);
        }
        // Type arguments on a known non-generic enum. An unknown name falls through to the "not an enum"
        // diagnostic below, so it is never reported as an existing type.
        if !type_args.is_empty() && self.enum_index.contains_key(&enum_name.name) {
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "type `{}` is not generic and takes no type arguments",
                    enum_name.name
                ),
                enum_name.span,
            );
            return Ty::Error;
        }
        let Some(&idx) = self.enum_index.get(&enum_name.name) else {
            self.report_not_an_enum(enum_name);
            return Ty::Error;
        };
        // Clone the variant's payload types to avoid borrowing `self` across the diagnostic calls below.
        let Some(payloads) = self
            .variant_position(false, idx, &variant.name)
            .map(|i| self.enums[idx as usize].variants()[i].payloads.clone())
        else {
            self.error(
                codes::ENUM_SHAPE,
                format!(
                    "enum `{}` has no variant `{}`",
                    enum_name.name, variant.name
                ),
                variant.span,
            );
            return Ty::Error;
        };
        if arg_tys.len() != payloads.len() {
            self.error(
                codes::ENUM_SHAPE,
                format!(
                    "variant `{}::{}` takes {} payload argument(s), found {}",
                    enum_name.name,
                    variant.name,
                    payloads.len(),
                    arg_tys.len()
                ),
                variant.span,
            );
            // Still yield the enum type: arity is wrong but the intended type is known (reduces cascades).
            return Ty::Enum(idx);
        }
        for (i, (aty, aspan)) in arg_tys.iter().enumerate() {
            let pty = payloads[i];
            if *aty != Ty::Error && pty != Ty::Error && *aty != pty {
                self.error(
                    codes::ENUM_SHAPE,
                    format!(
                        "payload {} of `{}::{}` expects `{}`, found `{}`",
                        i,
                        enum_name.name,
                        variant.name,
                        self.ty_display(pty),
                        self.ty_display(*aty)
                    ),
                    *aspan,
                );
            }
        }
        Ty::Enum(idx)
    }

    /// A3 expected-type completion of a generic enum constructor without type arguments. Applies only when the
    /// constructor needs it ([`Analyzer::ctor_needs_expected`]) and the expected type is an instance or open
    /// application of the same generic enum; otherwise returns `None` and the inherited path types the constructor.
    /// The extra work is charged to the inference budget (L8) **before** the expected arguments are read: one unit per
    /// type parameter. Each payload is inferred with its substituted payload type as expected type (so nested
    /// constructors complete too); arguments fixed by payloads are never overridden by the expected type.
    fn infer_generic_ctor_expected(
        &mut self,
        enum_name: &Ident,
        variant: &Ident,
        args: &[Expr],
        geid: u32,
        expected: Ty,
    ) -> Option<Ty> {
        let (base, eargs_len) = match expected {
            Ty::Instance(i) => {
                let d = self.instances.get(i as usize)?;
                (d.base, d.args.len())
            }
            Ty::OpenApp(j) => {
                let d = self.open_apps.get(j as usize)?;
                (d.base, d.args.len())
            }
            _ => return None,
        };
        if base != GenericBase::Enum(geid) {
            return None;
        }
        let nparams = self.generic_enums[geid as usize].params.len();
        if eargs_len != nparams {
            return None;
        }
        if !self.charge_infer_work(nparams as u64) {
            return Some(Ty::Error);
        }
        let eargs: Vec<Ty> = match expected {
            Ty::Instance(i) => self.instances[i as usize].args.clone(),
            Ty::OpenApp(j) => self.open_apps[j as usize].args.clone(),
            _ => return None,
        };
        let payloads: Option<Vec<FieldTy>> = self
            .variant_position(true, geid, &variant.name)
            .map(|i| self.generic_enums[geid as usize].variants()[i].1.clone());
        let arg_tys: Vec<(Ty, Span)> = args
            .iter()
            .enumerate()
            .map(|(i, a)| {
                let ty = match payloads.as_ref().and_then(|p| p.get(i)) {
                    Some(pt) if self.takes_expected(a) => {
                        let et = self.subst_field_open(pt, &eargs, a.span());
                        if et == Ty::Error {
                            self.infer_expr(a)
                        } else {
                            self.infer_expr_expecting(a, et)
                        }
                    }
                    _ => self.infer_expr(a),
                };
                (ty, a.span())
            })
            .collect();
        Some(self.infer_generic_enum_ctor(enum_name, &[], variant, &arg_tys, Some(&eargs)))
    }

    /// Type-checks a **generic** enum constructor (`Opt::Some(1)` inferred, or `Opt::<Int>::None` turbofish):
    /// resolve or infer the concrete type arguments, gate them against the parameters' bounds, check the
    /// payload arguments against the substituted payload types, and return the interned instance type.
    fn infer_generic_enum_ctor(
        &mut self,
        enum_name: &Ident,
        type_args: &[pura_ast::TypeRef],
        variant: &Ident,
        arg_tys: &[(Ty, Span)],
        expected_args: Option<&[Ty]>,
    ) -> Ty {
        let geid = self
            .generic_enum_named(enum_name)
            .expect("a generic enum constructor names a generic enum");
        // Bound the COMPLETE construction-inference operation against L8 **before** the metadata clone and
        // the variant scan. The charge is the enum's precomputed structural cost — which includes the
        // number of variants (so payload-free variants are accounted) and every payload's nested TypeExpr
        // nodes, read O(1) with no re-traversal — plus the provided arguments. It covers the declaration
        // clone, the variant lookup, and the payload inference + bound checks. Fail closed on exhaustion.
        let infer_cost = self.generic_enum_cost[geid as usize].saturating_add(arg_tys.len() as u64);
        if !self.charge_infer_work(infer_cost) {
            return Ty::Error;
        }
        // Only the parameters and this variant's payloads are copied (not the whole definition), and the variant is
        // found through the per-enum name index rather than by scanning every variant.
        let params = self.generic_enums[geid as usize].params.clone();
        let nparams = params.len();
        let Some(open_payloads) = self
            .variant_position(true, geid, &variant.name)
            .map(|i| self.generic_enums[geid as usize].variants()[i].1.clone())
        else {
            self.error(
                codes::ENUM_SHAPE,
                format!(
                    "enum `{}` has no variant `{}`",
                    enum_name.name, variant.name
                ),
                variant.span,
            );
            return Ty::Error;
        };

        // Concrete type arguments: turbofish when given, else inferred from the payload argument types.
        let args: Vec<Ty> = if type_args.is_empty() {
            let mut inferred: Vec<Option<Ty>> = vec![None; nparams];
            if arg_tys.len() == open_payloads.len() {
                // Local structural inference over the payload types, within the work charged above.
                let roots: Vec<InferRoot<'_>> = open_payloads
                    .iter()
                    .zip(arg_tys.iter())
                    .map(|(declared, &(actual, span))| InferRoot {
                        declared,
                        actual,
                        span,
                    })
                    .collect();
                if !self.unify_structural(&roots, 0, &mut inferred, &enum_name.name, infer_cost) {
                    return Ty::Error;
                }
            }
            (0..nparams)
                .map(|k| {
                    // A3: an argument the payloads leave unfixed is completed from the expected type.
                    let completed =
                        inferred[k].or_else(|| expected_args.and_then(|e| e.get(k).copied()));
                    completed.unwrap_or_else(|| {
                        // The turbofish advice is given only when the enum's spelling names this very enum here: a
                        // prelude enum whose name is ambiguous or shadowed in this module cannot be written.
                        let nameable = self.generic_enum_index.get(&enum_name.name).copied()
                            == Some(geid);
                        let advice = if nameable {
                            format!("use turbofish `{}::<…>::{}`", enum_name.name, variant.name)
                        } else {
                            format!(
                                "`{}` cannot be named in this module, so give the constructor its type from the context (for example an argument or return of a known type)",
                                enum_name.name
                            )
                        };
                        self.error(
                            codes::GENERICS_SEMA_PENDING,
                            format!(
                                "cannot infer type argument #{} of `{}`; {advice}",
                                k + 1,
                                enum_name.name,
                            ),
                            variant.span,
                        );
                        Ty::Error
                    })
                })
                .collect()
        } else {
            if type_args.len() != nparams {
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!(
                        "generic type `{}` expects {} type argument(s), found {}",
                        enum_name.name,
                        nparams,
                        type_args.len()
                    ),
                    enum_name.span,
                );
                return Ty::Error;
            }
            type_args.iter().map(|t| self.resolve_type(t)).collect()
        };

        // Capability gating.
        let mut ok = !args.contains(&Ty::Error);
        for (i, (&arg, &need)) in args.iter().zip(params.iter()).enumerate() {
            if arg == Ty::Error {
                continue;
            }
            if !need.is_subset_of(self.ty_capabilities(arg)) {
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!(
                        "type argument #{} of `{}` does not satisfy its declared bounds",
                        i + 1,
                        enum_name.name
                    ),
                    enum_name.span,
                );
                ok = false;
            }
        }

        // Payload arity + per-payload type check against the substituted payload types.
        if arg_tys.len() != open_payloads.len() {
            self.error(
                codes::ENUM_SHAPE,
                format!(
                    "variant `{}::{}` takes {} payload argument(s), found {}",
                    enum_name.name,
                    variant.name,
                    open_payloads.len(),
                    arg_tys.len()
                ),
                variant.span,
            );
            ok = false;
        } else {
            for (i, (pfty, (aty, aspan))) in open_payloads.iter().zip(arg_tys.iter()).enumerate() {
                let expected = self.subst_field(pfty, &args, *aspan);
                if *aty != Ty::Error && expected != Ty::Error && *aty != expected {
                    let (ev, av) = (self.ty_display(expected), self.ty_display(*aty));
                    self.error(
                        codes::ENUM_SHAPE,
                        format!(
                            "payload {i} of `{}::{}` expects `{ev}`, found `{av}`",
                            enum_name.name, variant.name
                        ),
                        *aspan,
                    );
                }
            }
        }

        if !ok {
            return Ty::Error;
        }
        self.intern_instance(GenericBase::Enum(geid), args, enum_name.span)
    }

    /// Type-checks a record literal `TypeName { f: expr, … }`: the type must be a known record, every
    /// declared field must be initialized exactly once with a value of the field's type, and no unknown
    /// field may appear (named construction only). Result type is the record type.
    fn infer_record_lit(
        &mut self,
        type_name: &Ident,
        type_args: &[pura_ast::TypeRef],
        fields: &[pura_ast::FieldInit],
        span: Span,
    ) -> Ty {
        // Infer every field value first (records the value types regardless of the type being valid). A generic
        // function used as the value of a declared field of a non-generic record takes that field's type as its
        // expected type.
        let value_tys: Vec<(String, Ty, Span)> = fields
            .iter()
            .map(|fi| {
                let expected = self.declared_field_ty(type_name, &fi.name.name, &fi.value);
                let ty = match expected {
                    Some(t) => self.infer_expr_expecting(&fi.value, t),
                    None => self.infer_expr(&fi.value),
                };
                (fi.name.name.to_string(), ty, fi.span)
            })
            .collect();
        // A1.3: a generic record literal (`Pair { … }` inferred, or `Pair::<Int,String> { … }` turbofish).
        if self.generic_record_index.contains_key(&type_name.name) {
            return self.infer_generic_record_lit(type_name, type_args, &value_tys, span);
        }
        // Type arguments on a known non-generic record. An unknown name falls through to the "not a record
        // type" diagnostic below, so it is never reported as an existing type.
        if !type_args.is_empty() && self.record_index.contains_key(&type_name.name) {
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "type `{}` is not generic and takes no type arguments",
                    type_name.name
                ),
                type_name.span,
            );
            return Ty::Error;
        }
        let Some(&idx) = self.record_index.get(&type_name.name) else {
            if !self.name_failure(&type_name.name, type_name.span, Ns::Type) {
                self.error(
                    codes::RECORD_SHAPE,
                    format!("`{}` is not a record type", type_name.name),
                    type_name.span,
                );
            }
            return Ty::Error;
        };
        // A record with a private field is constructed with a literal only in its own module. The values were
        // inferred above (their own diagnostics stand); the shape is not checked against fields the module may not
        // name.
        if !self.check_construction_visible(RecordRef::Plain(idx), type_name) {
            return Ty::Record(idx);
        }
        // Every check below is linear in the literal and the declaration (no pairwise scan), and reports what a
        // pairwise scan reports, in the same order.
        //
        // Duplicate initializers: each initializer is reported once for every earlier initializer of its name.
        // Once the diagnostic budget is exhausted every further diagnostic is dropped, so the scan stops there.
        let mut positions: HashMap<&str, Vec<usize>> = HashMap::new();
        for (j, (n, _, _)) in value_tys.iter().enumerate() {
            positions.entry(n.as_str()).or_default().push(j);
        }
        'dups: for (i, (n, _, _)) in value_tys.iter().enumerate() {
            let same = &positions[n.as_str()];
            for &j in &same[same.partition_point(|&k| k <= i)..] {
                if self.diags.budget_exhausted() {
                    break 'dups;
                }
                self.error(
                    codes::RECORD_SHAPE,
                    format!("duplicate field `{}` in record literal", value_tys[j].0),
                    value_tys[j].2,
                );
            }
        }
        // Unknown fields.
        for (fname, _, fspan) in &value_tys {
            if self.records[idx as usize].field_position(fname).is_none() {
                self.error(
                    codes::RECORD_SHAPE,
                    format!("record `{}` has no field `{}`", type_name.name, fname),
                    *fspan,
                );
            }
        }
        // Missing fields + type mismatches (each declared field must appear exactly once, right type); a field
        // given more than once is checked against its first initializer.
        for k in 0..self.records[idx as usize].fields().len() {
            let (dname, dty) = &self.records[idx as usize].fields()[k];
            let dty = *dty;
            match positions
                .get(dname.as_str())
                .map(|same| &value_tys[same[0]])
            {
                None => {
                    let msg = format!(
                        "missing field `{}` for record `{}`",
                        presented(dname),
                        type_name.name
                    );
                    self.error(codes::RECORD_SHAPE, msg, span);
                }
                Some((_, vty, vspan)) => {
                    if *vty != Ty::Error && dty != Ty::Error && *vty != dty {
                        let msg = format!(
                            "field `{}` expects `{}`, found `{}`",
                            presented(dname),
                            self.ty_display(dty),
                            self.ty_display(*vty)
                        );
                        self.error(codes::RECORD_SHAPE, msg, *vspan);
                    }
                }
            }
        }
        Ty::Record(idx)
    }

    /// Type-checks a **generic** record literal (`Pair { … }` inferred, or `Pair::<Int,String> { … }`
    /// turbofish): resolve or infer the concrete type arguments, gate them against the parameters' bounds,
    /// validate the field set against the (substituted) declaration, and return the interned instance type.
    fn infer_generic_record_lit(
        &mut self,
        type_name: &Ident,
        type_args: &[pura_ast::TypeRef],
        value_tys: &[(String, Ty, Span)],
        span: Span,
    ) -> Ty {
        let gid = self.generic_record_index[&type_name.name];
        // A record with a private field is constructed with a literal only in its own module (an O(1) check, before
        // any inference work).
        if !self.check_construction_visible(RecordRef::Generic(gid), type_name) {
            return Ty::Error;
        }
        // Bound the COMPLETE construction-inference operation against L8 **before** doing any of it,
        // including before cloning the declaration. The charge is the record's precomputed structural cost
        // (declared fields + their nested TypeExpr nodes + type parameters, read O(1) with no re-traversal)
        // plus the provided fields. Once the provided values are indexed by name (below), every step — the
        // inference scan, the per-parameter bound checks, and the field-set validation — is linear, so this
        // bound is faithful and covers the declaration clone. Charge up front (saturating) and fail closed.
        let infer_cost =
            self.generic_record_cost[gid as usize].saturating_add(value_tys.len() as u64);
        if !self.charge_infer_work(infer_cost) {
            return Ty::Error;
        }
        let def = self.generic_records[gid as usize].clone();
        let nparams = def.params.len();

        // Index the provided values by field name ONCE (O(provided)), so no step performs a repeated linear
        // scan. Duplicate provided fields are reported here (the quadratic pairwise comparison is gone); the
        // first occurrence is kept (matching the previous first-match behavior).
        let mut value_index: HashMap<&str, (Ty, Span)> = HashMap::with_capacity(value_tys.len());
        for (n, t, sp) in value_tys {
            if value_index.contains_key(n.as_str()) {
                self.error(
                    codes::RECORD_SHAPE,
                    format!("duplicate field `{n}` in record literal"),
                    *sp,
                );
            } else {
                value_index.insert(n.as_str(), (*t, *sp));
            }
        }
        // Declared field names, for the O(1) unknown-field check.
        let declared_names: HashSet<&str> = def.fields().iter().map(|(n, _)| n.as_str()).collect();

        // Concrete type arguments: turbofish when given, else inferred from the field values.
        let args: Vec<Ty> = if type_args.is_empty() {
            let mut inferred: Vec<Option<Ty>> = vec![None; nparams];
            // Local structural inference over the declared field types (declaration order), within the work
            // charged above.
            let roots: Vec<InferRoot<'_>> = def
                .fields()
                .iter()
                .filter_map(|(fname, declared)| {
                    let &(actual, span) = value_index.get(fname.as_str())?;
                    Some(InferRoot {
                        declared,
                        actual,
                        span,
                    })
                })
                .collect();
            if !self.unify_structural(&roots, 0, &mut inferred, &type_name.name, infer_cost) {
                return Ty::Error;
            }
            (0..nparams)
                .map(|k| {
                    inferred[k].unwrap_or_else(|| {
                        self.error(
                            codes::GENERICS_SEMA_PENDING,
                            format!(
                                "cannot infer type argument #{} of `{}`; use turbofish `{}::<…>`",
                                k + 1,
                                type_name.name,
                                type_name.name
                            ),
                            span,
                        );
                        Ty::Error
                    })
                })
                .collect()
        } else {
            if type_args.len() != nparams {
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!(
                        "generic type `{}` expects {} type argument(s), found {}",
                        type_name.name,
                        nparams,
                        type_args.len()
                    ),
                    type_name.span,
                );
                return Ty::Error;
            }
            type_args.iter().map(|t| self.resolve_type(t)).collect()
        };

        // Capability gating: each concrete argument satisfies its parameter's declared bounds.
        let mut ok = true;
        for (i, (&arg, &need)) in args.iter().zip(def.params.iter()).enumerate() {
            if arg == Ty::Error {
                ok = false;
                continue;
            }
            if !need.is_subset_of(self.ty_capabilities(arg)) {
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!(
                        "type argument #{} of `{}` does not satisfy its declared bounds",
                        i + 1,
                        type_name.name
                    ),
                    type_name.span,
                );
                ok = false;
            }
        }

        // Field-set validation against the generic declaration (each via the O(1) name index): unknown
        // provided fields, then missing fields and each provided value vs the SUBSTITUTED field type.
        // (Duplicate provided fields were already reported while building the index.)
        for (fname, _, fspan) in value_tys {
            if !declared_names.contains(fname.as_str()) {
                self.error(
                    codes::RECORD_SHAPE,
                    format!("record `{}` has no field `{}`", type_name.name, fname),
                    *fspan,
                );
            }
        }
        for (dname, dfty) in def.fields() {
            let expected = self.subst_field(dfty, &args, Span::point(0));
            match value_index.get(dname.as_str()) {
                None => self.error(
                    codes::RECORD_SHAPE,
                    format!(
                        "missing field `{}` for record `{}`",
                        presented(dname),
                        type_name.name
                    ),
                    span,
                ),
                Some(&(vty, vspan)) => {
                    if vty != Ty::Error && expected != Ty::Error && vty != expected {
                        let (ev, vv) = (self.ty_display(expected), self.ty_display(vty));
                        self.error(
                            codes::RECORD_SHAPE,
                            format!("field `{}` expects `{ev}`, found `{vv}`", presented(dname)),
                            vspan,
                        );
                    }
                }
            }
        }

        if !ok || args.contains(&Ty::Error) {
            return Ty::Error;
        }
        self.intern_instance(GenericBase::Record(gid), args, span)
    }

    /// The type `ty` as written in source (`Pair<Int, Bool>`, `fn(Int) -> Int`), for diagnostics, under two
    /// presentation budgets. Types are shared DAGs whose tree form can be exponentially large, so at most
    /// [`TY_DISPLAY_NODES`] type nodes are rendered and the rest of the type is elided as `…`; this bounds the
    /// rendering work and recursion depth. Names are as long as their declarations, so the result is also limited to
    /// [`TY_DISPLAY_BYTES`] bytes: a longer rendering keeps its longest prefix that ends on a character boundary and
    /// leaves room for a final `…`. No text beyond that budget is copied, and traversal stops once it is spent. A
    /// rendering within both budgets is complete. The budgets apply to one rendering, not to a whole diagnostic or
    /// compilation; they limit presentation only, not which names or types a program may use.
    fn ty_display(&self, ty: Ty) -> String {
        let mut r = TyRendering::new(TY_DISPLAY_NODES, TY_DISPLAY_BYTES);
        self.ty_display_into(ty, &mut r);
        r.out
    }

    fn ty_display_into(&self, ty: Ty, r: &mut TyRendering) {
        if r.closed() {
            return;
        }
        if r.nodes_left == 0 {
            r.push(TY_ELISION);
            return;
        }
        r.nodes_left -= 1;
        match ty {
            Ty::Instance(id) => {
                let inst = &self.instances[id as usize];
                let base = match inst.base {
                    GenericBase::Record(g) => self.generic_records[g as usize].name.as_str(),
                    GenericBase::Enum(e) => self.generic_enums[e as usize].name.as_str(),
                    GenericBase::Coll(k) => k.name(),
                };
                r.push(base);
                self.ty_display_list(&inst.args, "<", ">", r);
            }
            Ty::OpenApp(id) => {
                let open = &self.open_apps[id as usize];
                let base = match open.base {
                    GenericBase::Record(g) => self.generic_records[g as usize].name.as_str(),
                    GenericBase::Enum(e) => self.generic_enums[e as usize].name.as_str(),
                    GenericBase::Coll(k) => k.name(),
                };
                r.push(base);
                self.ty_display_list(&open.args, "<", ">", r);
            }
            Ty::Func(f) => {
                let ft = &self.func_types[f as usize];
                r.push("fn");
                self.ty_display_list(&ft.params, "(", ")", r);
                r.push(" -> ");
                self.ty_display_into(ft.ret, r);
            }
            Ty::OpenFunc(f) => {
                let ft = &self.open_funcs[f as usize];
                r.push("fn");
                self.ty_display_list(&ft.params, "(", ")", r);
                r.push(" -> ");
                self.ty_display_into(ft.ret, r);
            }
            Ty::Record(idx) => r.push(&self.records[idx as usize].name),
            Ty::Enum(idx) => r.push(&self.enums[idx as usize].name),
            Ty::Param(k) => match self.current_generic_names.get(k as usize) {
                Some(n) => r.push(n),
                None => r.push(&format!("<type parameter {k}>")),
            },
            Ty::Handle(h) => match self.catalog.handle_type_at(h) {
                Some(d) => r.push(d.def().name),
                None => r.push("handle"),
            },
            Ty::Opaque(v) => match self.catalog.value_type_at(v) {
                Some(d) => r.push(d.def().name),
                None => r.push("opaque value"),
            },
            other => r.push(other.name()),
        }
    }

    /// `open` args `close`, separated by `, `; once the node budget is spent, one `…` stands for the rest. Stops as soon
    /// as the byte budget is spent.
    fn ty_display_list(&self, args: &[Ty], open: &str, close: &str, r: &mut TyRendering) {
        r.push(open);
        for (i, &a) in args.iter().enumerate() {
            if r.closed() {
                return;
            }
            if i > 0 {
                r.push(", ");
            }
            if r.nodes_left == 0 {
                r.push(TY_ELISION);
                break;
            }
            self.ty_display_into(a, r);
        }
        r.push(close);
    }

    /// The module that declares record `r`, and the record's display name.
    fn record_owner_and_name(&self, r: RecordRef) -> (u32, String) {
        match r {
            RecordRef::Plain(i) => (
                self.record_owner[i as usize].0,
                presented(&self.records[i as usize].name).into_owned(),
            ),
            RecordRef::Generic(g) => (
                self.generic_record_owner[g as usize].0,
                presented(&self.generic_records[g as usize].name).into_owned(),
            ),
        }
    }

    /// The display name of module `unit`.
    fn unit_display_name(&self, unit: u32) -> String {
        self.unit_names
            .get(unit as usize)
            .map_or_else(String::new, |m| presented(m).into_owned())
    }

    /// Whether the current module is module `unit`.
    fn in_unit(&self, unit: u32) -> bool {
        u32::try_from(self.cur_unit).ok() == Some(unit)
    }

    /// `E0043` unless the current module may name field `position` of record `r`: the field is public, or the current
    /// module declares the record. Privacy belongs to the declaration, so a generic record's field is private under
    /// every type argument. Every read and write of a field (`v.f`, `v.f = x`, `v.f(args)`) is typed by
    /// [`Self::infer_field`], which calls this check.
    fn check_field_visible(&mut self, r: RecordRef, position: usize, field: &Ident) -> bool {
        let private = match r {
            RecordRef::Plain(i) => self.records[i as usize].field_is_private(position),
            RecordRef::Generic(g) => self.generic_records[g as usize].field_is_private(position),
        };
        let (owner, rname) = self.record_owner_and_name(r);
        if !private || self.in_unit(owner) {
            return true;
        }
        let module = self.unit_display_name(owner);
        self.error(
            modules::codes::PRIVATE_DECL,
            format!(
                "field `{}` of `{rname}` is private to module `{module}`",
                field.name
            ),
            field.span,
        );
        false
    }

    /// `E0043` unless the current module may construct record `r` with a literal: the record has no private field, or
    /// the current module declares it. Outside the declaring module such a record is built by a function of that
    /// module (for example an associated function).
    fn check_construction_visible(&mut self, r: RecordRef, type_name: &Ident) -> bool {
        let first = match r {
            RecordRef::Plain(i) => self.records[i as usize].first_private_field(),
            RecordRef::Generic(g) => self.generic_records[g as usize].first_private_field(),
        }
        .map(str::to_string);
        let Some(first) = first else {
            return true;
        };
        let (owner, rname) = self.record_owner_and_name(r);
        if self.in_unit(owner) {
            return true;
        }
        let module = self.unit_display_name(owner);
        self.error(
            modules::codes::PRIVATE_DECL,
            format!(
                "cannot construct `{rname}` outside module `{module}`: its field `{first}` is private; \
                 use a function of `{module}` such as an associated function"
            ),
            type_name.span,
        );
        false
    }

    /// The type of `base.field`, given the already-inferred type of `base` (see [`Self::infer_spine`]): `base` must be
    /// a record (or generic instance) that declares `field`; the result is the field's type (substituted, for an
    /// instance).
    fn infer_field(&mut self, base_ty: Ty, field: &Ident, span: Span) -> Ty {
        if self.coll_parts(base_ty).is_some() {
            return self.coll_field_misuse(base_ty, field);
        }
        if let Some(t) = self.member_named_without_call(base_ty, field) {
            return t;
        }
        match base_ty {
            Ty::Record(idx) => {
                let def = &self.records[idx as usize];
                match def
                    .field_position(&field.name)
                    .map(|i| (i, def.fields()[i].1))
                {
                    Some((pos, fty)) => {
                        self.check_field_visible(RecordRef::Plain(idx), pos, field);
                        fty
                    }
                    None => {
                        let rname = self.records[idx as usize].name.clone();
                        self.error(
                            codes::RECORD_SHAPE,
                            format!(
                                "record `{}` has no field `{}`",
                                presented(&rname),
                                field.name
                            ),
                            field.span,
                        );
                        Ty::Error
                    }
                }
            }
            Ty::Instance(id) => {
                let inst = self.instances[id as usize].clone();
                let GenericBase::Record(r) = inst.base else {
                    // Field access on a generic enum instance is not valid (enums are matched, not accessed).
                    self.error(
                        codes::RECORD_SHAPE,
                        format!(
                            "field access requires a record, found `{}`",
                            self.ty_display(base_ty)
                        ),
                        span,
                    );
                    return Ty::Error;
                };
                let def = &self.generic_records[r as usize];
                let fty = def
                    .field_position(&field.name)
                    .map(|i| (i, def.fields()[i].1.clone()));
                match fty {
                    Some((pos, ft)) => {
                        self.check_field_visible(RecordRef::Generic(r), pos, field);
                        self.subst_field(&ft, &inst.args, span)
                    }
                    None => {
                        let rname = self.generic_records[r as usize].name.clone();
                        self.error(
                            codes::RECORD_SHAPE,
                            format!(
                                "record `{}` has no field `{}`",
                                presented(&rname),
                                field.name
                            ),
                            field.span,
                        );
                        Ty::Error
                    }
                }
            }
            Ty::OpenApp(id) => {
                // Field access on a body-scoped open application (`x.v` where `x: Box<T>`): substitute
                // the base record's field with the open args (open substitution), yielding an open or
                // concrete component type.
                let open = self.open_apps[id as usize].clone();
                let GenericBase::Record(r) = open.base else {
                    self.error(
                        codes::RECORD_SHAPE,
                        format!(
                            "field access requires a record, found `{}`",
                            self.ty_display(base_ty)
                        ),
                        span,
                    );
                    return Ty::Error;
                };
                let def = &self.generic_records[r as usize];
                let fty = def
                    .field_position(&field.name)
                    .map(|i| (i, def.fields()[i].1.clone()));
                match fty {
                    Some((pos, ft)) => {
                        self.check_field_visible(RecordRef::Generic(r), pos, field);
                        self.subst_field_open(&ft, &open.args, Span::point(0))
                    }
                    None => {
                        let rname = self.generic_records[r as usize].name.clone();
                        self.error(
                            codes::RECORD_SHAPE,
                            format!(
                                "record `{}` has no field `{}`",
                                presented(&rname),
                                field.name
                            ),
                            field.span,
                        );
                        Ty::Error
                    }
                }
            }
            Ty::Error => Ty::Error,
            other => {
                self.error(
                    codes::RECORD_SHAPE,
                    format!("field access requires a record, found `{}`", other.name()),
                    span,
                );
                Ty::Error
            }
        }
    }

    /// Whether `e` is a bare name denoting a generic top-level function in value position (not shadowed by a
    /// binding or a constant): the only expression whose typing uses an expected function type. A pure check.
    fn denotes_generic_fn_value(&self, e: &Expr) -> bool {
        match e {
            Expr::Name(id) => {
                self.lookup(&id.name).is_none()
                    && !self.func_ids.contains_key(&id.name)
                    && self.generic_func_index.contains_key(&id.name)
            }
            _ => false,
        }
    }

    /// Infers `e` with `expected` as the expected type of a generic function used as a value (a bare name); any
    /// other expression is inferred as usual and `expected` plays no part in its typing.
    fn infer_expr_expecting(&mut self, e: &Expr, expected: Ty) -> Ty {
        if self.denotes_generic_fn_value(e) && self.func_parts(expected).is_some() {
            self.expected_fn = Some(expected);
        } else if self.ctor_needs_expected(e) {
            self.expected_ctor = Some(expected);
        } else if self.is_coll_expr(e) {
            self.expected_coll = Some(expected);
        }
        let ty = self.infer_expr(e);
        self.expected_fn = None;
        self.expected_ctor = None;
        self.expected_coll = None;
        ty
    }

    /// Whether `e` takes an expected type from its context: a generic function used as a value (A2), or an enum
    /// constructor that needs expected-type completion (A3).
    fn takes_expected(&self, e: &Expr) -> bool {
        self.denotes_generic_fn_value(e) || self.ctor_needs_expected(e) || self.is_coll_expr(e)
    }

    /// The parameter types of a direct call's callee when they are known without inference: a binding of function
    /// type, or a non-generic top-level function (no type arguments written). `None` otherwise. A pure lookup.
    fn known_param_types(
        &self,
        callee: &Ident,
        type_args: &[pura_ast::TypeRef],
    ) -> Option<Vec<Ty>> {
        if !type_args.is_empty() {
            return None;
        }
        if let Some((_, r)) = self.lookup_local(&callee.name) {
            return self.func_parts(r.ty).map(|(ps, _)| ps);
        }
        let fid = self.func_ids.get(&callee.name)?;
        Some(self.model.functions.get(fid.0 as usize)?.params.clone())
    }

    /// The declared type of field `field` of the non-generic record `type_name`, when `value` is a generic function
    /// used as a value (its expected type); `None` otherwise. A pure lookup.
    fn declared_field_ty(&self, type_name: &Ident, field: &str, value: &Expr) -> Option<Ty> {
        if !self.takes_expected(value) {
            return None;
        }
        let idx = *self.record_index.get(&type_name.name)?;
        let def = self.records.get(idx as usize)?;
        Some(def.fields()[def.field_position(field)?].1)
    }

    /// The declared type of payload `i` of variant `variant` of the non-generic enum `enum_name`, when `value` is a
    /// generic function used as a value (its expected type); `None` otherwise. A pure lookup.
    fn declared_payload_ty(
        &self,
        enum_name: &Ident,
        variant: &Ident,
        i: usize,
        value: &Expr,
    ) -> Option<Ty> {
        if !self.takes_expected(value) {
            return None;
        }
        let idx = *self.enum_index.get(&enum_name.name)?;
        self.enums
            .get(idx as usize)?
            .variants()
            .iter()
            .find(|v| *v.name == *variant.name)?
            .payloads
            .get(i)
            .copied()
    }

    /// Infers the type arguments of generic function `geid`, named by `ident` in value position without type
    /// arguments, from the expected function type `expected`: the declared signature is matched structurally and
    /// exactly against it, and every type parameter must be fixed by that match. A structural mismatch, a parameter
    /// bound to two different types, and a parameter the signature does not fix (including one that does not occur
    /// in it) are `E0031`; there is no defaulting. The matching work is charged to the substitution budget (L7)
    /// before each node, and fails closed when it is exhausted.
    fn infer_generic_value_expected(&mut self, ident: &Ident, geid: u32, expected: Ty) -> Ty {
        let def = &self.generic_funcs[geid as usize];
        let (param_types, ret_ft, n) = (def.param_types.clone(), def.ret.clone(), def.params.len());
        let fail = |a: &mut Self, why: String| {
            let shown = a.ty_display(expected);
            a.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "cannot determine the type arguments of generic function `{}` from the expected type `{shown}`: {why}",
                    presented(&ident.name)
                ),
                ident.span,
            );
            Ty::Error
        };
        let Some((eps, eret)) = self.func_parts(expected) else {
            return fail(self, "it is not a function type".to_string());
        };
        if eps.len() != param_types.len() {
            return fail(
                self,
                format!(
                    "it has {} parameter(s), the function has {}",
                    eps.len(),
                    param_types.len()
                ),
            );
        }
        let mut sol: Vec<Option<Ty>> = vec![None; n];
        let mut stack: Vec<(&FieldTy, Ty)> = param_types
            .iter()
            .zip(eps)
            .chain(std::iter::once((&ret_ft, eret)))
            .collect();
        while let Some((ft, t)) = stack.pop() {
            if !self.charge_subst_work() {
                return Ty::Error; // reported once by the budget
            }
            match ft {
                FieldTy::Param(k) => match sol.get(*k as usize).copied() {
                    Some(None) => sol[*k as usize] = Some(t),
                    Some(Some(prev)) if prev == t => {}
                    Some(Some(prev)) => {
                        let (a, b) = (self.ty_display(prev), self.ty_display(t));
                        return fail(
                            self,
                            format!("type parameter #{} would be both `{a}` and `{b}`", *k + 1),
                        );
                    }
                    None => return Ty::Error,
                },
                FieldTy::Closed(Ty::Error) => return Ty::Error, // the signature was already reported
                FieldTy::Closed(c) => {
                    if *c != t {
                        return fail(self, "the signature does not match it".to_string());
                    }
                }
                FieldTy::App(b, sub) => {
                    let args = match t {
                        Ty::Instance(i) if self.instances[i as usize].base == *b => {
                            self.instances[i as usize].args.clone()
                        }
                        Ty::OpenApp(j) if self.open_apps[j as usize].base == *b => {
                            self.open_apps[j as usize].args.clone()
                        }
                        _ => return fail(self, "the signature does not match it".to_string()),
                    };
                    if args.len() != sub.len() {
                        return fail(self, "the signature does not match it".to_string());
                    }
                    stack.extend(sub.iter().zip(args));
                }
                FieldTy::Func(ps, r) => {
                    let Some((tps, tr)) = self.func_parts(t) else {
                        return fail(self, "the signature does not match it".to_string());
                    };
                    if tps.len() != ps.len() {
                        return fail(self, "the signature does not match it".to_string());
                    }
                    stack.extend(ps.iter().zip(tps));
                    stack.push((r, tr));
                }
            }
        }
        let mut targs = Vec::with_capacity(n);
        for (k, t) in sol.iter().enumerate() {
            match t {
                Some(t) => targs.push(*t),
                None => {
                    return fail(
                        self,
                        format!(
                            "type parameter #{} is not fixed by the signature; use `{}::<…>`",
                            k + 1,
                            presented(&ident.name)
                        ),
                    )
                }
            }
        }
        self.finish_generic_value(ident.id, &ident.name, ident.span, geid, targs, &[])
    }

    fn infer_name(&mut self, ident: &Ident) -> Ty {
        // Lexical resolution: local → parameter → top-level `const` → top-level function → native.
        match self.resolve(&ident.name, ident.span) {
            Some(res) => {
                if self.const_depth > 0 && !res.is_global_const {
                    self.error(
                        codes::NON_CONST,
                        format!("`{}` is not a constant expression", ident.name),
                        ident.span,
                    );
                }
                // Record the resolved reference (use site → symbol).
                self.model.uses.insert(ident.id, res.symbol);
                res.ty
            }
            None => {
                // A top-level function name in value position is its function value (A2).
                if let Some(&fid) = self.func_ids.get(&ident.name) {
                    if self.const_depth > 0 {
                        self.error(
                            codes::NON_CONST,
                            format!(
                                "function value `{}` is not a constant expression",
                                ident.name
                            ),
                            ident.span,
                        );
                    }
                    let sig = &self.model.functions[fid.0 as usize];
                    let (params, ret) = (sig.params.clone(), sig.ret);
                    if params.contains(&Ty::Error) || ret == Ty::Error {
                        return Ty::Error;
                    }
                    let ty = self.intern_func_type(params, ret, ident.span);
                    if ty != Ty::Error {
                        self.model
                            .func_values
                            .insert(ident.id, FuncValueRef::Plain(fid));
                    }
                    return ty;
                }
                if let Some(&geid) = self.generic_func_index.get(&ident.name) {
                    // Without explicit type arguments a generic function value is accepted only when an expected
                    // function type fixes every type parameter.
                    if self.const_depth > 0 {
                        self.error(
                            codes::NON_CONST,
                            format!(
                                "function value `{}` is not a constant expression",
                                ident.name
                            ),
                            ident.span,
                        );
                    }
                    if let Some(expected) = self.expected_fn.take() {
                        return self.infer_generic_value_expected(ident, geid, expected);
                    }
                    self.error(
                        codes::GENERICS_SEMA_PENDING,
                        format!(
                            "cannot determine the type arguments of generic function `{}` used as a value: no expected function type fixes them; use `{}::<…>`",
                            ident.name, ident.name
                        ),
                        ident.span,
                    );
                    return Ty::Error;
                }
                // A3: the prelude shorthand `None` (the prelude is the outermost scope).
                if let Some(geid) = self.prelude_shorthand(&ident.name) {
                    return self.infer_prelude_ctor(ident.id, ident, &[], geid);
                }
                if !self.name_failure(&ident.name, ident.span, Ns::Value) {
                    self.error(
                        codes::UNRESOLVED_NAME,
                        format!("cannot find `{}` in this scope", ident.name),
                        ident.span,
                    );
                }
                Ty::Error
            }
        }
    }

    /// Type-checks `name::<T, …>` in value position (A2): the name must resolve (lexically) to a generic
    /// top-level function; the type arguments are explicit, closed, of the right count, and satisfy the
    /// declared bounds. The value is the generic function's plain function value under those arguments, typed
    /// by its substituted signature.
    fn infer_generic_name(
        &mut self,
        node: NodeId,
        name: &Ident,
        type_args: &[pura_ast::TypeRef],
    ) -> Ty {
        if self.const_depth > 0 {
            self.error(
                codes::NON_CONST,
                format!(
                    "function value `{}` is not a constant expression",
                    name.name
                ),
                name.span,
            );
        }
        // A name with explicit type arguments resolves in the call-position order: the innermost lexical binding
        // (which takes no type arguments), then a top-level function, then a top-level const — so a generic
        // function wins over a same-named const, as `name::<T>(…)` does.
        if let Some(res) = self.resolve_local(&name.name, name.span) {
            // A binding shadows a same-named function; a value takes no type arguments.
            self.model.uses.insert(name.id, res.symbol);
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!("`{}` is a value and takes no type arguments", name.name),
                name.span,
            );
            return Ty::Error;
        }
        let Some(&geid) = self.generic_func_index.get(&name.name) else {
            if self.func_ids.contains_key(&name.name) {
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!(
                        "function `{}` is not generic and takes no type arguments",
                        name.name
                    ),
                    name.span,
                );
            } else if let Some(res) = self.resolve(&name.name, name.span) {
                // A top-level const: a value, which takes no type arguments.
                self.model.uses.insert(name.id, res.symbol);
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!("`{}` is a value and takes no type arguments", name.name),
                    name.span,
                );
            } else if !self.name_failure(&name.name, name.span, Ns::Value) {
                self.error(
                    codes::UNRESOLVED_NAME,
                    format!("cannot find `{}` in this scope", name.name),
                    name.span,
                );
            }
            return Ty::Error;
        };
        let bounds = self.generic_funcs[geid as usize].params.clone();
        if type_args.len() != bounds.len() {
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "generic function `{}` expects {} type argument(s), found {}",
                    name.name,
                    bounds.len(),
                    type_args.len()
                ),
                name.span,
            );
            return Ty::Error;
        }
        let targs: Vec<Ty> = type_args.iter().map(|t| self.resolve_type(t)).collect();
        if targs.contains(&Ty::Error) {
            return Ty::Error;
        }
        let spans: Vec<Span> = type_args.iter().map(|t| t.span).collect();
        self.finish_generic_value(node, &name.name, name.span, geid, targs, &spans)
    }

    /// The value of generic function `geid` under the type arguments `targs` (explicit, or inferred from an expected
    /// type): each argument must satisfy its parameter's bounds (reported at `spans[i]`, else at `span`); the value
    /// is typed by the substituted signature — a closed function type, or an open one inside a generic body — and
    /// recorded for lowering.
    fn finish_generic_value(
        &mut self,
        node: NodeId,
        name: &str,
        span: Span,
        geid: u32,
        targs: Vec<Ty>,
        spans: &[Span],
    ) -> Ty {
        let bounds = self.generic_funcs[geid as usize].params.clone();
        let mut ok = true;
        for (i, (&targ, &need)) in targs.iter().zip(bounds.iter()).enumerate() {
            if !need.is_subset_of(self.ty_capabilities(targ)) {
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!(
                        "type argument #{} of `{}` does not satisfy its declared bounds",
                        i + 1,
                        presented(name)
                    ),
                    spans.get(i).copied().unwrap_or(span),
                );
                ok = false;
            }
        }
        if !ok {
            return Ty::Error;
        }
        let param_types = self.generic_funcs[geid as usize].param_types.clone();
        let ret_ft = self.generic_funcs[geid as usize].ret.clone();
        let params: Vec<Ty> = param_types
            .iter()
            .map(|p| self.subst_field(p, &targs, span))
            .collect();
        let ret = self.subst_field(&ret_ft, &targs, span);
        if params.contains(&Ty::Error) || ret == Ty::Error {
            return Ty::Error;
        }
        let ty = self.intern_func_type(params, ret, span);
        if ty != Ty::Error {
            self.model
                .func_values
                .insert(node, FuncValueRef::Generic(GenericFuncId(geid), targs));
        }
        ty
    }

    /// Checks the arguments of a call through a function value of type `fn(params) -> ret` (closed or open) and
    /// returns `ret`.
    fn check_indirect_args(
        &mut self,
        ft: FuncTypeData,
        what: &str,
        args: &[Expr],
        arg_tys: &[Ty],
        span: Span,
    ) -> Ty {
        if ft.params.len() != arg_tys.len() {
            self.error(
                codes::ARITY,
                format!(
                    "{what} expects {} argument(s), found {}",
                    ft.params.len(),
                    arg_tys.len()
                ),
                span,
            );
            return ft.ret;
        }
        for (i, (expected, got)) in ft.params.iter().zip(arg_tys.iter()).enumerate() {
            if *expected != Ty::Error && *got != Ty::Error && expected != got {
                let (ev, gv) = (self.ty_display(*expected), self.ty_display(*got));
                self.error(
                    codes::ARG_TYPE,
                    format!("argument {} of {what} expects `{ev}`, found `{gv}`", i + 1),
                    args[i].span(),
                );
            }
        }
        ft.ret
    }

    /// Type-checks a call whose callee is an arbitrary postfix expression (A2): the callee must have a function
    /// type; the arguments must match its parameters; the result is its return type.
    fn infer_apply(&mut self, callee: &Expr, args: &[Expr], span: Span) -> Ty {
        let callee_ty = self.infer_expr(callee);
        self.infer_apply_typed(callee, callee_ty, args, span)
    }

    /// [`Analyzer::infer_apply`] with the callee already typed.
    fn infer_apply_typed(&mut self, callee: &Expr, callee_ty: Ty, args: &[Expr], span: Span) -> Ty {
        let expected = self.func_parts(callee_ty).map(|(ps, _)| ps);
        let arg_tys: Vec<Ty> = args
            .iter()
            .enumerate()
            .map(|(i, a)| match expected.as_ref().and_then(|e| e.get(i)) {
                Some(t) => self.infer_expr_expecting(a, *t),
                None => self.infer_expr(a),
            })
            .collect();
        if self.const_depth > 0 {
            self.error(
                codes::NON_CONST,
                "a function call is not a constant expression",
                span,
            );
        }
        match self.func_parts(callee_ty) {
            Some((params, ret)) => self.check_indirect_args(
                FuncTypeData { params, ret },
                "the called function value",
                args,
                &arg_tys,
                span,
            ),
            None if callee_ty == Ty::Error => Ty::Error,
            None => {
                let shown = self.ty_display(callee_ty);
                self.error(
                    codes::NOT_CALLABLE,
                    format!("a value of type `{shown}` is not callable"),
                    callee.span(),
                );
                Ty::Error
            }
        }
    }

    fn infer_unary(&mut self, op: UnOp, expr: &Expr, span: Span) -> Ty {
        let t = self.infer_expr(expr);
        if t == Ty::Error {
            return Ty::Error;
        }
        match op {
            UnOp::Neg => {
                if t.is_numeric() {
                    t
                } else {
                    self.operand_error("unary `-` requires a numeric operand", t, span);
                    Ty::Error
                }
            }
            UnOp::Not => {
                if t == Ty::Bool {
                    Ty::Bool
                } else {
                    self.operand_error("unary `!` requires a `Bool` operand", t, span);
                    Ty::Error
                }
            }
            UnOp::BitNot => {
                if t == Ty::Int {
                    Ty::Int
                } else {
                    self.operand_error("unary `~` requires an `Int` operand", t, span);
                    Ty::Error
                }
            }
        }
    }

    /// The type of `lhs op rhs`, given the already-inferred type `lt` of the left operand (see
    /// [`Self::infer_spine`]); the right operand is inferred here, after the left one.
    fn infer_binary(&mut self, op: BinOp, lt: Ty, rhs: &Expr, span: Span) -> Ty {
        let rt = self.infer_expr(rhs);
        if lt == Ty::Error || rt == Ty::Error {
            // Still produce the operator's nominal result type to limit cascades.
            return nominal_result(op);
        }
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                if lt.is_numeric() && lt == rt {
                    lt
                } else {
                    self.binop_error(op, lt, rt, span);
                    Ty::Error
                }
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                // Ordering is defined over the Comparable domain `{Int, Float, String}`, and over a
                // type parameter bounded `Comparable` inside a generic body. Both operands must be the same
                // type. (Lowering selects the opcode from the operand type: `ValueCmp` for a type parameter.)
                if lt == rt && self.ty_is_comparable(lt) {
                    Ty::Bool
                } else {
                    self.binop_error(op, lt, rt, span);
                    Ty::Bool
                }
            }
            BinOp::Eq | BinOp::Ne => {
                // Equality requires both operands the same type and that type Equatable (primitives always;
                // composites/instances structurally; a type parameter iff its bound includes Equatable).
                // `Unit` is Equatable: `()==()` is `true` and `()!=()` is `false` (the single Unit value),
                // consistent with structural equality over a `Unit` field and with a generic `==` over a
                // parameter bounded `Equatable`. `Unit` remains non-Hashable and non-Comparable.
                if lt == rt {
                    if self.ty_is_equatable(lt) {
                        Ty::Bool
                    } else {
                        self.error(
                            codes::OPERAND_TYPE,
                            format!("`{}` is not Equatable", self.ty_display(lt)),
                            span,
                        );
                        Ty::Bool
                    }
                } else {
                    self.binop_error(op, lt, rt, span);
                    Ty::Bool
                }
            }
            BinOp::And | BinOp::Or => {
                if lt == Ty::Bool && rt == Ty::Bool {
                    Ty::Bool
                } else {
                    self.binop_error(op, lt, rt, span);
                    Ty::Bool
                }
            }
            // Bitwise operators and shifts are defined on `Int` only (no non-short-circuit `Bool` form: `&&` / `||`
            // are the logical operators).
            BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor
            | BinOp::Shl
            | BinOp::Shr
            | BinOp::UShr => {
                if lt == Ty::Int && rt == Ty::Int {
                    Ty::Int
                } else {
                    self.binop_error(op, lt, rt, span);
                    Ty::Error
                }
            }
        }
    }

    /// Type-checks a `match` expression (A1.2): the scrutinee is evaluated once; each arm's pattern is
    /// resolved against the scrutinee type in its own scope (introducing any binding patterns), and every
    /// arm body is checked in that scope. All (non-`Error`) arm bodies must agree on one result type
    /// (block bodies have type `Unit`). The match must be exhaustive (payload-aware,
    /// fail-closed); otherwise `E0028` is reported.
    fn infer_match(&mut self, scrutinee: &Expr, arms: &[MatchArm], span: Span) -> Ty {
        if self.const_depth > 0 {
            self.error(
                codes::NON_CONST,
                "a `match` is not a constant expression",
                span,
            );
        }
        let sty = self.infer_expr(scrutinee);
        let mut result: Option<Ty> = None;
        let mut npats: Vec<NPat> = Vec::with_capacity(arms.len());
        for arm in arms {
            self.push_scope();
            let np = self.resolve_pattern(&arm.pattern, sty);
            let bty = self.infer_match_body(&arm.body);
            self.pop_scope();
            npats.push(np);
            if bty != Ty::Error {
                match result {
                    None => result = Some(bty),
                    Some(prev) if prev != Ty::Error && prev != bty => {
                        self.error(
                            codes::MATCH_ARM_TYPE,
                            format!(
                                "match arms have incompatible result types: `{}` and `{}`",
                                self.ty_display(prev),
                                self.ty_display(bty)
                            ),
                            arm.span,
                        );
                        // Poison the result so later mismatches do not re-report against `prev`.
                        result = Some(Ty::Error);
                    }
                    _ => {}
                }
            }
        }
        // Exhaustiveness is only meaningful once the scrutinee type is known.
        let covered = sty == Ty::Error || self.match_is_exhaustive(&npats, sty);
        if sty != Ty::Error && self.exhaust_exceeded {
            let msg = if self.exhaust_depth_exceeded {
                format!(
                    "this match is too deep to check for exhaustiveness (more than {} nested pattern columns); \
                     split it or add a `_` arm",
                    self.exhaust_depth_limit
                )
            } else {
                format!(
                    "this match is too large to check for exhaustiveness (more than {} work units); split it or \
                     add a `_` arm",
                    self.exhaust_work_limit
                )
            };
            self.error(codes::EXHAUSTIVENESS_LIMIT, msg, span);
        } else if !covered {
            self.error(
                codes::MATCH_NOT_EXHAUSTIVE,
                "non-exhaustive match: some value of the scrutinee type is not covered; \
                 add a `_` arm or cover every case",
                span,
            );
        }
        result.unwrap_or(Ty::Unit)
    }

    fn infer_match_body(&mut self, body: &MatchBody) -> Ty {
        match body {
            MatchBody::Expr(e) => self.infer_expr(e),
            MatchBody::Block(b) => {
                self.check_block(b);
                Ty::Unit
            }
        }
    }

    /// Resolves and type-checks a pattern against the expected (scrutinee / payload) type `ety`, declaring
    /// any binding patterns in the current scope and recording variant/constant resolutions in the model.
    /// Returns the pattern normalized for exhaustiveness analysis.
    fn resolve_pattern(&mut self, pat: &Pattern, ety: Ty) -> NPat {
        match pat {
            Pattern::Wildcard { .. } => NPat::Wild,
            Pattern::Ident(ident) => self.resolve_ident_pattern(ident, ety),
            Pattern::Variant {
                id,
                name,
                subpatterns,
                span,
            } => self.resolve_variant_pattern(*id, name, subpatterns, *span, ety),
            Pattern::QualifiedVariant(q) => {
                if self.pattern_qualifier_matches(&q.enum_name, ety) {
                    self.resolve_variant_pattern(q.id, &q.name, &q.subpatterns, q.span, ety)
                } else {
                    // Still resolve the sub-patterns (declaring their bindings) so the arm body does not cascade.
                    for sp in q.subpatterns.iter() {
                        self.resolve_pattern(sp, Ty::Error);
                    }
                    NPat::Wild
                }
            }
            Pattern::Int { span, .. } => {
                self.expect_pat_type(ety, Ty::Int, "integer", *span);
                NPat::Opaque
            }
            Pattern::Bool { value, span } => {
                self.expect_pat_type(ety, Ty::Bool, "boolean", *span);
                NPat::Bool(*value)
            }
            Pattern::Str { span, .. } => {
                self.expect_pat_type(ety, Ty::Str, "string", *span);
                NPat::Opaque
            }
            Pattern::Float { span, .. } => {
                self.expect_pat_type(ety, Ty::Float, "float", *span);
                NPat::Opaque
            }
        }
    }

    fn expect_pat_type(&mut self, ety: Ty, lit: Ty, litname: &str, span: Span) {
        if ety != Ty::Error && ety != lit {
            self.error(
                codes::MATCH_PATTERN,
                format!(
                    "{litname} literal pattern does not match scrutinee type `{}`",
                    self.ty_display(ety)
                ),
                span,
            );
        }
    }

    /// Resolves a bare identifier pattern by the precedence **variant → constant → binding**.
    fn resolve_ident_pattern(&mut self, ident: &Ident, ety: Ty) -> NPat {
        // (1) A nullary enum variant of the scrutinee's enum type (concrete or generic instance).
        if let Some(Some((tag, payloads))) = self.enum_variant_named(ety, &ident.name) {
            let arity = payloads.len();
            if arity != 0 {
                self.error(
                    codes::MATCH_PATTERN,
                    format!(
                        "variant `{}::{}` has {arity} payload(s); write `{}(...)`",
                        self.ty_display(ety),
                        ident.name,
                        ident.name
                    ),
                    ident.span,
                );
                return NPat::Wild;
            }
            let Some(tag) = self.member_index(tag, ident.span) else {
                return NPat::Wild;
            };
            self.model.pattern_variants.insert(ident.id, tag);
            return NPat::Variant(tag, std::rc::Rc::from(Vec::new()));
        }
        // (2) A named constant (matched by value). Local/global `const` only — not `let`/`var`/param. A pure
        // lookup: a binding pattern that shadows an outer `let` references nothing.
        if let Some(res) = self.lookup_pattern_const(&ident.name, ident.span) {
            if self.model.symbol(res.symbol).kind == SymbolKind::Const {
                if ety != Ty::Error && res.ty != Ty::Error && res.ty != ety {
                    self.error(
                        codes::MATCH_PATTERN,
                        format!(
                            "constant `{}` of type `{}` does not match scrutinee type `{}`",
                            ident.name,
                            self.ty_display(res.ty),
                            self.ty_display(ety)
                        ),
                        ident.span,
                    );
                }
                self.model.pattern_consts.insert(ident.id, res.symbol);
                self.model.uses.insert(ident.id, res.symbol);
                return NPat::Opaque;
            }
        }
        // (3) A new immutable binding of the expected type. A qualified name `m.x` (A4) never binds: it must name a
        // public constant of module `m`.
        if ident.name.contains('.') {
            if !self.name_failure(&ident.name, ident.span, Ns::Value) {
                self.error(
                    codes::MATCH_PATTERN,
                    format!(
                        "`{}` is not a constant, so it cannot be a pattern",
                        ident.name
                    ),
                    ident.span,
                );
            }
            return NPat::Wild;
        }
        self.declare(ident, ety, BindKind::Let);
        NPat::Wild
    }

    fn resolve_variant_pattern(
        &mut self,
        id: NodeId,
        name: &Ident,
        subpatterns: &[Pattern],
        span: Span,
        ety: Ty,
    ) -> NPat {
        let Some(found) = self.enum_variant_named(ety, &name.name) else {
            if ety != Ty::Error {
                self.error(
                    codes::MATCH_PATTERN,
                    format!(
                        "variant pattern requires an enum scrutinee, found `{}`",
                        self.ty_display(ety)
                    ),
                    span,
                );
            }
            for sp in subpatterns {
                self.resolve_pattern(sp, Ty::Error);
            }
            return NPat::Wild;
        };
        let Some((tag, payloads)) = found else {
            self.error(
                codes::MATCH_PATTERN,
                format!(
                    "enum `{}` has no variant `{}`",
                    self.ty_display(ety),
                    name.name
                ),
                name.span,
            );
            for sp in subpatterns {
                self.resolve_pattern(sp, Ty::Error);
            }
            return NPat::Wild;
        };
        if subpatterns.len() != payloads.len() {
            self.error(
                codes::MATCH_PATTERN,
                format!(
                    "variant `{}::{}` takes {} payload pattern(s), found {}",
                    self.ty_display(ety),
                    name.name,
                    payloads.len(),
                    subpatterns.len()
                ),
                span,
            );
            for sp in subpatterns {
                self.resolve_pattern(sp, Ty::Error);
            }
            return NPat::Wild;
        }
        let mut subs = Vec::with_capacity(subpatterns.len());
        for (sp, pty) in subpatterns.iter().zip(payloads.iter()) {
            subs.push(self.resolve_pattern(sp, *pty));
        }
        // Over an open application, lowering cannot substitute closed arguments: record the symbolic payload types.
        if matches!(ety, Ty::OpenApp(_)) {
            self.model
                .open_pattern_payloads
                .insert(id, payloads.clone());
        }
        let Some(tag) = self.member_index(tag, span) else {
            return NPat::Wild;
        };
        self.model.pattern_variants.insert(id, tag);
        NPat::Variant(tag, std::rc::Rc::from(subs))
    }

    /// Whether the arms (as normalized patterns over the scrutinee type) cover every possible value. Uses
    /// the standard usefulness/exhaustiveness matrix algorithm, specialized to this batch's pattern kinds.
    fn match_is_exhaustive(&mut self, arms: &[NPat], sty: Ty) -> bool {
        self.exhaust_work = 0;
        self.exhaust_exceeded = false;
        self.exhaust_depth_exceeded = false;
        self.exhaust_depth = 0;
        // The initial matrix holds one cell per arm, charged before it is built.
        if !self.charge_exhaust(arms.len().max(1)) {
            return false;
        }
        let matrix: Vec<Vec<NPat>> = arms.iter().map(|p| vec![p.clone()]).collect();
        // An exceeded budget makes the check report "not exhaustive" (fail closed); the caller reports the budget.
        !self.matrix_non_exhaustive(&matrix, &[sty])
    }

    /// Charges `units` of exhaustiveness work before it is done; `false` (and the check stops, fail-closed) when the
    /// budget is exceeded.
    fn charge_exhaust(&mut self, units: usize) -> bool {
        if self.exhaust_exceeded {
            return false;
        }
        self.exhaust_work = self.exhaust_work.saturating_add(units as u64);
        if self.exhaust_work > self.exhaust_work_limit {
            self.exhaust_exceeded = true;
            return false;
        }
        true
    }

    /// Returns `true` if the pattern `matrix` (rows = arms, columns = a value tuple of types `tys`) leaves
    /// some value uncovered. A finite type's signature (`Bool` = {true,false}; an enum = its variants) is
    /// checked constructor-by-constructor via specialization; any other type (infinite literals, records,
    /// `Unit`) can only be covered by a wildcard, so it reduces to the default matrix (fail-closed).
    fn matrix_non_exhaustive(&mut self, matrix: &[Vec<NPat>], tys: &[Ty]) -> bool {
        // Accounting: every matrix is charged for its cells (rows × columns, at least one unit) before it is built, so
        // the work and the memory of the whole check are bounded by the budget; the recursion depth is bounded by
        // `MAX_EXHAUSTIVENESS_DEPTH`. An exceeded budget or depth answers "not exhaustive" (fail closed) and the
        // caller reports the limit.
        //
        // No row left: no value of the remaining columns is matched. (Continuing column by column would reach the
        // same answer; stopping here keeps empty levels from recursing.)
        if matrix.is_empty() {
            return true;
        }
        // A row of wildcards matches every value of the remaining columns (the same answer the column-by-column
        // analysis reaches, without one level per column).
        if matrix
            .iter()
            .any(|row| row.iter().all(|p| matches!(p, NPat::Wild)))
        {
            return false;
        }
        let Some((&ty0, rest)) = tys.split_first() else {
            // Unreachable for well-formed matrices (a row of no columns is a row of wildcards); fail closed.
            return true;
        };
        if self.exhaust_depth >= self.exhaust_depth_limit {
            // Fail closed: the check stops everywhere (the shared "exceeded" state), and the depth is the reason.
            self.exhaust_exceeded = true;
            self.exhaust_depth_exceeded = true;
            return true;
        }
        self.exhaust_depth += 1;
        let uncovered = self.column_non_exhaustive(matrix, ty0, rest);
        self.exhaust_depth -= 1;
        uncovered
    }

    /// Charges a matrix of `rows` rows and `width` columns before it is built: one unit per cell and one per row
    /// (at least one unit).
    fn charge_matrix(&mut self, rows: usize, width: usize) -> bool {
        self.charge_exhaust(rows.saturating_mul(width).saturating_add(rows).max(1))
    }

    /// The work of materializing the payload view of an enum type ([`Analyzer::enum_payload_view`]): one unit per
    /// variant and per payload type, counted without allocating; `None` if `ety` is not an enum type.
    fn enum_payload_view_cost(&self, ety: Ty) -> Option<usize> {
        let count = |it: &mut dyn Iterator<Item = usize>| {
            it.fold(0usize, |acc, pls| acc.saturating_add(1).saturating_add(pls))
        };
        match ety {
            Ty::Enum(e) => {
                let vs = &self.enums.get(e as usize)?.variants();
                Some(count(&mut vs.iter().map(|v| v.payloads.len())))
            }
            Ty::Instance(id) => {
                let GenericBase::Enum(ge) = self.instances.get(id as usize)?.base else {
                    return None;
                };
                let vs = &self.generic_enums.get(ge as usize)?.variants();
                Some(count(&mut vs.iter().map(|(_, pls)| pls.len())))
            }
            Ty::OpenApp(j) => {
                let GenericBase::Enum(ge) = self.open_apps.get(j as usize)?.base else {
                    return None;
                };
                let vs = &self.generic_enums.get(ge as usize)?.variants();
                Some(count(&mut vs.iter().map(|(_, pls)| pls.len())))
            }
            _ => None,
        }
    }

    /// The payload types of every variant of an enum type, in variant order (the variants' names are not copied), with
    /// the type arguments of an instance or open application substituted (closed arguments interned; open ones
    /// substituted symbolically and charged to L7, failing closed).
    fn enum_payload_view(&mut self, ety: Ty) -> Option<Vec<Vec<Ty>>> {
        match ety {
            Ty::Enum(e) => Some(
                self.enums[e as usize]
                    .variants()
                    .iter()
                    .map(|v| v.payloads.clone())
                    .collect(),
            ),
            Ty::Instance(id) => {
                let base = self.instances[id as usize].base;
                let args = self.instances[id as usize].args.clone();
                let GenericBase::Enum(ge) = base else {
                    return None;
                };
                let slots: Vec<Vec<FieldTy>> = self.generic_enums[ge as usize]
                    .variants()
                    .iter()
                    .map(|(_, pls)| pls.clone())
                    .collect();
                Some(
                    slots
                        .into_iter()
                        .map(|pls| {
                            pls.iter()
                                .map(|p| self.subst_field(p, &args, Span::point(0)))
                                .collect()
                        })
                        .collect(),
                )
            }
            Ty::OpenApp(j) => {
                let (base, args) = {
                    let d = self.open_apps.get(j as usize)?;
                    (d.base, d.args.clone())
                };
                let GenericBase::Enum(ge) = base else {
                    return None;
                };
                let slots: Vec<Vec<FieldTy>> = self.generic_enums[ge as usize]
                    .variants()
                    .iter()
                    .map(|(_, pls)| pls.clone())
                    .collect();
                Some(
                    slots
                        .into_iter()
                        .map(|pls| {
                            pls.iter()
                                .map(|p| self.subst_field_open(p, &args, Span::point(0)))
                                .collect()
                        })
                        .collect(),
                )
            }
            _ => None,
        }
    }

    /// One level of [`Analyzer::matrix_non_exhaustive`]: the first column has type `ty0`, the others `rest`.
    fn column_non_exhaustive(&mut self, matrix: &[Vec<NPat>], ty0: Ty, rest: &[Ty]) -> bool {
        let width = rest.len();
        let wild_count = matrix
            .iter()
            .filter(|row| matches!(row[0], NPat::Wild))
            .count();
        match ty0 {
            Ty::Bool => {
                let mut has_t = false;
                let mut has_f = false;
                for row in matrix {
                    if let NPat::Bool(b) = row[0] {
                        if b {
                            has_t = true;
                        } else {
                            has_f = true;
                        }
                    }
                }
                if has_t && has_f {
                    [true, false].into_iter().any(|b| {
                        let kept = matrix
                            .iter()
                            .filter(|row| match row[0] {
                                NPat::Wild => true,
                                NPat::Bool(bb) => bb == b,
                                _ => false,
                            })
                            .count();
                        if !self.charge_matrix(kept, width) {
                            return true;
                        }
                        self.matrix_non_exhaustive(&specialize_bool(matrix, b), rest)
                    })
                } else {
                    if !self.charge_matrix(wild_count, width) {
                        return true;
                    }
                    self.matrix_non_exhaustive(&default_matrix(matrix), rest)
                }
            }
            Ty::Enum(_) | Ty::Instance(_) | Ty::OpenApp(_) if self.is_enum_type(ty0) => {
                // The payload view (every variant's payload types; names are not copied) is charged before it is built.
                let Some(view_cost) = self.enum_payload_view_cost(ty0) else {
                    return true;
                };
                if !self.charge_exhaust(view_cost.max(1)) {
                    return true;
                }
                let Some(variants) = self.enum_payload_view(ty0) else {
                    return true;
                };
                let nv = variants.len();
                // Partition the rows once: the rows headed by each variant, and the wildcard rows (every variant's
                // specialization keeps them). Specializing a variant then examines only its own rows plus the
                // wildcards, instead of the whole matrix once per variant.
                let mut by_tag: Vec<Vec<usize>> = vec![Vec::new(); nv];
                let mut wild_rows: Vec<usize> = Vec::new();
                for (i, row) in matrix.iter().enumerate() {
                    match &row[0] {
                        NPat::Variant(tag, _) => {
                            if let Some(rows) = by_tag.get_mut(usize::from(*tag)) {
                                rows.push(i);
                            }
                        }
                        NPat::Wild => wild_rows.push(i),
                        _ => {}
                    }
                }
                if nv > 0 && by_tag.iter().all(|rows| !rows.is_empty()) {
                    (0..nv).any(|tag| {
                        // Admitted enums have at most `MAX_COMPOSITE_MEMBERS` variants, so every tag fits; a tag
                        // that did not would be reported as non-exhaustive (fail closed), never truncated.
                        let Ok(tag16) = u16::try_from(tag) else {
                            return true;
                        };
                        let arity = variants[tag].len();
                        let kept = by_tag[tag].len() + wild_rows.len();
                        // The specialized matrix (`kept` rows of `arity + width` cells), its row index and the copied
                        // payload types, charged before any of them is built.
                        let cells = kept.saturating_mul(arity.saturating_add(width));
                        if !self
                            .charge_exhaust(cells.saturating_add(kept).saturating_add(arity).max(1))
                        {
                            return true;
                        }
                        let payloads = variants[tag].clone();
                        let mut sub_tys = payloads;
                        sub_tys.extend_from_slice(rest);
                        let mut rows = by_tag[tag].clone();
                        rows.extend_from_slice(&wild_rows);
                        rows.sort_unstable();
                        self.matrix_non_exhaustive(
                            &specialize_variant_rows(matrix, &rows, tag16, arity),
                            &sub_tys,
                        )
                    })
                } else {
                    if !self.charge_matrix(wild_count, width) {
                        return true;
                    }
                    self.matrix_non_exhaustive(&default_matrix(matrix), rest)
                }
            }
            _ => {
                if !self.charge_matrix(wild_count, width) {
                    return true;
                }
                self.matrix_non_exhaustive(&default_matrix(matrix), rest)
            }
        }
    }

    fn infer_call(
        &mut self,
        call_id: NodeId,
        callee: &Ident,
        type_args: &[pura_ast::TypeRef],
        args: &[Expr],
    ) -> Ty {
        // A3: a prelude constructor shorthand (`Some(x)`, `Ok(x)`, `Err(e)`) — only when the name resolves to nothing
        // else (the prelude is the outermost scope).
        if let Some(geid) = self.prelude_shorthand(&callee.name) {
            if !type_args.is_empty() {
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!(
                        "the prelude constructor `{}` takes no type arguments; write `{}::<…>::{}`",
                        callee.name, self.generic_enums[geid as usize].name, callee.name
                    ),
                    callee.span,
                );
                return Ty::Error;
            }
            return self.infer_prelude_ctor(call_id, callee, args, geid);
        }
        let arg_spans: Vec<Span> = args.iter().map(pura_ast::Expr::span).collect();
        // A3: a call of a generic function with explicit type arguments has known parameter types. When an argument is
        // a constructor that needs its expected type, the type arguments are resolved first (once; they are handed to
        // the generic call below, so nothing is resolved or reported twice) and each argument expects its substituted
        // parameter type. Every other call keeps the inherited order.
        let mut pre_targs: Option<Vec<Ty>> = None;
        let mut expected: Option<Vec<Ty>> = None;
        if !type_args.is_empty()
            && self.lookup_local(&callee.name).is_none()
            && args.iter().any(|a| self.ctor_needs_expected(a))
        {
            if let Some(&g) = self.generic_func_index.get(&callee.name) {
                let nparams = self.generic_funcs[g as usize].params.len();
                if type_args.len() == nparams {
                    let targs: Vec<Ty> = type_args.iter().map(|t| self.resolve_type(t)).collect();
                    if !targs.contains(&Ty::Error) {
                        let ptys = self.generic_funcs[g as usize].param_types.clone();
                        expected = Some(
                            ptys.iter()
                                .map(|p| self.subst_field_open(p, &targs, callee.span))
                                .collect(),
                        );
                    }
                    pre_targs = Some(targs);
                }
            }
        }
        // An argument that is a generic function used as a value takes the parameter's type as its expected type
        // when the callee's parameter types are known without inference (a binding of function type, or a
        // non-generic function).
        if expected.is_none() && args.iter().any(|a| self.takes_expected(a)) {
            expected = self.known_param_types(callee, type_args);
        }
        // A3 borrows: a binding read passed to a parameter of exactly a handle type of a directly called non-generic
        // function or native keeps the resource in its owning scope.
        if type_args.is_empty() && self.lookup_local(&callee.name).is_none() {
            let borrow: Vec<bool> = if let Some(fid) = self.func_ids.get(&callee.name) {
                self.model.functions[fid.0 as usize]
                    .params
                    .iter()
                    .map(|t| matches!(t, Ty::Handle(_)))
                    .collect()
            } else if !self.generic_func_index.contains_key(&callee.name) {
                self.native_def(&callee.name).map_or_else(Vec::new, |d| {
                    d.params
                        .iter()
                        .map(|l| matches!(l, Shape::Leaf(Leaf::Handle(_))))
                        .collect()
                })
            } else {
                Vec::new()
            };
            for (a, b) in args.iter().zip(borrow) {
                if b && matches!(a, Expr::Name(_)) {
                    self.resource_ok.insert(a.id());
                }
            }
        }
        let arg_tys: Vec<Ty> = args
            .iter()
            .enumerate()
            .map(|(i, a)| match expected.as_ref().and_then(|e| e.get(i)) {
                Some(t) => self.infer_expr_expecting(a, *t),
                None => self.infer_expr(a),
            })
            .collect();
        if self.const_depth > 0 {
            self.error(
                codes::NON_CONST,
                "a function call is not a constant expression",
                callee.span,
            );
        }
        // A2 lexical call resolution: the innermost binding wins, exactly as for a value reference. A local or
        // parameter named like the callee shadows every top-level function of that name: a binding of a
        // function type is called through its value; any other binding is not callable (`E0007`) — there is
        // never a fallback to a same-named top-level function.
        if let Some(res) = self.resolve_local(&callee.name, callee.span) {
            self.model.uses.insert(callee.id, res.symbol);
            if !type_args.is_empty() {
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!("`{}` is a value and takes no type arguments", callee.name),
                    callee.span,
                );
                return Ty::Error;
            }
            return match (self.func_parts(res.ty), res.ty) {
                (Some((params, ret)), _) => {
                    self.model.calls.insert(call_id, Callable::Indirect);
                    let what = format!("`{}`", callee.name);
                    self.check_indirect_args(
                        FuncTypeData { params, ret },
                        &what,
                        args,
                        &arg_tys,
                        callee.span,
                    )
                }
                (None, Ty::Error) => Ty::Error,
                (None, other) => {
                    let shown = self.ty_display(other);
                    self.error(
                        codes::NOT_CALLABLE,
                        format!(
                            "`{}` is not callable: it is a value of type `{shown}`",
                            callee.name
                        ),
                        callee.span,
                    );
                    Ty::Error
                }
            };
        }
        // A1.3: a call to a generic function (`id(5)` inferred, or `id::<Int>(5)` turbofish).
        if self.generic_func_index.contains_key(&callee.name) {
            return self
                .infer_generic_call(call_id, callee, type_args, pre_targs, &arg_tys, &arg_spans);
        }
        // Type arguments on a known non-generic function or native. An unknown callee is reported by the
        // not-callable diagnostic below instead of being described as an existing function.
        if !type_args.is_empty()
            && (self.functions.contains_key(&callee.name)
                || self.native_def(&callee.name).is_some())
        {
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "function `{}` is not generic and takes no type arguments",
                    callee.name
                ),
                callee.span,
            );
        }
        if let Some(sig) = self.functions.get(&callee.name) {
            let params = sig.params.clone();
            let ret = sig.ret;
            let fid = self.func_ids[&callee.name];
            self.model.calls.insert(call_id, Callable::Func(fid));
            self.model.calls.insert(callee.id, Callable::Func(fid));
            if params.len() != arg_tys.len() {
                self.error(
                    codes::ARITY,
                    format!(
                        "function `{}` expects {} argument(s), found {}",
                        callee.name,
                        params.len(),
                        arg_tys.len()
                    ),
                    callee.span,
                );
                return ret;
            }
            for (i, (expected, got)) in params.iter().zip(arg_tys.iter()).enumerate() {
                if *expected != Ty::Error && *got != Ty::Error && expected != got {
                    self.error(
                        codes::ARG_TYPE,
                        format!(
                            "argument {} of `{}` expects `{}`, found `{}`",
                            i + 1,
                            callee.name,
                            self.ty_display(*expected),
                            self.ty_display(*got)
                        ),
                        args[i].span(),
                    );
                }
            }
            return ret;
        }
        // A top-level `const` (never of a function type: a function value is not a constant expression) is
        // not callable — report it loudly rather than silently falling through to a native builtin.
        if let Some(res) = self.resolve(&callee.name, callee.span) {
            self.model.uses.insert(callee.id, res.symbol);
            self.error(
                codes::NOT_CALLABLE,
                format!("`{}` is a value, not a function", callee.name),
                callee.span,
            );
            return Ty::Error;
        }
        if let Some(sig) = self.native_def(&callee.name) {
            let uses_error = |s: &Shape| shape_any(s, &|l| *l == Leaf::Error);
            if self.error_shadowed && (sig.params.iter().any(uses_error) || uses_error(&sig.ret)) {
                self.error(
                    codes::NOT_CALLABLE,
                    format!(
                        "native `{}` uses the prelude `Error`, which a declaration in this module shadows",
                        callee.name
                    ),
                    callee.span,
                );
                return Ty::Error;
            }
            self.check_native_call(&callee.name, &sig, args, &arg_tys);
            let nid = sig.id;
            self.model.calls.insert(call_id, Callable::Native(nid));
            self.model.calls.insert(callee.id, Callable::Native(nid));
            return self.native_shape_ty(&callee.name, &sig.ret, callee.span);
        }
        if !self.name_failure(&callee.name, callee.span, Ns::Value) {
            self.error(
                codes::NOT_CALLABLE,
                format!("cannot find function `{}`", callee.name),
                callee.span,
            );
        }
        Ty::Error
    }

    /// Type-checks a call to a **generic** function: resolve or infer the concrete type arguments, check
    /// bound entailment (each argument satisfies its parameter's bounds — concretely, or, inside another
    /// generic body, against the caller's declared bounds, the bound-entailment rule), check the value arguments against
    /// the substituted parameter types, and return the substituted return type.
    fn infer_generic_call(
        &mut self,
        call_id: NodeId,
        callee: &Ident,
        type_args: &[pura_ast::TypeRef],
        pre_targs: Option<Vec<Ty>>,
        arg_tys: &[Ty],
        arg_spans: &[Span],
    ) -> Ty {
        let geid = self.generic_func_index[&callee.name];
        let site = GenericSite {
            geid,
            name: &callee.name,
            span: callee.span,
            fixed: &[],
        };
        self.infer_generic_call_at(call_id, &site, type_args, pre_targs, arg_tys, arg_spans)
    }

    /// Types a call of generic function `site.geid` (see [`Self::infer_generic_call`]). The first `site.fixed.len()`
    /// type arguments are already known (a member's owner parameters, fixed by its receiver or path); only the
    /// remaining ones come from `type_args` or from the arguments. Diagnostics name the callee `site.name`.
    pub(crate) fn infer_generic_call_at(
        &mut self,
        call_id: NodeId,
        site: &GenericSite<'_>,
        type_args: &[pura_ast::TypeRef],
        pre_targs: Option<Vec<Ty>>,
        arg_tys: &[Ty],
        arg_spans: &[Span],
    ) -> Ty {
        let geid = site.geid;
        let callee = GenericCallee {
            name: site.name,
            span: site.span,
        };
        let fixed = site.fixed;
        // Bound the COMPLETE inference operation against the aggregate L8 budget **before** doing it,
        // including before cloning any metadata. The charge is the precomputed **signature** structural
        // cost (params + param_types + return — read O(1), no re-traversal) plus the provided arguments; it
        // covers the signature clone and the inference scan + bound checks. Call resolution needs ONLY the
        // signature — never the retained open-application arena kept for model export — so that
        // body metadata is NOT cloned here. (Parameter/return-type substitution is separately metered by L7.)
        let infer_cost = self.generic_func_cost[geid as usize].saturating_add(arg_tys.len() as u64);
        if !self.charge_infer_work(infer_cost) {
            return Ty::Error;
        }
        // Clone ONLY the signature pieces, never the body's `open_apps` arena.
        let params = self.generic_funcs[geid as usize].params.clone();
        let param_types = self.generic_funcs[geid as usize].param_types.clone();
        let ret = self.generic_funcs[geid as usize].ret.clone();
        let nparams = params.len();

        // Concrete type arguments: the fixed prefix, then turbofish, else inferred from the arguments at `Param`
        // positions. A fixed parameter is never inferred: an argument at its position is checked against it below.
        if fixed.len() > nparams {
            return Ty::Error;
        }
        let targs: Vec<Ty> = if type_args.is_empty() {
            let mut inferred: Vec<Option<Ty>> = vec![None; nparams];
            for (slot, &t) in inferred.iter_mut().zip(fixed) {
                *slot = Some(t);
            }
            if arg_tys.len() == param_types.len() {
                // Local structural inference over the parameter types, within the work charged above.
                let roots: Vec<InferRoot<'_>> = param_types
                    .iter()
                    .zip(arg_tys.iter())
                    .map(|(declared, &actual)| InferRoot {
                        declared,
                        actual,
                        span: callee.span,
                    })
                    .collect();
                if !self.unify_structural(
                    &roots,
                    fixed.len(),
                    &mut inferred,
                    callee.name,
                    infer_cost,
                ) {
                    return Ty::Error;
                }
            }
            (0..nparams)
                .map(|k| {
                    inferred[k].unwrap_or_else(|| {
                        self.error(
                            codes::GENERICS_SEMA_PENDING,
                            format!(
                                "cannot infer type argument #{} of `{}`; use turbofish `{}::<…>`",
                                k + 1,
                                callee.name,
                                callee.name
                            ),
                            callee.span,
                        );
                        Ty::Error
                    })
                })
                .collect()
        } else {
            if fixed.len().saturating_add(type_args.len()) != nparams {
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!(
                        "generic function `{}` expects {} type argument(s), found {}",
                        callee.name,
                        nparams - fixed.len(),
                        type_args.len()
                    ),
                    callee.span,
                );
                return Ty::Error;
            }
            let given: Vec<Ty> = match pre_targs {
                Some(t) => t,
                None => type_args.iter().map(|t| self.resolve_type(t)).collect(),
            };
            fixed.iter().copied().chain(given).collect()
        };

        // Record the resolved generic model for this call site: the resolved generic function and
        // its concrete type arguments, so lowering consumes the resolution and never re-infers. Recorded
        // regardless of later bound/arg errors (a model is only surfaced when the whole analysis is
        // error-free, so a resolution with any `Ty::Error` argument is never observed).
        self.model.generic_calls.insert(
            call_id,
            GenericCallResolution {
                func: GenericFuncId(geid),
                type_args: targs.clone(),
            },
        );
        for &t in &targs {
            self.check_resource_position(t, "a type argument", callee.span);
        }

        // Bound entailment: each type argument must provide its parameter's declared bounds. A concrete
        // argument provides its derived capabilities; an open argument (a `Ty::Param` from the enclosing
        // generic body) provides only the caller's declared bounds for that parameter.
        for (i, (&targ, &need)) in targs.iter().zip(params.iter()).enumerate() {
            if targ == Ty::Error {
                continue;
            }
            let provided = match targ {
                Ty::Param(kk) => self.param_bound(kk),
                other => self.ty_capabilities(other),
            };
            if !need.is_subset_of(provided) {
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!(
                        "type argument #{} of `{}` does not satisfy its declared bounds",
                        i + 1,
                        callee.name
                    ),
                    callee.span,
                );
            }
        }

        // Value-argument arity + per-argument type check against the substituted parameter types.
        if arg_tys.len() != param_types.len() {
            self.error(
                codes::ARITY,
                format!(
                    "function `{}` expects {} argument(s), found {}",
                    callee.name,
                    param_types.len(),
                    arg_tys.len()
                ),
                callee.span,
            );
        } else {
            for (i, (pty, &aty)) in param_types.iter().zip(arg_tys.iter()).enumerate() {
                let expected = self.subst_field(pty, &targs, Span::point(0));
                if aty != Ty::Error && expected != Ty::Error && aty != expected {
                    let (ev, av) = (self.ty_display(expected), self.ty_display(aty));
                    self.error(
                        codes::ARG_TYPE,
                        format!(
                            "argument {} of `{}` expects `{ev}`, found `{av}`",
                            i + 1,
                            callee.name
                        ),
                        arg_spans[i],
                    );
                }
            }
        }

        self.subst_field(&ret, &targs, Span::point(0))
    }

    /// Checks a call against a free native's signature (the one place native argument rules
    /// live). Declared parameters are checked positionally; a variadic native then accepts any
    /// number of trailing arguments that have its bound (`print`: printable).
    fn check_native_call(&mut self, name: &str, sig: &FreeNative, args: &[Expr], arg_tys: &[Ty]) {
        let fixed = sig.params.len();
        let arity_ok = if sig.rest.is_some() {
            arg_tys.len() >= fixed
        } else {
            arg_tys.len() == fixed
        };
        if !arity_ok {
            self.error(
                codes::ARITY,
                format!(
                    "native `{name}` expects {}{} argument(s), found {}",
                    if sig.rest.is_some() { "at least " } else { "" },
                    fixed,
                    arg_tys.len()
                ),
                args.first().map_or_else(|| Span::point(0), |a| a.span()),
            );
            return;
        }
        for (i, shape) in sig.params.iter().enumerate() {
            let expected = &self.native_shape_ty(name, shape, args[i].span());
            let got = arg_tys[i];
            if *expected != Ty::Error && got != Ty::Error && *expected != got {
                self.error(
                    codes::ARG_TYPE,
                    format!(
                        "argument {} of native `{name}` expects `{}`, found `{}`",
                        i + 1,
                        self.ty_display(*expected),
                        self.ty_display(got)
                    ),
                    args[i].span(),
                );
            }
        }
        if let Some(bound) = sig.rest {
            for (i, got) in arg_tys.iter().enumerate().skip(fixed) {
                if *got != Ty::Error && !self.ty_has_bound(*got, bound) {
                    self.error(
                        codes::ARG_TYPE,
                        format!(
                            "native `{name}` cannot format a value of type `{}`",
                            self.ty_display(*got)
                        ),
                        args[i].span(),
                    );
                }
            }
        }
    }

    fn operand_error(&mut self, msg: &str, t: Ty, span: Span) {
        self.error(
            codes::OPERAND_TYPE,
            format!("{msg}, found `{}`", self.ty_display(t)),
            span,
        );
    }

    fn binop_error(&mut self, op: BinOp, lt: Ty, rt: Ty, span: Span) {
        self.error(
            codes::OPERAND_TYPE,
            format!(
                "operator `{}` cannot be applied to `{}` and `{}`",
                op.as_str(),
                self.ty_display(lt),
                self.ty_display(rt)
            ),
            span,
        );
    }
}

/// The nominal result type of an operator, used to limit error cascades when an operand is
/// already poisoned: arithmetic yields `Error` (type unknown), everything else yields `Bool`.
/// Whether a top-level item is declared `pub` (A4).
/// The built-in type names, which no record or enum may take.
fn is_primitive_type_name(name: &str) -> bool {
    matches!(name, "Int" | "Float" | "Bool" | "String" | "Unit")
}

fn item_is_pub(item: &Item) -> bool {
    let vis = match item {
        Item::Func(f) => f.vis,
        Item::Const(c) => c.vis,
        Item::Record(r) => r.vis,
        Item::Enum(e) => e.vis,
    };
    vis == pura_ast::Visibility::Public
}

fn nominal_result(op: BinOp) -> Ty {
    match op {
        BinOp::Add
        | BinOp::Sub
        | BinOp::Mul
        | BinOp::Div
        | BinOp::Rem
        | BinOp::BitAnd
        | BinOp::BitOr
        | BinOp::BitXor
        | BinOp::Shl
        | BinOp::Shr
        | BinOp::UShr => Ty::Error,
        _ => Ty::Bool,
    }
}

fn stmt_span(st: &Stmt) -> Span {
    match st {
        Stmt::Binding { span, .. }
        | Stmt::Assign { span, .. }
        | Stmt::SetField { span, .. }
        | Stmt::If { span, .. }
        | Stmt::While { span, .. }
        | Stmt::Return { span, .. }
        | Stmt::Break { span }
        | Stmt::Continue { span }
        | Stmt::SetIndex { span, .. } => *span,
        Stmt::For(f) => f.span,
        Stmt::Const(c) => c.span,
        Stmt::Expr(e) => e.span(),
        Stmt::Defer(d) => d.span,
        Stmt::Using(u) => u.span,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ids(src: &str) -> Vec<String> {
        let (_, d) = check_source("t.pr", src);
        d.semantic_ids()
    }

    /// Asserts that `src` analyzes cleanly (no lexical/syntactic/semantic errors).
    fn ok(src: &str) {
        let got = ids(src);
        assert!(got.is_empty(), "expected no diagnostics, got {got:?}");
    }

    /// Asserts that `src` produces exactly the given `semantic:<code>` ids (order-independent).
    fn err_has(src: &str, code: &str) {
        let got = ids(src);
        let want = format!("semantic:{code}");
        assert!(got.iter().any(|g| g == &want), "want {want}; got {got:?}");
    }

    // ---- Unit equality: Unit is Equatable; direct and structural `==` are consistent ----
    #[test]
    fn unit_equality_is_accepted() {
        // `() == ()` and `() != ()` type-check (Unit is Equatable; the result is Bool).
        ok("fn u() {}\nfn main() { let a = u() == u(); let b = u() != u(); }\n");
    }

    #[test]
    fn unit_is_not_comparable() {
        // Unit remains non-Comparable: `<` (ordering) is rejected.
        err_has(
            "fn u() {}\nfn main() { let a = u() < u(); }\n",
            codes::OPERAND_TYPE,
        );
    }

    #[test]
    fn record_with_unit_field_is_equatable() {
        // Structural equality over a Unit field is accepted, consistent with direct `==`.
        ok("fn u() {}\nrecord R { a: Int, z: Unit }\n\
            fn main() { let x = R { a: 1, z: u() }; let y = R { a: 1, z: u() }; let b = x == y; }\n");
    }

    // ---- A1.3 generics: generic records (type-checked at the sema level) ----

    #[test]
    fn generic_record_decl_alone_is_ok() {
        // Declaring a generic record is valid; it is only ever used through concrete instances.
        ok("record Pair<T, U> { first: T, second: U }\nfn main() {}");
    }

    #[test]
    fn generic_record_literal_inferred_and_turbofish_ok() {
        // Type arguments inferred from the field values.
        ok("record Pair<T, U> { first: T, second: U }\nfn main() { let p = Pair { first: 1, second: \"x\" }\n print(p.first) }");
        // Explicit turbofish.
        ok("record Pair<T, U> { first: T, second: U }\nfn main() { let p = Pair::<Int, String> { first: 1, second: \"x\" } }");
    }

    #[test]
    fn generic_record_field_access_is_substituted() {
        // `p.first : Int`, `p.second : String` — usable where those concrete types are required.
        ok("record Pair<T, U> { first: T, second: U }\nfn f(p: Pair<Int, String>) -> Int { return p.first }\nfn main() {}");
    }

    #[test]
    fn distinct_instantiations_are_not_interchangeable() {
        // `Pair<Int,String>` and `Pair<String,Int>` are different nominal types.
        err_has(
            "record Pair<T, U> { first: T, second: U }\nfn f(p: Pair<Int, String>) -> Pair<String, Int> { return p }\nfn main() {}",
            codes::RETURN_TYPE,
        );
    }

    #[test]
    fn field_value_type_mismatch_rejected() {
        err_has(
            "record Box<T> { v: T }\nfn main() { let b: Box<Int> = Box::<Int> { v: \"x\" } }",
            codes::RECORD_SHAPE,
        );
    }

    #[test]
    fn bound_violation_rejected() {
        // `Float` is not `Hashable`, so it cannot instantiate a `Hashable` parameter.
        err_has(
            "record Keyed<K: Hashable> { k: K }\nfn main() { let x = Keyed::<Float> { k: 1.0 } }",
            codes::GENERICS_SEMA_PENDING,
        );
    }

    #[test]
    fn bound_satisfied_ok() {
        // `Int` is `Hashable`, so it satisfies the bound.
        ok("record Keyed<K: Hashable> { k: K }\nfn main() { let x = Keyed::<Int> { k: 1 } }");
    }

    // ---- memoized, cycle-safe capability derivation ----

    #[test]
    fn shared_dag_capability_derivation_is_not_exponential() {
        // A diamond-shared record DAG N levels deep. With memoization each level's capabilities are
        // computed once (linear). A per-path traversal would attempt ~2^N visits and this test would hang.
        let n = 26;
        let mut src = String::from("record L0 { a: Int }\n");
        for i in 1..=n {
            src.push_str(&format!("record L{i} {{ x: L{p}, y: L{p} }}\n", p = i - 1));
        }
        // `==` over the top type forces Equatable derivation across the whole shared DAG.
        src.push_str(&format!(
            "fn f(p: L{n}, q: L{n}) -> Bool {{ return p == q }}\nfn main() {{}}\n"
        ));
        ok(&src);
    }

    #[test]
    fn capability_derivation_is_stack_safe_for_deep_nesting() {
        // A 12_000-deep linear record chain. Derivation uses an explicit heap work-stack, so it completes
        // regardless of depth; a native-recursive derivation would overflow the call stack at this depth.
        let n = 12_000;
        let mut src = String::from("record L0 { a: Int }\n");
        for i in 1..=n {
            src.push_str(&format!("record L{i} {{ x: L{} }}\n", i - 1));
        }
        src.push_str(&format!(
            "fn f(p: L{n}, q: L{n}) -> Bool {{ return p == q }}\nfn main() {{}}\n"
        ));
        ok(&src);
    }

    #[test]
    fn exhausted_or_cyclic_derivation_is_not_capability_satisfaction() {
        // A recursive generic instantiation is rejected (occurs-check) and its derivation fails
        // closed — it must never be accepted as satisfying a bound via an incomplete/cyclic traversal.
        err_has(
            "record Node<T: Hashable> { v: T }\nrecord Loop<T> { n: Loop<Int> }\nfn main() {}",
            codes::RECURSIVE_RECORD,
        );
    }

    // ---- capability derivation over complete declarations only ----

    #[test]
    fn capability_not_derived_over_incomplete_declaration() {
        // `Box<Int>` contains a `Float`, so it is NOT Hashable; `Key<Box<Int>>` must be rejected
        // regardless of declaration order (derivation runs over resolved members, never empty ones).
        let bad = codes::GENERICS_SEMA_PENDING;
        err_has(
            "record Consumer { key: Key<Box<Int>> }\nrecord Key<T: Hashable> { value: T }\nrecord Box<T> { value: Float }\nfn main() {}",
            bad,
        );
        // Permutation: a different declaration order gives the same rejection.
        err_has(
            "record Box<T> { value: Float }\nrecord Key<T: Hashable> { value: T }\nrecord Consumer { key: Key<Box<Int>> }\nfn main() {}",
            bad,
        );
    }

    #[test]
    fn deferred_bound_valid_case_still_accepted() {
        // A field-position instantiation whose argument DOES satisfy the bound is accepted (the deferred
        // validation must not reject a valid program).
        ok("record Holder { k: Key<Int> }\nrecord Key<T: Hashable> { value: T }\nfn main() {}");
    }

    // ---- generic parameter declaration validation ----

    #[test]
    fn duplicate_type_parameter_rejected() {
        err_has(
            "record Pair<T, T> { first: T, second: T }\nfn main() {}",
            codes::REDECLARATION,
        );
        err_has("fn f<T, T>(x: T) {}\nfn main() {}", codes::REDECLARATION);
        err_has("enum E<T, T> { V(T) }\nfn main() {}", codes::REDECLARATION);
    }

    #[test]
    fn type_parameter_colliding_with_primitive_rejected() {
        err_has(
            "record R<Int> { x: Int }\nfn main() {}",
            codes::GENERICS_SEMA_PENDING,
        );
    }

    #[test]
    fn unknown_bound_rejected() {
        err_has(
            "record R<T: Nope> { x: T }\nfn main() {}",
            codes::GENERICS_SEMA_PENDING,
        );
    }

    #[test]
    fn recursive_generic_instantiation_rejected() {
        // A finite value representation cannot hold an infinitely-expanding instance.
        err_has(
            "record Loop<T> { x: Loop<Int> }\nfn main() {}",
            codes::RECURSIVE_RECORD,
        );
    }

    #[test]
    fn missing_type_arguments_rejected() {
        err_has(
            "record Pair<T, U> { first: T, second: U }\nfn f(p: Pair) {}\nfn main() {}",
            codes::GENERICS_SEMA_PENDING,
        );
    }

    #[test]
    fn generic_equality_and_print_ok() {
        // A generic instance of all-Equatable/Printable fields is Equatable and Printable.
        ok("record Pair<T, U> { first: T, second: U }\nfn main() { let a = Pair { first: 1, second: 2 }\n let b = Pair { first: 1, second: 2 }\n let c = a == b\n print(a) }");
    }

    // ---- A1.3 generics: generic enums + pattern matching ----

    #[test]
    fn generic_enum_decl_alone_is_ok() {
        ok("enum Opt<T> { None, Some(T) }\nfn main() {}");
    }

    #[test]
    fn generic_enum_ctor_inferred_and_turbofish_ok() {
        ok("enum Opt<T> { None, Some(T) }\nfn main() { let a = Opt::Some(1)\n let b = Opt::<Int>::None }");
    }

    #[test]
    fn generic_enum_match_exhaustive_ok() {
        ok("enum Opt<T> { None, Some(T) }\nfn f(o: Opt<Int>) -> Int { return match o { Some(n) => n, None => 0 } }\nfn main() {}");
    }

    #[test]
    fn generic_enum_match_non_exhaustive_rejected() {
        err_has(
            "enum Opt<T> { None, Some(T) }\nfn f(o: Opt<Int>) -> Int { return match o { Some(n) => n } }\nfn main() {}",
            codes::MATCH_NOT_EXHAUSTIVE,
        );
    }

    #[test]
    fn generic_enum_match_binds_substituted_payload() {
        ok("enum Opt<T> { None, Some(T) }\nfn f(o: Opt<String>) -> String { return match o { Some(s) => s, None => \"\" } }\nfn main() {}");
    }

    #[test]
    fn generic_enum_payload_type_mismatch_rejected() {
        err_has(
            "enum Opt<T> { None, Some(T) }\nfn main() { let a = Opt::<Int>::Some(\"x\") }",
            codes::ENUM_SHAPE,
        );
    }

    #[test]
    fn distinct_generic_enum_instances_not_interchangeable() {
        err_has(
            "enum Opt<T> { None, Some(T) }\nfn f(o: Opt<Int>) -> Opt<String> { return o }\nfn main() {}",
            codes::RETURN_TYPE,
        );
    }

    #[test]
    fn generic_enum_bound_violation_rejected() {
        err_has(
            "enum Keyed<K: Hashable> { V(K) }\nfn main() { let a = Keyed::<Float>::V(1.0) }",
            codes::GENERICS_SEMA_PENDING,
        );
    }

    // ---- A1.3 generics: minimal generic functions ----

    #[test]
    fn generic_fn_decl_and_identity_ok() {
        ok("fn id<T>(x: T) -> T { return x }\nfn main() { let a = id(5)\n let b = id::<String>(\"x\") }");
    }

    #[test]
    fn generic_fn_pass_through_laundering_rejected() {
        // A value of `Param(1)` returned where `Param(0)` is declared is a type error, even though it
        // only passes through `return`.
        err_has(
            "fn bad<T, U>(x: T, y: U) -> T { return y }\nfn main() {}",
            codes::RETURN_TYPE,
        );
    }

    #[test]
    fn generic_fn_capability_body_op_gated() {
        // `==` on an unbounded parameter is rejected; with `Equatable` it is accepted.
        err_has(
            "fn eq<T>(a: T, b: T) -> Bool { return a == b }\nfn main() {}",
            codes::OPERAND_TYPE,
        );
        ok("fn eq<T: Equatable>(a: T, b: T) -> Bool { return a == b }\nfn main() {}");
    }

    #[test]
    fn generic_fn_comparable_body_op_gated() {
        ok("fn max<T: Comparable>(a: T, b: T) -> T { if a < b { return b }\n return a }\nfn main() {}");
        err_has(
            "fn bad<T>(a: T, b: T) -> Bool { return a < b }\nfn main() {}",
            codes::OPERAND_TYPE,
        );
    }

    #[test]
    fn generic_fn_printable_body_op_gated() {
        ok("fn show<T: Printable>(x: T) { print(x) }\nfn main() {}");
        err_has(
            "fn show<T>(x: T) { print(x) }\nfn main() {}",
            codes::ARG_TYPE,
        );
    }

    #[test]
    fn generic_call_bound_entailment_negative() {
        // An unconstrained caller parameter cannot satisfy a constrained callee parameter.
        err_has(
            "fn eq<T: Equatable>(a: T, b: T) -> Bool { return a == b }\nfn compare<U>(a: U, b: U) -> Bool { return eq::<U>(a, b) }\nfn main() {}",
            codes::GENERICS_SEMA_PENDING,
        );
    }

    #[test]
    fn generic_call_bound_entailment_positive() {
        ok("fn eq<T: Equatable>(a: T, b: T) -> Bool { return a == b }\nfn pair_eq<U: Equatable>(a: U, b: U) -> Bool { return eq::<U>(a, b) }\nfn main() {}");
    }

    #[test]
    fn generic_call_arg_type_mismatch_rejected() {
        // `id::<String>(5)`: the argument `5` (Int) does not match the substituted parameter type String.
        err_has(
            "fn id<T>(x: T) -> T { return x }\nfn main() { let a = id::<String>(5) }",
            codes::ARG_TYPE,
        );
    }

    #[test]
    fn generic_call_result_is_substituted() {
        // `id::<Int>(5)` has type `Int`, usable in arithmetic.
        ok("fn id<T>(x: T) -> T { return x }\nfn main() { let a = id::<Int>(5) + 1 }");
    }

    // ---- A1.3 generics: open applications at the semantic level ----

    #[test]
    fn open_application_record_field_is_accepted() {
        // A record field that is an OPEN application of a parameter (`Box<T>`) is now represented as a
        // `TypeExpr::App` and type-checks (previously fail-closed). `Box` is unbounded, so the symbolic
        // bound entailment is trivially satisfied.
        ok("record Box<T> { v: T }\nrecord Wrap<T> { b: Box<T> }\nfn main() {}");
    }

    #[test]
    fn open_application_enum_payload_is_accepted() {
        ok("record Box<T> { v: T }\nenum Opt<T> { None, Some(Box<T>) }\nfn main() {}");
    }

    #[test]
    fn open_application_instantiates_and_derives_capabilities() {
        // `Wrap<Int>` substitutes the open field `Box<T>` to the concrete instance `Box<Int>`, is
        // Equatable (every component is), and equates — exercising substitution + interning + derivation
        // of the open application on the real path (not just the declaration).
        ok("record Box<T> { v: T }\nrecord Wrap<T> { b: Box<T> }\n\
            fn eq(a: Wrap<Int>, c: Wrap<Int>) -> Bool { return a == c }\nfn main() {}");
    }

    #[test]
    fn open_application_nested_recursion_is_rejected() {
        // `Bad<T> { n: Bad<T> }` via an open application has no finite representation. Instantiated at a
        // use site (`Bad<Int>`), it is rejected at the semantic level (the post-body occurs-check sweep).
        err_has(
            "record Bad<T> { n: Bad<T> }\nfn f(x: Bad<Int>) {}\nfn main() {}",
            codes::RECURSIVE_RECORD,
        );
    }

    #[test]
    fn open_application_bound_entailment_is_enforced() {
        // `Keyed<T>` requires `T: Hashable`; a field `Keyed<U>` where `U` is only `Equatable` must be
        // rejected (symbolic entailment: U's bound does not satisfy Keyed's T: Hashable).
        err_has(
            "record Keyed<T: Hashable> { k: T }\nrecord Holder<U: Equatable> { h: Keyed<U> }\nfn main() {}",
            codes::GENERICS_SEMA_PENDING,
        );
    }

    #[test]
    fn open_application_bound_entailment_accepts_sufficient_bound() {
        // When the enclosing parameter's bound is sufficient (`U: Hashable` for `Keyed<T: Hashable>`),
        // the open-application field is accepted.
        ok("record Keyed<T: Hashable> { k: T }\nrecord Holder<U: Hashable> { h: Keyed<U> }\nfn main() {}");
    }

    // ---- Bounds of open applications in generic-function signatures ----
    //
    // A generic function's parameter and return types are checked against the declared bounds of the generic types
    // they apply, at the declaration, whether or not the function is ever called. Each case below declares a function
    // that is never called, so only the declaration-time check can reject it.

    /// The bound diagnostics (`E0031`) of `src`, as `(message, source text under the span)`, plus every diagnostic id
    /// in emission order.
    fn bound_diags(src: &str) -> (Vec<(String, String)>, Vec<String>) {
        let (_, d) = check_source("t.pr", src);
        let bound = d
            .items()
            .iter()
            .filter(|x| x.code == codes::GENERICS_SEMA_PENDING)
            .map(|x| {
                let text = src
                    .get(x.span.lo as usize..x.span.hi as usize)
                    .unwrap_or("<span outside the source>")
                    .to_string();
                (x.message.clone(), text)
            })
            .collect();
        (bound, d.semantic_ids())
    }

    /// Asserts that `src` yields exactly one diagnostic, the bound error `E0031`, located on `arg` and with a message
    /// containing `msg`.
    fn sig_bound_rejected(src: &str, arg: &str, msg: &str) {
        let (bound, ids) = bound_diags(src);
        assert_eq!(ids, vec!["semantic:E0031".to_string()], "for:\n{src}");
        assert_eq!(bound.len(), 1, "for:\n{src}");
        assert_eq!(bound[0].1, arg, "span text for:\n{src}");
        assert!(
            bound[0].0.contains(msg),
            "message {:?} lacks {msg:?} for:\n{src}",
            bound[0].0
        );
    }

    const SET_ELEMENT_MSG: &str = "must be Hashable (it is used as a set element)";
    const DECLARED_BOUND_MSG: &str = "does not satisfy its declared bounds";

    #[test]
    fn generic_signature_parameter_bound_is_checked_without_a_call() {
        sig_bound_rejected(
            "fn f<K>(s: Set<K>) -> Int { return 1 }\nfn main() {}",
            "K",
            SET_ELEMENT_MSG,
        );
        // A map key needs `Hashable` too; the value position has no bound.
        sig_bound_rejected(
            "fn f<K, V>(m: Map<K, V>) -> Int { return 1 }\nfn main() {}",
            "K",
            "must be Hashable (it is used as a key)",
        );
    }

    #[test]
    fn generic_signature_return_bound_is_checked_without_a_call() {
        sig_bound_rejected(
            "fn f<K>(x: K) -> Option<Set<K>> { return None }\nfn main() {}",
            "K",
            SET_ELEMENT_MSG,
        );
    }

    #[test]
    fn generic_signature_function_type_bound_is_checked_without_a_call() {
        // In a parameter's function type, both in its parameter and in its return.
        sig_bound_rejected(
            "fn f<K>(g: fn(Set<K>) -> Int) -> Int { return 1 }\nfn main() {}",
            "K",
            SET_ELEMENT_MSG,
        );
        sig_bound_rejected(
            "fn f<K>(g: fn(Int) -> Set<K>) -> Int { return 1 }\nfn main() {}",
            "K",
            SET_ELEMENT_MSG,
        );
        // As the function's own return type. The closure in the body repeats the type and is rejected on its own,
        // after the signature.
        let src = "fn f<K>(x: K) -> fn(Set<K>) -> Int { return fn(s: Set<K>) -> Int { return 1 } }\nfn main() {}";
        let (_, d) = check_source("t.pr", src);
        let at: Vec<(usize, &str)> = d
            .items()
            .iter()
            .map(|x| {
                assert_eq!(x.code, codes::GENERICS_SEMA_PENDING, "{}", x.message);
                (
                    x.span.lo as usize,
                    &src[x.span.lo as usize..x.span.hi as usize],
                )
            })
            .collect();
        let sig_k = src.find("Set<K>").unwrap() + 4;
        // The body check locates its error on the whole application.
        let body_set = src.rfind("Set<K>").unwrap();
        assert_eq!(at, vec![(sig_k, "K"), (body_set, "Set<K>")]);
    }

    #[test]
    fn generic_signature_declared_record_and_enum_bounds_are_checked_without_a_call() {
        // `U: Equatable` does not entail `T: Hashable`.
        sig_bound_rejected(
            "record Keyed<T: Hashable> { k: T }\nfn f<U: Equatable>(x: Keyed<U>) -> Int { return 1 }\nfn main() {}",
            "U",
            DECLARED_BOUND_MSG,
        );
        sig_bound_rejected(
            "enum KE<T: Hashable> { V(T) }\nfn f<U>(x: KE<U>) -> Int { return 1 }\nfn main() {}",
            "U",
            DECLARED_BOUND_MSG,
        );
        // Declaration order does not matter: the record is declared after the function.
        sig_bound_rejected(
            "fn f<U>(x: Keyed<U>) -> Int { return 1 }\nrecord Keyed<T: Hashable> { k: T }\nfn main() {}",
            "U",
            DECLARED_BOUND_MSG,
        );
    }

    #[test]
    fn generic_signature_nested_composite_bound_is_checked_without_a_call() {
        // `Pair<U, U>` is Hashable only if `U` is; `U: Equatable` is not enough for `Box<X: Hashable>`.
        sig_bound_rejected(
            "record Pair<A, B> { x: A, y: B }\nrecord Box<X: Hashable> { b: X }\n\
             fn f<U: Equatable>(o: Box<Pair<U, U>>) -> Int { return 1 }\nfn main() {}",
            "Pair<U, U>",
            DECLARED_BOUND_MSG,
        );
        // The violation inside an unbounded application is still found (`List<Set<K>>`).
        sig_bound_rejected(
            "fn f<K>(s: List<Set<K>>) -> Int { return 1 }\nfn main() {}",
            "K",
            SET_ELEMENT_MSG,
        );
    }

    #[test]
    fn generic_signature_bounds_accept_sufficient_bounds() {
        ok("record Keyed<T: Hashable> { k: T }\nrecord Pair<A, B> { x: A, y: B }\n\
            record Box<X: Hashable> { b: X }\nenum KE<T: Hashable> { V(T) }\n\
            fn a<K: Hashable>(s: Set<K>) -> Int { return 1 }\n\
            fn b<K: Hashable>(x: K) -> Option<Set<K>> { return None }\n\
            fn c<K: Hashable>(g: fn(Set<K>) -> Int) -> fn(Int) -> Set<K> { return fn(i: Int) -> Set<K> { return Set::of() } }\n\
            fn d<U: Hashable>(x: Keyed<U>) -> Int { return 1 }\n\
            fn e<K: Hashable, V>(m: Map<K, V>) -> Int { return 1 }\n\
            fn f<U: Hashable>(o: Box<Pair<U, U>>) -> Int { return 1 }\n\
            fn g<U: Hashable>(x: KE<U>) -> List<Set<U>> { return [] }\n\
            fn h<K>(x: List<K>, y: Option<K>) -> Map<Int, K> { return Map::new() }\n\
            fn main() {}");
        // A closed type argument that satisfies the bound, next to an open one.
        ok("record Keyed<T: Hashable> { k: T }\nfn f<U>(x: U, k: Keyed<Int>, s: Set<String>) -> Int { return 1 }\nfn main() {}");
    }

    #[test]
    fn generic_signature_closed_bound_violation_is_still_rejected() {
        // A closed application in a generic signature is checked as in a non-generic one.
        sig_bound_rejected(
            "fn f<U>(x: U, s: Set<Float>) -> Int { return 1 }\nfn main() {}",
            "Set<Float>",
            "must be Hashable",
        );
        // In a non-generic signature the same error is reported, located on the application (the check is not new;
        // that signature is resolved more than once, so the number of copies is not asserted here).
        let (bound, _) = bound_diags("fn f(s: Set<Float>) -> Int { return 1 }\nfn main() {}");
        assert!(!bound.is_empty());
        assert!(bound
            .iter()
            .all(|(m, t)| t == "Set<Float>" && m.contains("must be Hashable")));
    }

    #[test]
    fn generic_signature_bound_errors_precede_body_errors() {
        // A signature's bound error is reported while signatures are collected, before any body is analyzed — the
        // same phase as a closed signature type's bound error — even when the offending function comes after.
        let (_, ids) = bound_diags(
            "fn main() { let x: Int = \"s\" }\nfn f<K>(s: Set<K>) -> Int { return 1 }\n",
        );
        assert_eq!(
            ids,
            vec!["semantic:E0031".to_string(), "semantic:E0010".to_string()]
        );
    }

    #[test]
    fn generic_signature_bound_error_is_reported_once_per_position() {
        // Two offending positions give two diagnostics, each reported exactly once.
        let src = "fn f<K, J>(s: Set<K>, m: Map<J, Int>) -> Int { return 1 }\nfn main() {}";
        let (bound, ids) = bound_diags(src);
        assert_eq!(ids.len(), 2, "{ids:?}");
        let spans: Vec<&str> = bound.iter().map(|b| b.1.as_str()).collect();
        assert_eq!(spans, vec!["K", "J"]);
    }

    #[test]
    fn open_application_depth_limit_is_enforced() {
        // A deeply nested open application exceeding the L4 instantiation-depth limit (32) is rejected
        // before construction.
        let mut ty = String::from("T");
        for _ in 0..40 {
            ty = format!("Box<{ty}>");
        }
        err_has(
            &format!("record Box<T> {{ v: T }}\nrecord Deep<T> {{ d: {ty} }}\nfn main() {{}}"),
            codes::GENERICS_SEMA_PENDING,
        );
    }

    #[test]
    fn occurs_check_shared_dag_work_is_bounded_not_exponential() {
        // A deep shared-DAG generic instantiation (each level references the previous twice) must be
        // checked in LINEAR, memoized time; without finiteness memoization the occurs-check is 2^N. We
        // assert the *outcome deterministically* (accepted, finite) AND that the aggregate occurs-check
        // work (`subst_work`) stays far below exponential — a deterministic work-budget assertion, not a
        // wall-clock/hang check. 2^40 ≈ 1.1e12; the bound here is 1<<16.
        let mut src = String::from("record L0<T> { a: T }\n");
        for i in 1..=40 {
            src.push_str(&format!(
                "record L{i}<T> {{ x: L{p}<T>, y: L{p}<T> }}\n",
                p = i - 1
            ));
        }
        src.push_str("fn f(z: L40<Int>) {}\nfn main() {}\n");
        let (_, parsed) = pura_parser::parse_source("t.pr", src);
        assert!(!parsed.diagnostics.has_errors());
        let run = analyze_for_test(&parsed.program, crate::generics::GenericsLimits::DEFAULT);
        assert!(
            !run.diagnostics.has_errors(),
            "shared DAG is finite and must be accepted; got {:?}",
            run.diagnostics.semantic_ids()
        );
        assert_eq!(run.instances, 41, "L0..L40 interned once each");
        assert!(
            run.subst_work < (1 << 16),
            "occurs-check work must be near-linear, not exponential; subst_work = {}",
            run.subst_work
        );
        assert!(
            run.caps_work < (1 << 16),
            "capability derivation (L9) must also be near-linear; caps_work = {}",
            run.caps_work
        );
    }

    #[test]
    fn capability_derivation_work_is_linear_on_a_deep_chain() {
        // Capability derivation over a deep record chain (R0 → R1 → … → R_{N-1}) must do work LINEAR in N
        // (each node materialized + charged once; the on-path membership is a set, not a linear scan). A
        // re-traversal or quadratic on-path cost would make the charged work grow super-linearly. We assert
        // the charged L9 work for N and 2N scales ~linearly, deterministically (no wall-clock).
        fn chain_eq(n: usize) -> String {
            let mut s = String::new();
            s.push_str(&format!("record R{} {{ v: Int }}\n", n - 1));
            for i in 0..n - 1 {
                s.push_str(&format!("record R{i} {{ x: R{} }}\n", i + 1));
            }
            // `a == b` on R0 triggers equality-capability derivation over the whole chain.
            s.push_str("fn f(a: R0, b: R0) -> Bool { return a == b }\nfn main() {}\n");
            s
        }
        let caps = |n: usize| -> u64 {
            let (_, p) = pura_parser::parse_source("t.pr", chain_eq(n));
            assert!(!p.diagnostics.has_errors());
            let run = analyze_for_test(&p.program, crate::generics::GenericsLimits::DEFAULT);
            assert!(
                !run.diagnostics.has_errors(),
                "{:?}",
                run.diagnostics.semantic_ids()
            );
            run.caps_work
        };
        let (c_n, c_2n) = (caps(200), caps(400));
        assert!(c_n > 0 && c_2n > 0);
        assert!(
            c_2n <= 3 * c_n,
            "capability-derivation work must scale ~linearly with chain depth: caps(200)={c_n}, caps(400)={c_2n}"
        );
    }

    #[test]
    fn occurs_check_is_stack_safe_on_deep_distinct_chain() {
        // Resource safety: a deep chain of DISTINCT, finite composites reached
        // through one generic instance (`G<Int>` → C0 → C1 → … → C_{N-1}) must be occurs-checked without
        // native-recursion stack growth. The chain is all-distinct and finite, so memoization cannot
        // shorten the first descent — only the iterative explicit-stack traversal keeps it safe. This test
        // runs on the default ~2MB test-thread stack; the previous native-recursive occurs-check
        // overflowed (SIGABRT) here at this depth. Asserting a clean ACCEPT is a deterministic
        // pass/fail (no wall-clock), and a stack overflow would abort the process.
        let n = 20_000usize;
        let mut src = String::new();
        src.push_str(&format!("record C{} {{ x: Int }}\n", n - 1));
        for i in 0..n - 1 {
            src.push_str(&format!("record C{i} {{ x: C{} }}\n", i + 1));
        }
        src.push_str("record G<T> { x: C0, t: T }\nfn f(a: G<Int>) {}\nfn main() {}\n");
        let (_, parsed) = pura_parser::parse_source("t.pr", &src);
        assert!(!parsed.diagnostics.has_errors());
        let run = analyze_for_test(&parsed.program, crate::generics::GenericsLimits::DEFAULT);
        assert!(
            !run.diagnostics.has_errors(),
            "deep finite chain must be accepted; got {:?}",
            run.diagnostics.semantic_ids()
        );
    }

    #[test]
    fn substitution_work_fails_closed_when_l7_budget_is_exhausted() {
        // Resource safety: aggregate substitution/occurs-check work is bounded by L7 across
        // ALL paths. With a tiny injected L7 budget, a modest shared-DAG deterministically exhausts the
        // budget and fails **closed** with a controlled diagnostic (GENERICS_SEMA_PENDING) — never a hang,
        // panic, or silent acceptance. (Deterministic: same program + same tiny cap ⇒ same rejection.)
        let mut src = String::from("record L0<T> { a: T }\n");
        for i in 1..=20 {
            src.push_str(&format!(
                "record L{i}<T> {{ x: L{p}<T>, y: L{p}<T> }}\n",
                p = i - 1
            ));
        }
        src.push_str("fn f(z: L20<Int>) {}\nfn main() {}\n");
        let (_, parsed) = pura_parser::parse_source("t.pr", &src);
        assert!(!parsed.diagnostics.has_errors());
        let mut limits = crate::generics::GenericsLimits::DEFAULT;
        limits.max_substitution_work = 8; // tiny: exhausted almost immediately
        let run = analyze_for_test(&parsed.program, limits);
        let ids = run.diagnostics.semantic_ids();
        let want = format!("semantic:{}", codes::GENERICS_SEMA_PENDING);
        assert!(
            ids.iter().any(|g| g == &want),
            "L7 exhaustion must fail closed with a controlled diagnostic; got {ids:?}"
        );
        assert!(
            run.subst_work <= 9,
            "work must stop at the cap (fail-closed), not run unbounded; subst_work = {}",
            run.subst_work
        );
    }

    #[test]
    fn finiteness_cache_never_holds_body_scoped_identities() {
        // Resource safety: the finiteness cache's lifetime is the whole analysis, which is
        // sound only because its keys are module-global canonical identities (Record/Enum/Instance).
        // Body-scoped `Param`/`OpenApp` must NEVER be cached (they would be unsound across function bodies).
        // Exercise generic bodies (Param + OpenApp) AND concrete instances together.
        let src = "record Box<T> { v: T }\n\
                   record Pair<A, B> { a: A, b: B }\n\
                   fn id<T>(x: T) -> T { return x }\n\
                   fn wrap<T>(x: Box<T>) -> Box<T> { return x }\n\
                   fn f(p: Pair<Int, Box<Bool>>) {}\n\
                   fn main() {}\n";
        let (_, parsed) = pura_parser::parse_source("t.pr", src);
        assert!(!parsed.diagnostics.has_errors());
        let run = analyze_for_test(&parsed.program, crate::generics::GenericsLimits::DEFAULT);
        assert!(!run.diagnostics.has_errors());
        for k in &run.finite_memo_keys {
            assert!(
                matches!(k, Ty::Record(_) | Ty::Enum(_) | Ty::Instance(_)),
                "finite_memo must hold only module-global identities; found {k:?}"
            );
        }
    }

    #[test]
    fn inference_work_is_charged_on_the_real_path_and_bounded() {
        // Resource safety: generic-call inference charges the aggregate L8 budget on the real call path
        // (not merely "bounded by L1"). Two inferred generic calls charge a small, deterministic amount.
        let src = "fn id<T>(x: T) -> T { return x }\n\
                   fn main() { let a = id(3); let b = id(true); }\n";
        let (_, parsed) = pura_parser::parse_source("t.pr", src);
        assert!(!parsed.diagnostics.has_errors());
        let run = analyze_for_test(&parsed.program, crate::generics::GenericsLimits::DEFAULT);
        assert!(
            !run.diagnostics.has_errors(),
            "{:?}",
            run.diagnostics.semantic_ids()
        );
        // Each call: 1 value param + 1 type param = 2 units; two calls ⇒ 4. Charged and bounded.
        assert!(
            run.infer_work >= 2 && run.infer_work < (1 << 16),
            "inference work must be charged and bounded; infer_work = {}",
            run.infer_work
        );
    }

    #[test]
    fn resolved_model_exports_generic_declarations() {
        // Resolved-model export: the generic declarations (decl identities + bounds + arity), in order.
        let m = model_of(
            "record Box<T> { v: T }\nrecord Pair<A, B> { a: A, b: B }\n\
             enum Opt<T> { None, Some(T) }\nfn id<T>(x: T) -> T { return x }\nfn main() {}\n",
        );
        let gr: Vec<&str> = m
            .generic_records()
            .iter()
            .map(|d| d.name.as_str())
            .collect();
        assert_eq!(gr, vec!["Box", "Pair"]);
        assert_eq!(m.generic_records()[1].params.len(), 2); // Pair has two type parameters
                                                            // The user's generic enums come first, in declaration order; the intrinsic prelude enums follow every user
                                                            // definition and are not emitted when the program does not use them.
        assert_eq!(
            m.generic_enums()
                .iter()
                .map(|d| d.name.as_str())
                .collect::<Vec<_>>(),
            vec!["Opt", "Option", "Result"]
        );
        assert!(m.generic_enum_emitted(0));
        assert!(!m.generic_enum_emitted(1) && !m.generic_enum_emitted(2));
        assert_eq!(
            m.generic_funcs()
                .iter()
                .map(|d| d.name.as_str())
                .collect::<Vec<_>>(),
            vec!["id"]
        );
    }

    #[test]
    fn resolved_model_exports_frozen_concrete_instance_universe() {
        // Resolved-model export + scoped-identity invariant: `Ty::Instance(i)` ↔ `instances[i]`; the
        // universe holds only CLOSED concrete instances (nested open apps canonicalize on substitution).
        let m = model_of(
            "record Box<T> { v: T }\nrecord Pair<A, B> { a: A, b: B }\n\
             fn f(p: Pair<Int, Box<Bool>>) {}\nfn main() {}\n",
        );
        // Pair<Int, Box<Bool>> and Box<Bool> are both interned (closed).
        assert_eq!(m.instances().len(), 2);
        for inst in m.instances() {
            for &arg in &inst.args {
                assert!(
                    !arg.is_symbolic(),
                    "the concrete universe must never hold open/body-scoped args; found {arg:?}"
                );
            }
        }
        // There is an instance whose args are [Int, Instance(Box<Bool>)].
        let has_pair = m.instances().iter().any(|i| {
            matches!(i.base, GenericBase::Record(_))
                && i.args.len() == 2
                && i.args[0] == Ty::Int
                && matches!(i.args[1], Ty::Instance(_))
        });
        assert!(has_pair, "Pair<Int, Box<Bool>> instance must be exported");
    }

    #[test]
    fn resolved_model_records_generic_call_resolution() {
        // Resolved-model export: a generic call records its resolved (function, concrete type args) so
        // lowering never re-infers. Both an inferred call and a turbofish call resolve to concrete `Int`.
        let m = model_of(
            "fn id<T>(x: T) -> T { return x }\n\
             fn main() { let a = id(3); let b = id::<Int>(7); }\n",
        );
        let resolutions: Vec<&GenericCallResolution> = m.generic_calls.values().collect();
        assert_eq!(resolutions.len(), 2, "two generic call sites resolved");
        let id_fid = GenericFuncId(0);
        for r in resolutions {
            assert_eq!(r.func, id_fid);
            assert_eq!(r.type_args, vec![Ty::Int]);
        }
        assert_eq!(m.generic_func(id_fid).name, "id");
    }

    #[test]
    fn open_applications_never_enter_the_concrete_universe() {
        // Scoped-identity invariant, observable through the export: an open application (`Box<T>`) in a generic
        // function body is body-scoped (`Ty::OpenApp`) and is NEVER interned as a concrete instance; with
        // no concrete instantiation present the frozen universe stays empty.
        let m = model_of(
            "record Box<T> { v: T }\n\
             fn wrap<T>(x: Box<T>) -> Box<T> { return x }\nfn main() {}\n",
        );
        assert!(
            m.instances().is_empty(),
            "an open application alone must not create a concrete instance; got {:?}",
            m.instances()
        );
    }

    // ---- Concrete-universe closedness: the universe holds ONLY closed args (symbolic construction stays symbolic) ----
    /// Asserts no concrete instance in the model carries a symbolic (`Param`/`OpenApp`) argument.
    fn assert_no_symbolic_instances(m: &SemanticModel) {
        for inst in m.instances() {
            for &a in &inst.args {
                assert!(
                    !a.is_symbolic(),
                    "concrete instance universe must never hold a symbolic argument; found {a:?} in {inst:?}"
                );
            }
        }
    }

    #[test]
    fn symbolic_construction_in_generic_body_stays_symbolic() {
        // A generic construction `Box::<T>{..}` inside a generic body is a SYMBOLIC application (`Box<T>`),
        // not a concrete instance — it is routed to the open-application representation and never interned
        // into the frozen concrete universe. (This is also why the body type-checks against the `Box<T>`
        // return type rather than reporting an open-vs-instance mismatch.)
        let m = model_of(
            "record Box<T> { value: T }\n\
             fn make<T>(value: T) -> Box<T> { return Box::<T>{ value: value } }\nfn main() {}\n",
        );
        assert!(
            m.instances().is_empty(),
            "a symbolic construction must not create a concrete instance; got {:?}",
            m.instances()
        );
        assert_no_symbolic_instances(&m);
    }

    #[test]
    fn symbolic_and_concrete_construction_separated() {
        // The same base built symbolically in a generic body AND concretely in `main` keeps the universes
        // separate: only the concrete `Box<Int>` is interned; the symbolic `Box<T>` is not.
        let m = model_of(
            "record Box<T> { value: T }\n\
             fn make<T>(value: T) -> Box<T> { return Box::<T>{ value: value } }\n\
             fn main() { let c = Box { value: 1 } }\n",
        );
        assert_eq!(
            m.instances().len(),
            1,
            "only the concrete Box<Int> is interned"
        );
        assert_eq!(m.instances()[0].args, vec![Ty::Int]);
        assert_no_symbolic_instances(&m);
    }

    #[test]
    fn symbolic_local_annotation_in_generic_body_stays_symbolic() {
        // A local annotation `Box<T>` inside a generic body resolves to a symbolic application, not a
        // concrete instance.
        let m = model_of(
            "record Box<T> { value: T }\n\
             fn id<T>(x: Box<T>) -> Box<T> { let y: Box<T> = x\n return y }\nfn main() {}\n",
        );
        assert!(m.instances().is_empty(), "got {:?}", m.instances());
        assert_no_symbolic_instances(&m);
    }

    #[test]
    fn nested_symbolic_application_stays_symbolic() {
        // A nested symbolic application (`Box<T>` inside `Pair<T, Box<T>>`) inside a generic body must stay
        // symbolic at every level — neither the outer `Pair<..>` nor the inner `Box<T>` enters the concrete
        // universe.
        let m = model_of(
            "record Box<T> { value: T }\nrecord Pair<A, B> { a: A, b: B }\n\
             fn f<T>(x: Pair<T, Box<T>>) -> Pair<T, Box<T>> { return x }\nfn main() {}\n",
        );
        assert!(m.instances().is_empty(), "got {:?}", m.instances());
        assert_no_symbolic_instances(&m);
    }

    #[test]
    fn symbolic_identities_do_not_collide_across_generic_functions() {
        // Two generic functions each construct `Box<T>` with their own `T`; neither becomes a concrete
        // instance, and the concrete universe stays empty.
        let m = model_of(
            "record Box<T> { value: T }\n\
             fn a<T>(v: T) -> Box<T> { return Box::<T>{ value: v } }\n\
             fn b<U>(v: U) -> Box<U> { return Box::<U>{ value: v } }\nfn main() {}\n",
        );
        assert!(m.instances().is_empty(), "got {:?}", m.instances());
        assert_no_symbolic_instances(&m);
    }

    // ---- Resolved model: open applications are exported per owning declaration (stable, self-contained) ----
    #[test]
    fn open_application_arena_is_exported_per_generic_function() {
        // Two generic functions each have an open application `Box<T>` / `Box<U>` at local arena index 0.
        // The former implementation cleared and reused a single transient arena between bodies and did not
        // export it, so a `Ty::OpenApp(0)` recorded for one function was meaningless after the next. Now
        // each function's open-application table is retained ON its definition and exported, so index 0 is
        // resolved against the owning function — the two do not collide and both survive in the model.
        let m = model_of(
            "record Box<T> { value: T }\n\
             fn a<T>(x: Box<T>) -> Box<T> { return x }\n\
             fn b<U>(y: Box<U>) -> Box<U> { return y }\nfn main() {}\n",
        );
        let funcs = m.generic_funcs();
        assert_eq!(funcs.len(), 2);
        // Each function retained its own open-application entry at index 0 (not lost, not shared).
        for (i, f) in funcs.iter().enumerate() {
            assert_eq!(
                f.open_apps.len(),
                1,
                "generic function #{i} must export its open-application table"
            );
            assert!(matches!(f.open_apps[0].base, GenericBase::Record(_)));
            assert_eq!(f.open_apps[0].args.len(), 1, "Box<_> has one open argument");
            assert!(
                matches!(f.open_apps[0].args[0], Ty::Param(0)),
                "the open argument is the owning function's own parameter"
            );
        }
        // The exported `Ty::OpenApp(i)` identities used by the model resolve within an owning function's
        // table (index in bounds for the function that owns it). A concrete universe is not involved here.
        assert!(m.instances().is_empty());
    }

    // ---- Semantic instantiation depth (L4) enforced on inferred/substituted nesting ----
    #[test]
    fn instantiation_depth_limit_enforced_on_inferred_nesting() {
        // A `Box{ value: previous }` chain produces ever-deeper concrete instances purely by inference,
        // without any deeply-nested type syntax. The semantic depth (L4 = 32) is enforced at the concrete
        // creation point: a chain of depth 32 is accepted; depth 33 is rejected with a controlled error.
        fn chain(n: usize) -> String {
            let mut s = String::from(
                "record Box<T> { value: T }\nfn main() {\n  let v0 = Box { value: 1 }\n",
            );
            for i in 1..n {
                s.push_str(&format!("  let v{i} = Box {{ value: v{} }}\n", i - 1));
            }
            s.push_str("}\n");
            s
        }
        // Depth 32 (v0..v31): accepted at sema (no depth error).
        let (_, p32) = pura_parser::parse_source("t.pr", chain(32));
        let ids32 = analyze_for_test(&p32.program, crate::generics::GenericsLimits::DEFAULT)
            .diagnostics
            .semantic_ids();
        assert!(
            !ids32.iter().any(|g| g == "semantic:E0031"),
            "depth 32 must be accepted; got {ids32:?}"
        );
        // Depth 33 (v0..v32): rejected with the controlled depth diagnostic.
        let (_, p33) = pura_parser::parse_source("t.pr", chain(33));
        let ids33 = analyze_for_test(&p33.program, crate::generics::GenericsLimits::DEFAULT)
            .diagnostics
            .semantic_ids();
        assert!(
            ids33.iter().any(|g| g == "semantic:E0031"),
            "depth 33 must be rejected by L4; got {ids33:?}"
        );
    }

    #[test]
    fn symbolic_instantiation_depth_limit_enforced_in_generic_body() {
        // The SYMBOLIC universe enforces the same depth limit (L4=32) as the concrete universe. A
        // `Box{ value: previous }` chain INSIDE a generic body (over the body's parameter `T`) produces
        // ever-deeper SYMBOLIC applications (`Box<T>`, `Box<Box<T>>`, …) by inference — depth 32 accepted,
        // depth 33 rejected — covering inferred symbolic nesting, not only explicit type syntax.
        fn body_chain(n: usize) -> String {
            let mut s = String::from(
                "record Box<T> { value: T }\nfn build<T>(value: T) {\n  let v0 = Box { value: value }\n",
            );
            for i in 1..n {
                s.push_str(&format!("  let v{i} = Box {{ value: v{} }}\n", i - 1));
            }
            s.push_str("}\nfn main() {}\n");
            s
        }
        let ids = |n: usize| -> Vec<String> {
            let (_, p) = pura_parser::parse_source("t.pr", body_chain(n));
            analyze_for_test(&p.program, crate::generics::GenericsLimits::DEFAULT)
                .diagnostics
                .semantic_ids()
        };
        assert!(
            !ids(32).iter().any(|g| g == "semantic:E0031"),
            "symbolic depth 32 must be accepted"
        );
        assert!(
            ids(33).iter().any(|g| g == "semantic:E0031"),
            "symbolic depth 33 must be rejected by L4"
        );
    }

    #[test]
    fn concrete_construction_in_a_generic_body_is_canonical() {
        // A fully-concrete construction inside a generic body (`Box{ value: 1 }`) is canonically a CONCRETE
        // instance (`Box<Int>`), not a body-scoped symbolic application — it is interned in the concrete
        // universe even though it occurs in a generic context.
        let m = model_of(
            "record Box<T> { value: T }\n\
             fn f<T>(x: T) { let c = Box { value: 1 } }\nfn main() {}\n",
        );
        assert_eq!(m.instances().len(), 1, "the concrete Box<Int> is interned");
        assert_eq!(m.instances()[0].args, vec![Ty::Int]);
        assert_no_symbolic_instances(&m);
    }

    #[test]
    fn enum_constructor_charge_accounts_for_empty_payload_variants() {
        // A generic enum constructor's L8 charge accounts for the number of variants (declaration
        // traversal + clone + variant lookup), including PAYLOAD-FREE variants. An enum with 2N empty
        // variants charges roughly twice an enum with N — payload-free variants are not free.
        fn program(k: usize) -> String {
            let variants = std::iter::once("Some(T)".to_string())
                .chain((0..k).map(|i| format!("E{i}")))
                .collect::<Vec<_>>()
                .join(", ");
            format!("enum Opt<T> {{ {variants} }}\nfn main() {{ let o = Opt::Some(3) }}\n")
        }
        let work = |k: usize| -> u64 {
            let (_, p) = pura_parser::parse_source("t.pr", program(k));
            assert!(!p.diagnostics.has_errors());
            analyze_for_test(&p.program, crate::generics::GenericsLimits::DEFAULT).infer_work
        };
        let (w_n, w_2n) = (work(50), work(100));
        assert!(
            w_n > 0 && w_2n > 0,
            "empty-payload variants must be charged"
        );
        assert!(
            w_2n >= w_n + 40,
            "doubling the empty variants must increase the charge by ~the variant count: {w_n} -> {w_2n}"
        );
    }

    #[test]
    fn generic_call_charge_is_signature_only_not_body_metadata() {
        // The per-call L8 charge is the precomputed SIGNATURE cost, independent of the (exported) body
        // open-application arena. Demonstrated in two parts.
        //
        // Part 1 — arena genuinely differs, signature cost does not. Two generic functions with the SAME
        // signature `(L0<T>) -> T`: `big` walks a nested generic-record chain (`x.n.n…v`), interning a
        // DISTINCT open application per step (L0<T>, L1<T>, …), while `small` does not. The arena sizes must
        // differ, yet the precomputed signature cost (the per-call charge basis) must be EQUAL.
        fn chain_defs(k: usize) -> String {
            let mut s = String::new();
            for i in 0..k - 1 {
                s.push_str(&format!("record L{i}<T> {{ n: L{}<T>, v: T }}\n", i + 1));
            }
            s.push_str(&format!("record L{}<T> {{ v: T }}\n", k - 1));
            s
        }
        let k = 12;
        let access = ".n".repeat(k - 1);
        let big = format!(
            "{}fn f<T>(x: L0<T>) -> T {{ return x{access}.v }}\nfn main() {{}}\n",
            chain_defs(k)
        );
        let small = format!(
            "{}fn f<T>(x: L0<T>) -> T {{ return x.v }}\nfn main() {{}}\n",
            chain_defs(k)
        );
        let run = |src: &str| {
            let (_, p) = pura_parser::parse_source("t.pr", src);
            assert!(!p.diagnostics.has_errors(), "parse");
            let r = analyze_for_test(&p.program, crate::generics::GenericsLimits::DEFAULT);
            assert!(
                !r.diagnostics.has_errors(),
                "unexpected semantic errors: {:?}",
                r.diagnostics.semantic_ids()
            );
            r
        };
        let (rb, rs) = (run(&big), run(&small));
        assert!(
            rb.generic_func_arena_sizes[0] > rs.generic_func_arena_sizes[0] + 5,
            "the big body must intern distinctly more open applications: big={}, small={}",
            rb.generic_func_arena_sizes[0],
            rs.generic_func_arena_sizes[0]
        );
        assert_eq!(
            rb.generic_func_costs[0], rs.generic_func_costs[0],
            "equal signatures must have equal (signature-only) precomputed cost"
        );

        // Part 2 — a semantically VALID turbofish call. Two functions with equivalent signatures `(T) -> T`,
        // each called with explicit type arguments, charge the SAME per-call amount with no unexpected
        // diagnostics (a failing call would not be valid evidence).
        let base_src =
            "fn p<T>(x: T) -> T { return x }\nfn q<T>(x: T) -> T { return x }\nfn main() {}\n";
        let base = {
            let (_, p) = pura_parser::parse_source("t.pr", base_src);
            analyze_for_test(&p.program, crate::generics::GenericsLimits::DEFAULT).infer_work
        };
        let call_work = |callee: &str| -> u64 {
            let src = format!(
                "fn p<T>(x: T) -> T {{ return x }}\nfn q<T>(x: T) -> T {{ return x }}\n\
                 fn main() {{ let a = {callee}::<Int>(1) }}\n"
            );
            let (_, p) = pura_parser::parse_source("t.pr", src);
            let r = analyze_for_test(&p.program, crate::generics::GenericsLimits::DEFAULT);
            assert!(
                !r.diagnostics.has_errors(),
                "a valid turbofish call must not error: {:?}",
                r.diagnostics.semantic_ids()
            );
            r.infer_work
        };
        let (dp, dq) = (call_work("p") - base, call_work("q") - base);
        assert!(dp > 0, "a generic call must charge L8");
        assert_eq!(
            dp, dq,
            "equivalent signatures → equal per-call charge: p={dp}, q={dq}"
        );
    }

    #[test]
    fn l5_charges_each_typeexpr_node_exactly_once() {
        // Exact retained-node accounting: each `FieldTy` node is charged once (no recursive double
        // charging of nested applications, and standalone leaves are counted). Programs use only generic
        // record declarations + an empty `main` (no bodies ⇒ no generated open applications), so the total
        // is exactly the declaration node count.
        let nodes = |src: &str| -> u64 {
            let (_, p) = pura_parser::parse_source("t.pr", src);
            let r = analyze_for_test(&p.program, crate::generics::GenericsLimits::DEFAULT);
            assert!(
                !r.diagnostics.has_errors(),
                "{:?}",
                r.diagnostics.semantic_ids()
            );
            r.type_expr_nodes
        };
        // Standalone leaf: `v: T` is one `Param` node.
        assert_eq!(nodes("record Box<T> { v: T }\nfn main() {}"), 1);
        // Nested explicit application: Box.v(1) + P.x(1) + P.y(1) + Deep.d(`P<T, Box<T>>` =
        // App(P,[Param, App(Box,[Param])]) = 4) = 7. The buggy subtree+recursive charge would give 9;
        // exactly 7 proves no double counting.
        assert_eq!(
            nodes(
                "record Box<T> { v: T }\nrecord P<A, B> { x: A, y: B }\n\
                 record Deep<T> { d: P<T, Box<T>> }\nfn main() {}"
            ),
            7
        );
        // Generated applications are counted on the same aggregate: Box.v(1) + f signature
        // (`Box<T>`=2 + ret `T`=1 = 3) + the generated body open application `Box<T>` (node + 1 arg = 2) = 6.
        assert_eq!(
            nodes("record Box<T> { v: T }\nfn f<T>(x: Box<T>) -> T { return x.v }\nfn main() {}"),
            6
        );
    }

    #[test]
    fn l5_aggregate_budget_spans_declarations_and_generated_nodes() {
        // L5 is an AGGREGATE retained-node budget: many individually-valid generic declarations, each well
        // under the limit, must together be rejected once their combined explicit TypeExpr nodes exceed the
        // budget. With a tiny injected L5 cap, a batch of valid open-application declarations fails closed.
        fn decls(n: usize) -> String {
            let mut s = String::from("record Box<T> { v: T }\n");
            for i in 0..n {
                // Each `Wrap_i<T>` holds an explicit open application `Box<T>` (a few TypeExpr nodes each).
                s.push_str(&format!("record Wrap{i}<T> {{ inner: Box<T>, v: T }}\n"));
            }
            s.push_str("fn main() {}\n");
            s
        }
        let want = format!("semantic:{}", codes::GENERICS_SEMA_PENDING);
        // Under the default budget the batch is accepted (each + all are small).
        let (_, p_ok) = pura_parser::parse_source("t.pr", decls(10));
        assert!(
            !analyze_for_test(&p_ok.program, crate::generics::GenericsLimits::DEFAULT)
                .diagnostics
                .has_errors()
        );
        // Under a tiny aggregate node budget, the COMBINED declarations exceed it and fail closed, even
        // though each individual declaration is well-formed and small.
        let mut tiny = crate::generics::GenericsLimits::DEFAULT;
        tiny.max_type_expr_nodes = 8;
        let (_, p) = pura_parser::parse_source("t.pr", decls(10));
        let ids = analyze_for_test(&p.program, tiny)
            .diagnostics
            .semantic_ids();
        assert!(
            ids.iter().any(|g| g == &want),
            "the aggregate L5 budget must reject many individually-valid declarations together; got {ids:?}"
        );
    }

    #[test]
    fn occurs_check_fails_closed_when_materialization_exhausts_budget() {
        // If component materialization (generic-instance substitution) exhausts the L7 budget, the
        // occurs-check must fail CLOSED (reject), never silently accept a type as finite. A finite shared-DAG
        // generic program under a tiny L7 budget is rejected with a controlled diagnostic, not accepted.
        let mut src = String::from("record L0<T> { a: T }\n");
        for i in 1..=12 {
            src.push_str(&format!(
                "record L{i}<T> {{ x: L{p}<T>, y: L{p}<T> }}\n",
                p = i - 1
            ));
        }
        src.push_str("fn f(z: L12<Int>) {}\nfn main() {}\n");
        let (_, p) = pura_parser::parse_source("t.pr", &src);
        assert!(!p.diagnostics.has_errors());
        // Full budget: accepted (finite).
        assert!(
            !analyze_for_test(&p.program, crate::generics::GenericsLimits::DEFAULT)
                .diagnostics
                .has_errors()
        );
        // Tiny L7: materialization/traversal exhausts and the analysis fails closed (rejected), never
        // establishing a finiteness proof.
        let mut tiny = crate::generics::GenericsLimits::DEFAULT;
        tiny.max_substitution_work = 4;
        let run = analyze_for_test(&p.program, tiny);
        assert!(
            run.diagnostics.has_errors(),
            "an exhausted occurs-check must reject, not accept"
        );
        assert!(
            run.subst_work <= tiny.max_substitution_work + 20,
            "work must stop near the cap (fail-closed), not run unbounded; subst_work={}",
            run.subst_work
        );
    }

    #[test]
    fn occurs_check_meters_non_generic_record_component_edges() {
        // L7: the occurs-check charges per component EDGE, so a wide non-generic record whose fields are all
        // traversed (via a generic instance root) is metered proportionally to its field count — a node with
        // 2N fields charges more L7 than one with N (the materialization of non-generic components does no
        // substitution, so a per-node-only charge would miss these edges).
        fn program(fields: usize) -> String {
            let fs = (0..fields)
                .map(|i| format!("f{i}: Int"))
                .collect::<Vec<_>>()
                .join(", ");
            // A generic instance root (`W<Int>`) whose only field is the wide non-generic record `R`.
            format!("record R {{ {fs} }}\nrecord W<T> {{ r: R, t: T }}\nfn f(x: W<Int>) {{}}\nfn main() {{}}\n")
        }
        let subst = |fields: usize| -> u64 {
            let (_, p) = pura_parser::parse_source("t.pr", program(fields));
            assert!(!p.diagnostics.has_errors());
            analyze_for_test(&p.program, crate::generics::GenericsLimits::DEFAULT).subst_work
        };
        let (s_n, s_2n) = (subst(100), subst(200));
        assert!(
            s_2n > s_n,
            "a record with twice the fields must charge more occurs-check work: {s_n} -> {s_2n}"
        );
    }

    // ---- Audit: generic-record field mutation (value semantics / nested mutation at sema level) ----
    #[test]
    fn generic_record_field_mutation_type_checks() {
        // A field assignment on a concrete generic instance is checked against the SUBSTITUTED field type.
        // (This audits the semantic path; runtime copy-on-write is covered by the runtime fixtures.)
        ok("record Pair<A, B> { a: A, b: B }\n\
            fn f() { var p = Pair { a: 1, b: true }\n p.a = 5 }\nfn main() {}");
    }

    #[test]
    fn generic_record_field_mutation_wrong_type_rejected() {
        // Field-assignment mismatch on a generic instance is the field-assignment code (ASSIGN_TYPE),
        // checked against the substituted field type `a : Int`.
        err_has(
            "record Pair<A, B> { a: A, b: B }\n\
             fn f() { var p = Pair { a: 1, b: true }\n p.a = true }\nfn main() {}",
            codes::ASSIGN_TYPE,
        );
    }

    #[test]
    fn generic_record_nested_field_mutation_type_checks() {
        // Nested mutation through a generic instance whose field is another generic instance: the inner
        // substituted field type (`Box<Int>.v : Int`) is enforced on the write path. `Wrap` uses turbofish
        // because its type argument cannot be inferred through the open-application field `Box<T>` (see
        // `generic_record_literal_inference_through_open_app_is_fail_closed`).
        ok("record Box<T> { v: T }\nrecord Wrap<T> { inner: Box<T> }\n\
            fn f() { var w = Wrap::<Int> { inner: Box { v: 7 } }\n w.inner.v = 9 }\nfn main() {}");
    }

    #[test]
    fn generic_record_nested_field_mutation_wrong_type_rejected() {
        err_has(
            "record Box<T> { v: T }\nrecord Wrap<T> { inner: Box<T> }\n\
             fn f() { var w = Wrap::<Int> { inner: Box { v: 7 } }\n w.inner.v = true }\nfn main() {}",
            codes::ASSIGN_TYPE,
        );
    }

    #[test]
    fn generic_record_literal_inference_through_open_app_infers_the_nested_parameter() {
        // Local structural inference: a type argument that appears only inside an open-application field
        // (`Wrap<T> { inner: Box<T> }`) is inferred from the field value's type (`Box<Int>` gives `T = Int`). This
        // replaces the earlier fail-closed rejection of the same literal, now that the nested position is matched.
        ok(
            "record Box<T> { v: T }\nrecord Wrap<T> { inner: Box<T> }\n\
            fn f() { var w = Wrap { inner: Box { v: 7 } }\n let n: Int = w.inner.v }\nfn main() {}",
        );
        // The inferred instance is the concrete one: a use at another type is a mismatch.
        err_has(
            "record Box<T> { v: T }\nrecord Wrap<T> { inner: Box<T> }\n\
             fn f() { var w = Wrap { inner: Box { v: 7 } }\n let b: Bool = w.inner.v }\nfn main() {}",
            codes::ANNOTATION_MISMATCH,
        );
        // Two nested positions that disagree are a conflict, not a silent choice.
        err_has(
            "record Box<T> { v: T }\nrecord Two<T> { a: Box<T>, b: Box<T> }\n\
             fn f() { var w = Two { a: Box { v: 7 }, b: Box { v: true } } }\nfn main() {}",
            codes::GENERICS_SEMA_PENDING,
        );
        // Inside a generic body the nested position binds the body's own parameter (an open application, never a
        // concrete instance).
        ok("record Box<T> { v: T }\nrecord Wrap<T> { inner: Box<T> }\n\
            fn f<U>(b: Box<U>) -> Wrap<U> { return Wrap { inner: b } }\nfn main() {}");
    }

    // ---- Audit: all-primitive / Unit generic call is consistent at sema --------------------------------
    #[test]
    fn unit_generic_call_is_accepted_at_sema() {
        // After the ratified `Unit` is Equatable: a generic `eq<T: Equatable>` instantiated at `Unit`
        // type-checks (consistent with direct and composite `Unit` equality). This audits the semantic
        // path only.
        ok(
            "fn u() {}\nfn eq<T: Equatable>(a: T, b: T) -> Bool { return a == b }\n\
            fn main() { let r = eq::<Unit>(u(), u()) }",
        );
    }

    #[test]
    fn all_primitive_generic_call_is_accepted_at_sema() {
        ok(
            "fn eq<T: Equatable>(a: T, b: T) -> Bool { return a == b }\n\
            fn main() { let r = eq::<Int>(1, 2)\n let s = eq::<Bool>(true, false) }",
        );
    }

    // ---- Audit: late-discovered recursive instances (interned only at a use site) ----
    #[test]
    fn open_self_referential_generic_uninstantiated_is_rejected() {
        // Replaces a former test that asserted acceptance. The composite-definition graph must be acyclic
        // whether or not a definition is instantiated, which is also what bytecode verification
        // enforces; accepting the declaration here let the program fail only at verification. Exactly one
        // E0024, at the declaration.
        assert_eq!(
            ids("record Chain<T> { head: T, tail: Chain<T> }\nfn main() {}"),
            vec!["semantic:E0024".to_string()]
        );
        // The same declaration named after a prelude collection also shadows it (A5).
        assert_eq!(
            ids("record List<T> { head: T, tail: List<T> }\nfn main() {}"),
            vec!["semantic:E0041".to_string(), "semantic:E0024".to_string()]
        );
    }

    #[test]
    fn cyclic_generic_definitions_are_rejected_at_declaration() {
        // Each program is cyclic in the definition graph (bases nested in type arguments count) and is
        // never instantiated; each yields exactly one E0024.
        for src in [
            // generic enum referring to itself
            "enum Tree<T> { Leaf(T), Node(Tree<T>) }\nfn main() {}",
            // mutual generic records
            "record P<T> { q: Q<T> }\nrecord Q<T> { p: P<T> }\nfn main() {}",
            // indirect, through another generic's argument
            "record Box<T> { v: T }\nrecord W<T> { b: Box<W<T>> }\nfn main() {}",
            // generic record and generic enum in one cycle
            "record R<T> { e: E<T> }\nenum E<T> { None, Some(R<T>) }\nfn main() {}",
            // a non-generic record through a generic instance
            "record Box<T> { v: T }\nrecord Node { b: Box<Node> }\nfn main() {}",
            // a phantom argument still names the base (the same rule as bytecode verification)
            "record Tag<T> { x: Int }\nrecord N { t: Tag<N> }\nfn main() {}",
        ] {
            assert_eq!(ids(src), vec!["semantic:E0024".to_string()], "{src}");
        }
    }

    #[test]
    fn acyclic_generic_definitions_stay_accepted() {
        // Forward references, nested applications, repeated dependencies and shared definition DAGs are
        // acyclic; a recursive generic *function* is a call graph, not a type-definition cycle.
        ok("record B { a: A<Int> }\nrecord A<T> { v: T }\nfn main() {}");
        ok("record Pair<A, B> { a: A, b: B }\nrecord H { p: Pair<Pair<Int, Int>, Pair<Int, Int>> }\nfn main() {}");
        ok("record A<T> { v: T }\nrecord B<T> { x: A<T>, y: A<T> }\nrecord C<T> { b: B<T>, a: A<T> }\n\
            record D { c: C<A<Int>> }\nfn main() {}");
        ok("enum Opt<T> { None, Some(T) }\nrecord Box<T> { v: Opt<T> }\nfn main() {}");
        ok("fn f<T>(x: T, n: Int) -> Int {\n if n == 0 { return 0 }\n return f::<T>(x, n - 1)\n}\nfn main() {}");
    }

    #[test]
    fn open_self_referential_generic_rejected_once_instantiated_late() {
        // The SAME declaration becomes an infinite concrete type the moment it is instantiated — here only
        // at a use site inside a function signature (`List<Int>`). The late occurs-check sweep (after body
        // analysis) rejects it at the semantic level.
        err_has(
            "record List<T> { head: T, tail: List<T> }\nfn f(l: List<Int>) {}\nfn main() {}",
            codes::RECURSIVE_RECORD,
        );
    }

    // ---- Audit: nested generic-enum match exhaustiveness ----
    #[test]
    fn nested_generic_enum_match_exhaustive_ok() {
        ok("enum Opt<T> { None, Some(T) }\n\
            fn f(o: Opt<Opt<Int>>) -> Int { return match o { None => 0, Some(None) => 1, Some(Some(n)) => n } }\n\
            fn main() {}");
    }

    #[test]
    fn nested_generic_enum_match_non_exhaustive_rejected() {
        // Omitting the `Some(Some(_))` case leaves the nested generic enum signature uncovered — fail-closed.
        err_has(
            "enum Opt<T> { None, Some(T) }\n\
             fn f(o: Opt<Opt<Int>>) -> Int { return match o { None => 0, Some(None) => 1 } }\n\
             fn main() {}",
            codes::MATCH_NOT_EXHAUSTIVE,
        );
    }

    #[test]
    fn inference_work_fails_closed_when_l8_budget_is_exhausted() {
        // Resource safety: a tiny injected L8 budget makes generic-call inference fail **closed** with a
        // controlled diagnostic (the complete operation is charged up front, before the inference runs).
        let src = "fn id<T>(x: T) -> T { return x }\nfn main() { let a = id(3); }\n";
        let (_, parsed) = pura_parser::parse_source("t.pr", src);
        assert!(!parsed.diagnostics.has_errors());
        let mut limits = crate::generics::GenericsLimits::DEFAULT;
        limits.max_inference_work = 1; // a single call's cost (2) exceeds this
        let run = analyze_for_test(&parsed.program, limits);
        let ids = run.diagnostics.semantic_ids();
        let want = format!("semantic:{}", codes::GENERICS_SEMA_PENDING);
        assert!(
            ids.iter().any(|g| g == &want),
            "L8 exhaustion must fail closed with a controlled diagnostic; got {ids:?}"
        );
    }

    #[test]
    fn inference_work_is_charged_for_generic_construction_too() {
        // Resource safety: L8 is charged for generic record-literal AND enum-constructor inference, not
        // only for generic function calls (those are alternative inference paths). A tiny budget makes a
        // generic construction fail closed, same as a call.
        let rec =
            "record Pair<A, B> { a: A, b: B }\nfn main() { let p = Pair { a: 1, b: true } }\n";
        let (_, pr) = pura_parser::parse_source("t.pr", rec);
        assert!(!pr.diagnostics.has_errors());
        let ok_run = analyze_for_test(&pr.program, crate::generics::GenericsLimits::DEFAULT);
        assert!(
            !ok_run.diagnostics.has_errors(),
            "{:?}",
            ok_run.diagnostics.semantic_ids()
        );
        assert!(
            ok_run.infer_work >= 2,
            "construction inference must charge L8"
        );
        let want = format!("semantic:{}", codes::GENERICS_SEMA_PENDING);
        let mut tiny = crate::generics::GenericsLimits::DEFAULT;
        tiny.max_inference_work = 1;
        let rec_fc = analyze_for_test(&pr.program, tiny);
        assert!(
            rec_fc.diagnostics.semantic_ids().iter().any(|g| g == &want),
            "record-literal inference must fail closed under a tiny L8 budget"
        );
        let enm = "enum Opt<T> { None, Some(T) }\nfn main() { let o = Opt::Some(3) }\n";
        let (_, pe) = pura_parser::parse_source("t.pr", enm);
        assert!(!pe.diagnostics.has_errors());
        let mut tiny2 = crate::generics::GenericsLimits::DEFAULT;
        tiny2.max_inference_work = 1;
        let enm_fc = analyze_for_test(&pe.program, tiny2);
        assert!(
            enm_fc.diagnostics.semantic_ids().iter().any(|g| g == &want),
            "enum-constructor inference must fail closed under a tiny L8 budget"
        );
    }

    #[test]
    fn inference_work_scales_linearly_with_field_count() {
        // The L8 charge must have a demonstrable relation to the real work. Record-literal construction is
        // now linear in the field count (value lookups are indexed; no repeated linear scan and no
        // quadratic duplicate-field pass). Doubling the field count must roughly double the charged work —
        // a quadratic relation would roughly quadruple it. Deterministic (no wall-clock).
        fn program(k: usize) -> String {
            // A GENERIC record (so construction runs the generic record-literal inference path that charges
            // L8): field f0 is the type parameter, the rest are Int.
            let fields = std::iter::once("f0: T".to_string())
                .chain((1..k).map(|i| format!("f{i}: Int")))
                .collect::<Vec<_>>()
                .join(", ");
            let inits = (0..k)
                .map(|i| format!("f{i}: {i}"))
                .collect::<Vec<_>>()
                .join(", ");
            format!("record R<T> {{ {fields} }}\nfn main() {{ let r = R {{ {inits} }} }}\n")
        }
        // Measure the charged inference work for K and 2K fields.
        let work = |k: usize| -> u64 {
            let (_, p) = pura_parser::parse_source("t.pr", program(k));
            assert!(!p.diagnostics.has_errors());
            let run = analyze_for_test(&p.program, crate::generics::GenericsLimits::DEFAULT);
            run.infer_work
        };
        let (w_k, w_2k) = (work(20), work(40));
        assert!(w_k > 0 && w_2k > 0, "inference work must be charged");
        assert!(
            w_2k <= 3 * w_k,
            "charged work must scale ~linearly with field count (quadratic would be ~4x): \
             work(20)={w_k}, work(40)={w_2k}"
        );
    }

    #[test]
    fn type_params_per_decl_limit_integration() {
        // L1 (positive + negative, integration): exactly the limit (16) of type parameters on one
        // declaration is accepted; the limit + 1 (17) is rejected through the analyzer.
        let ps16 = (0..16)
            .map(|i| format!("P{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        ok(&format!("record R<{ps16}> {{ x: Int }}\nfn main() {{}}"));
        let ps17 = (0..17)
            .map(|i| format!("P{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        err_has(
            &format!("record R<{ps17}> {{ x: Int }}\nfn main() {{}}"),
            codes::GENERICS_SEMA_PENDING,
        );
    }

    /// `(code, message)` of every semantic diagnostic for `src` under the default generics limits.
    fn diags_of(src: &str) -> Vec<(&'static str, String)> {
        let (_, parsed) = pura_parser::parse_source("t.pr", src);
        assert!(!parsed.diagnostics.has_errors(), "{src}");
        analyze_for_test(&parsed.program, crate::generics::GenericsLimits::DEFAULT)
            .diagnostics
            .items()
            .iter()
            .map(|d| (d.code, d.message.clone()))
            .collect()
    }

    #[test]
    fn type_arguments_on_an_unknown_name_report_the_unknown_name() {
        // Type arguments on a name that does not exist are reported as the unknown name (record literal,
        // enum constructor, call), never as "not generic", which would describe an existing type.
        let says_not_generic =
            |d: &[(&str, String)]| d.iter().any(|(_, m)| m.contains("is not generic"));
        let rec = diags_of("fn main() { let s = Nope::<Int> { v: 1 } }");
        assert!(
            rec.iter().any(
                |(c, m)| *c == codes::RECORD_SHAPE && m.contains("`Nope` is not a record type")
            ),
            "{rec:?}"
        );
        assert!(!says_not_generic(&rec), "{rec:?}");
        let enm = diags_of("fn main() { let s = Nope::<Int>::V(1) }");
        assert!(
            enm.iter()
                .any(|(c, m)| *c == codes::ENUM_SHAPE && m.contains("`Nope` is not an enum type")),
            "{enm:?}"
        );
        assert!(!says_not_generic(&enm), "{enm:?}");
        let call = diags_of("fn main() { let x = nope::<Int>(1) }");
        assert!(
            call.iter().any(|(c, _)| *c == codes::NOT_CALLABLE),
            "{call:?}"
        );
        assert!(!says_not_generic(&call), "{call:?}");
        // Type arguments on an existing non-generic record, enum, function or native keep that diagnostic.
        for src in [
            "record R { v: Int }\nfn main() { let s = R::<Int> { v: 1 } }",
            "enum E { A(Int) }\nfn main() { let s = E::<Int>::A(1) }",
            "fn f(x: Int) -> Int { return x }\nfn main() { let x = f::<Int>(1) }",
            "fn main() { print::<Int>(1) }",
        ] {
            let d = diags_of(src);
            assert!(
                d.iter().any(|(c, m)| *c == codes::GENERICS_SEMA_PENDING
                    && m.contains("is not generic and takes no type arguments")),
                "{src}: {d:?}"
            );
        }
    }

    /// A program that exercises every semantic generics budget: inferred and turbofish calls, a generic record
    /// literal and enum constructor, nested applications, a bound and capability derivation.
    const BUDGET_PROGRAM: &str = "record Box<T> { v: T }\nrecord Pair<A, B> { a: A, b: B }\n\
        enum Opt<T> { None, Some(T) }\n\
        fn id<T>(x: T) -> T { return x }\n\
        fn same<T: Equatable>(a: T, b: T) -> Bool { return a == b }\n\
        fn wrap<T>(x: T) -> Box<T> { return Box::<T> { v: x } }\n\
        fn main() {\n\
            let a = id(3)\n\
            let b = id::<Bool>(true)\n\
            let p = Pair { a: wrap(1), b: Opt::Some(wrap(true)) }\n\
            let e = same(Box { v: 1 }, Box { v: 2 })\n\
            print(e)\n\
        }\n";

    #[test]
    fn semantic_generics_budgets_are_exact_at_the_charged_amount() {
        // On the production analyzer (only the limits are configured): a limit equal to the work this program
        // actually charges is accepted with no diagnostic; one less is exactly one controlled E0031 naming that
        // limit. The defaults (2^20 work units, 65,536 nodes, 4,096 instances) are pinned separately.
        use crate::generics::GenericsLimits;
        let (_, parsed) = pura_parser::parse_source("t.pr", BUDGET_PROGRAM);
        assert!(!parsed.diagnostics.has_errors());
        let base = analyze_for_test(&parsed.program, GenericsLimits::DEFAULT);
        assert!(
            base.diagnostics.items().is_empty(),
            "{:?}",
            base.diagnostics.semantic_ids()
        );
        type SetLimit = fn(&mut GenericsLimits, u64);
        let cases: [(&str, u64, SetLimit, &str); 5] = [
            (
                "L3",
                base.instances as u64,
                |l, v| l.max_distinct_instantiations = u32::try_from(v).unwrap(),
                "too many distinct generic instantiations",
            ),
            (
                "L5",
                base.type_expr_nodes,
                |l, v| l.max_type_expr_nodes = u32::try_from(v).unwrap(),
                "generic type expressions exceed the node limit",
            ),
            (
                "L7",
                base.subst_work,
                |l, v| l.max_substitution_work = v,
                "generic finiteness analysis exceeded its work budget",
            ),
            (
                "L8",
                base.infer_work,
                |l, v| l.max_inference_work = v,
                "generic inference work limit exceeded",
            ),
            (
                "L9",
                base.caps_work,
                |l, v| l.max_capability_derivation_work = v,
                "capability-derivation work limit exceeded",
            ),
        ];
        for (name, charged, set, message) in cases {
            assert!(charged > 0, "{name}: the program must charge this budget");
            let mut at = GenericsLimits::DEFAULT;
            set(&mut at, charged);
            let run = analyze_for_test(&parsed.program, at);
            assert!(
                run.diagnostics.items().is_empty(),
                "{name} = {charged} (the charged amount) must be accepted: {:?}",
                run.diagnostics.semantic_ids()
            );
            let mut below = GenericsLimits::DEFAULT;
            set(&mut below, charged - 1);
            let run = analyze_for_test(&parsed.program, below);
            let hits: Vec<_> = run
                .diagnostics
                .items()
                .iter()
                .filter(|d| d.message.contains(message))
                .collect();
            assert_eq!(
                hits.len(),
                1,
                "{name} = {} must give exactly one `{message}` diagnostic: {:?}",
                charged - 1,
                run.diagnostics.items()
            );
            assert_eq!(hits[0].code, codes::GENERICS_SEMA_PENDING, "{name}");
        }
    }

    #[test]
    fn failed_inference_is_charged_and_its_interning_stays_bounded() {
        // A call whose inference fails (conflicting arguments for one type parameter) is charged to L8 before
        // it runs, and whatever it interns goes through the bounded interning path: the instance count it
        // reaches is enforced by L3 exactly like any other.
        use crate::generics::GenericsLimits;
        let prefix = "record Box<T> { v: T }\nfn two<T>(a: T, b: T) -> Box<T> { return Box::<T> { v: a } }\n";
        let good = format!("{prefix}fn main() {{ let x = two(1, 2) }}\n");
        // The failing call differs from the successful one only in its conflicting second argument, and no other
        // inference (no generic literal or constructor) is involved, so any extra charge is the failed call's.
        let bad = format!("{prefix}fn main() {{\n let x = two(1, 2)\n let y = two(1, true)\n}}\n");
        let run_of = |src: &str, limits| {
            let (_, p) = pura_parser::parse_source("t.pr", src);
            assert!(!p.diagnostics.has_errors());
            analyze_for_test(&p.program, limits)
        };
        let g = run_of(&good, GenericsLimits::DEFAULT);
        assert!(g.diagnostics.items().is_empty());
        let b = run_of(&bad, GenericsLimits::DEFAULT);
        assert!(
            b.diagnostics
                .items()
                .iter()
                .any(|d| d.message.contains("conflicting types for type parameter")),
            "{:?}",
            b.diagnostics.items()
        );
        // A generic call is charged its function's cost plus its argument count, before inference runs; the
        // failing call adds exactly that to the successful program's total.
        let call_cost = g.generic_func_costs[0] + 2;
        assert!(
            call_cost > 2 && g.infer_work >= call_cost,
            "{call_cost} / {}",
            g.infer_work
        );
        assert_eq!(
            b.infer_work,
            g.infer_work + call_cost,
            "the failing call must be charged its full cost before it runs"
        );
        // One unit below what the failing program charges: the L8 diagnostic, exactly once.
        let mut l8 = GenericsLimits::DEFAULT;
        l8.max_inference_work = b.infer_work - 1;
        let r = run_of(&bad, l8);
        let hits = r
            .diagnostics
            .items()
            .iter()
            .filter(|d| d.message.contains("generic inference work limit exceeded"))
            .count();
        assert_eq!(hits, 1, "{:?}", r.diagnostics.items());
        // The failed inference interns nothing speculatively: its conflicting parameter becomes the error type
        // and no instance is created from it, so the instance set is exactly the successful program's.
        assert_eq!(b.instances, g.instances);
        // Every instance still goes through the L3-checked interning path: with one less, the program is
        // rejected with the controlled L3 diagnostic (the first over-limit instance may be reported at more
        // than one resolution site), and with the exact count it is not.
        let mut l3 = GenericsLimits::DEFAULT;
        l3.max_distinct_instantiations = u32::try_from(b.instances).unwrap();
        assert!(!run_of(&bad, l3).diagnostics.items().iter().any(|d| d
            .message
            .contains("too many distinct generic instantiations")));
        l3.max_distinct_instantiations = u32::try_from(b.instances - 1).unwrap();
        let r = run_of(&bad, l3);
        assert!(r
            .diagnostics
            .items()
            .iter()
            .any(|d| d.code == codes::GENERICS_SEMA_PENDING
                && d.message
                    .contains("too many distinct generic instantiations")));
    }

    // ---- TypeExpr Inc-2: generic enum payloads that are open applications (cross-feature) ----
    #[test]
    fn open_application_enum_match_bind_and_field_access() {
        // Instantiate a generic enum with an open-application payload, match it, bind the payload
        // (`Box<Int>`), and access its field — the substituted payload type flows through match + field
        // access. (This audits the semantic path only.)
        ok("record Box<T> { v: T }\nenum Opt<T> { None, Some(Box<T>) }\n\
            fn unwrap(o: Opt<Int>) -> Int { return match o { None => 0, Some(b) => b.v } }\nfn main() {}");
    }

    #[test]
    fn open_application_enum_non_exhaustive_match_is_rejected() {
        // Omitting the `None` arm leaves the generic enum's signature uncovered — fail-closed.
        err_has(
            "record Box<T> { v: T }\nenum Opt<T> { None, Some(Box<T>) }\n\
             fn f(o: Opt<Int>) -> Int { return match o { Some(b) => b.v } }\nfn main() {}",
            codes::MATCH_NOT_EXHAUSTIVE,
        );
    }

    #[test]
    fn open_application_enum_payload_type_mismatch_is_rejected() {
        // The bound payload `b` is `Box<Int>` (a composite), not `Int`; `b == 0` is a type error — the
        // substituted payload type is enforced on the real path.
        err_has(
            "record Box<T> { v: T }\nenum Opt<T> { None, Some(Box<T>) }\n\
             fn f(o: Opt<Int>) -> Bool { return match o { None => false, Some(b) => b == 0 } }\nfn main() {}",
            codes::OPERAND_TYPE,
        );
    }

    // ---- TypeExpr Inc-3: open applications in generic function signatures (body types) ----
    #[test]
    fn open_app_function_param_passthrough() {
        // A generic function with an open-application parameter/return; pass-through type-checks
        // (`Ty::OpenApp` has structural identity).
        ok("record Box<T> { v: T }\nfn id<T>(x: Box<T>) -> Box<T> { return x }\nfn main() {}");
    }

    #[test]
    fn open_app_function_field_access_yields_component() {
        // Field access on an open-application parameter yields the substituted component type (`T`).
        ok("record Box<T> { v: T }\nfn get<T>(x: Box<T>) -> T { return x.v }\nfn main() {}");
    }

    #[test]
    fn open_app_function_equatable_bound_allows_eq() {
        // `Box<T>` is Equatable iff `T` is: a bounded parameter permits `==` (symbolic capability).
        ok("record Box<T> { v: T }\n\
            fn eq<T: Equatable>(a: Box<T>, b: Box<T>) -> Bool { return a == b }\nfn main() {}");
    }

    #[test]
    fn open_app_function_unbounded_eq_is_rejected() {
        // Without the bound, `Box<T>` is not Equatable -> `==` is rejected (fail-closed).
        err_has(
            "record Box<T> { v: T }\nfn eq<T>(a: Box<T>, b: Box<T>) -> Bool { return a == b }\nfn main() {}",
            codes::OPERAND_TYPE,
        );
    }

    #[test]
    fn open_app_function_wrong_application_return_is_rejected() {
        // Returning a different open application than declared is a type error (pass-through identity).
        err_has(
            "record Box<T> { v: T }\nrecord Cup<T> { v: T }\n\
             fn f<T>(x: Box<T>) -> Cup<T> { return x }\nfn main() {}",
            codes::RETURN_TYPE,
        );
    }

    #[test]
    fn open_app_function_recursive_caps_terminate_and_reject() {
        // Capability derivation over a recursive open application terminates (cycle fail-closed) and `==`
        // is rejected.
        err_has(
            "record Bad<T> { n: Bad<T> }\nfn f<T>(x: Bad<T>) -> Bool { return x == x }\nfn main() {}",
            codes::OPERAND_TYPE,
        );
    }

    #[test]
    fn generic_body_capabilities_do_not_leak_across_functions() {
        // Regression: a parameter's capabilities are scoped to its own generic body. An unbounded `T`
        // must be rejected for `==` even when another generic function declared `T: Equatable` — no stale
        // memoized body-scoped capabilities. Checked in both declaration orders.
        err_has(
            "fn a<T: Equatable>(x: T, y: T) -> Bool { return x == y }\n\
             fn b<T>(x: T, y: T) -> Bool { return x == y }\nfn main() {}",
            codes::OPERAND_TYPE,
        );
        err_has(
            "fn b<T>(x: T, y: T) -> Bool { return x == y }\n\
             fn a<T: Equatable>(x: T, y: T) -> Bool { return x == y }\nfn main() {}",
            codes::OPERAND_TYPE,
        );
    }

    // ---- TypeExpr Inc-4: nested open-application symbolic bound entailment (deferred) ----
    #[test]
    fn nested_open_app_entailment_accepts_sufficient_bound() {
        // `Pair<U, U>` is `Hashable` iff `U` is; `U: Hashable` satisfies `Box<X: Hashable>`.
        ok(
            "record Pair<A, B> { x: A, y: B }\nrecord Box<X: Hashable> { b: X }\n\
            record Outer<U: Hashable> { o: Box<Pair<U, U>> }\nfn main() {}",
        );
    }

    #[test]
    fn nested_open_app_entailment_rejects_insufficient_bound() {
        // `U: Equatable` is insufficient: `Pair<U, U>` is not `Hashable`, so `Box<Pair<U, U>>` is rejected.
        err_has(
            "record Pair<A, B> { x: A, y: B }\nrecord Box<X: Hashable> { b: X }\n\
             record Outer<U: Equatable> { o: Box<Pair<U, U>> }\nfn main() {}",
            codes::GENERICS_SEMA_PENDING,
        );
    }

    #[test]
    fn nested_open_app_entailment_declaration_order_independent() {
        // The deferred validation runs after all members resolve, so declaration order does not matter.
        err_has(
            "record Outer<U: Equatable> { o: Box<Pair<U, U>> }\nrecord Box<X: Hashable> { b: X }\n\
             record Pair<A, B> { x: A, y: B }\nfn main() {}",
            codes::GENERICS_SEMA_PENDING,
        );
    }

    #[test]
    fn nested_open_app_caps_do_not_leak_between_declarations() {
        // `Ok` computes `Pair<U, U>` caps with `U: Hashable`; a later `Bad` with `U: Equatable` must NOT
        // inherit the earlier `Hashable` result (declaration-time memo isolation) and is rejected.
        err_has(
            "record Pair<A, B> { x: A, y: B }\nrecord Box<X: Hashable> { b: X }\n\
             record Ok<U: Hashable> { o: Box<Pair<U, U>> }\n\
             record Bad<U: Equatable> { o: Box<Pair<U, U>> }\nfn main() {}",
            codes::GENERICS_SEMA_PENDING,
        );
    }

    #[test]
    fn nested_open_app_entailment_terminates_on_recursion() {
        // Deferred symbolic derivation over a self-referential nested application TERMINATES (cycle fails
        // closed), so the `Hashable` bound is not satisfied and the declaration is rejected.
        err_has(
            "record Box<X: Hashable> { b: X }\nrecord Loop<T: Hashable> { n: Box<Loop<T>> }\nfn main() {}",
            codes::GENERICS_SEMA_PENDING,
        );
    }

    #[test]
    fn non_generic_programs_unaffected() {
        // The gate must not disturb ordinary non-generic programs.
        ok("record P { x: Int }\nfn main() { let p = P { x: 1 }\n print(p) }");
        ok("enum E { A, B(Int) }\nfn main() { let e = E::B(1)\n print(e) }");
    }

    // ---- A1.1 records: semantic checks (positive + negative) ----

    #[test]
    fn record_program_analyzes_cleanly() {
        ok("record Router { hostname: String, asn: Int }\nfn main() { let r = Router { hostname: \"x\", asn: 1 }\n print(r) }");
        // Field access typed correctly (p.x is Int, usable in arithmetic).
        ok("record P { x: Int }\nfn f(p: P) -> Int { return p.x + 1 }\nfn main() {}");
        // Out-of-source-order field initializers are fine.
        ok("record P { x: Int, y: Int }\nfn main() { let p = P { y: 2, x: 1 } }");
    }

    #[test]
    fn record_unknown_type_is_rejected() {
        err_has("fn main() { let p = Nope { x: 1 } }", codes::RECORD_SHAPE);
    }

    #[test]
    fn record_missing_field_is_rejected() {
        err_has(
            "record P { x: Int, y: Int }\nfn main() { let p = P { x: 1 } }",
            codes::RECORD_SHAPE,
        );
    }

    #[test]
    fn record_unknown_field_is_rejected() {
        err_has(
            "record P { x: Int }\nfn main() { let p = P { x: 1, z: 2 } }",
            codes::RECORD_SHAPE,
        );
    }

    #[test]
    fn record_field_type_mismatch_is_rejected() {
        err_has(
            "record P { x: Int }\nfn main() { let p = P { x: true } }",
            codes::RECORD_SHAPE,
        );
    }

    #[test]
    fn record_field_access_on_non_record_is_rejected() {
        err_has("fn main() { let n = 1\n let a = n.x }", codes::RECORD_SHAPE);
    }

    #[test]
    fn record_unknown_field_access_is_rejected() {
        err_has(
            "record P { x: Int }\nfn main() { let p = P { x: 1 }\n let a = p.y }",
            codes::RECORD_SHAPE,
        );
    }

    #[test]
    fn recursive_record_is_rejected() {
        // Direct self-reference by value has no finite representation.
        err_has(
            "record Node { next: Node }\nfn main() {}",
            codes::RECURSIVE_RECORD,
        );
        // Indirect A -> B -> A.
        err_has(
            "record A { b: B }\nrecord B { a: A }\nfn main() {}",
            codes::RECURSIVE_RECORD,
        );
    }

    #[test]
    fn duplicate_record_name_is_rejected() {
        err_has(
            "record P { x: Int }\nrecord P { y: Int }\nfn main() {}",
            codes::REDECLARATION,
        );
    }

    #[test]
    fn record_with_unknown_field_type_is_rejected() {
        err_has("record P { x: Nope }\nfn main() {}", codes::UNKNOWN_TYPE);
    }

    #[test]
    fn nested_records_analyze_and_print_is_allowed() {
        // A record field of another record type; the whole thing is Printable (all components printable).
        ok("record Inner { v: Int }\nrecord Outer { inner: Inner }\nfn main() { let o = Outer { inner: Inner { v: 1 } }\n print(o) }");
    }

    // ---- A1.2 enums: semantic checks (positive + negative) ----

    #[test]
    fn enum_program_analyzes_cleanly() {
        // Nullary and payload variants; constructors with and without arguments; print derivation.
        ok("enum Status { Offline, Online(Int) }\nfn main() {\n  let a = Status::Offline\n  let b = Status::Online(1)\n  print(a)\n  print(b)\n}");
        // Multi-payload variant; enum as function parameter and return type.
        ok("enum Shape { Dot, Rect(Int, Int) }\nfn area(s: Shape) -> Shape { return s }\nfn main() { let r = area(Shape::Rect(3, 4)) }");
        // An enum whose payload is a record (printable through the record).
        ok("record P { x: Int }\nenum E { None, Some(P) }\nfn main() { print(E::Some(P { x: 1 })) }");
    }

    #[test]
    fn enum_unknown_type_is_rejected() {
        err_has("fn main() { let x = Nope::V }", codes::ENUM_SHAPE);
    }

    #[test]
    fn enum_constructor_on_a_record_is_rejected() {
        err_has(
            "record P { x: Int }\nfn main() { let x = P::V }",
            codes::ENUM_SHAPE,
        );
    }

    #[test]
    fn enum_unknown_variant_is_rejected() {
        err_has(
            "enum Status { Offline }\nfn main() { let x = Status::Nope }",
            codes::ENUM_SHAPE,
        );
    }

    #[test]
    fn enum_payload_arity_mismatch_is_rejected() {
        // Too many.
        err_has(
            "enum Status { Online(Int) }\nfn main() { let x = Status::Online(1, 2) }",
            codes::ENUM_SHAPE,
        );
        // Too few (payload omitted).
        err_has(
            "enum Status { Online(Int) }\nfn main() { let x = Status::Online }",
            codes::ENUM_SHAPE,
        );
    }

    #[test]
    fn enum_payload_type_mismatch_is_rejected() {
        err_has(
            "enum Status { Online(Int) }\nfn main() { let x = Status::Online(true) }",
            codes::ENUM_SHAPE,
        );
    }

    #[test]
    fn enum_with_unknown_payload_type_is_rejected() {
        err_has("enum E { V(Nope) }\nfn main() {}", codes::UNKNOWN_TYPE);
    }

    #[test]
    fn duplicate_enum_name_is_rejected() {
        err_has(
            "enum E { A }\nenum E { B }\nfn main() {}",
            codes::REDECLARATION,
        );
        // A record and an enum may not share a name (nominal identity, one namespace).
        err_has(
            "record R { x: Int }\nenum R { A }\nfn main() {}",
            codes::REDECLARATION,
        );
    }

    #[test]
    fn duplicate_enum_variant_is_rejected() {
        err_has("enum E { A, A }\nfn main() {}", codes::REDECLARATION);
    }

    #[test]
    fn recursive_enum_is_rejected() {
        // Direct self-reference through a variant payload has no finite representation.
        err_has(
            "enum E { Nil, Cons(E) }\nfn main() {}",
            codes::RECURSIVE_RECORD,
        );
        // Indirect cycle crossing a record and an enum: record -> enum -> record.
        err_has(
            "record R { e: E }\nenum E { V(R) }\nfn main() {}",
            codes::RECURSIVE_RECORD,
        );
    }

    // ---- A1.2 pattern matching: semantic checks (positive + negative) ----

    #[test]
    fn match_programs_analyze_cleanly() {
        // Enum match: nullary + payload variant, binding the payload, used as an expression value.
        ok("enum Status { Offline, Online(Int) }\nfn f(s: Status) -> Int { return match s { Offline => 0, Online(n) => n } }\nfn main() {}");
        // Wildcard makes any scrutinee exhaustive (here an infinite Int).
        ok("fn classify(n: Int) -> Int { return match n { 0 => 1, _ => 2 } }\nfn main() {}");
        // Bool is exhaustive via true + false (no wildcard needed).
        ok("fn g(b: Bool) -> Int { return match b { true => 1, false => 0 } }\nfn main() {}");
        // A bare identifier that is neither a variant nor a constant is a binding (covers everything).
        ok("fn main() { let r = match 7 { x => x + 1 } }");
        // Nested variant patterns, fully covered.
        ok("enum Inner { A(Int), B }\nenum Outer { One(Inner), Two }\nfn f(o: Outer) -> Int { return match o { One(A(n)) => n, One(B) => 0, Two => 0 } }\nfn main() {}");
        // Statement-position match with block arms (each yields Unit, so they agree).
        ok("enum L { Red, Green }\nfn main() { var o = 0\n match L::Green { Red => { o = 1 } Green => { o = 2 } } }");
        // A constant pattern (matched by value) plus a wildcard.
        ok("const K = 5\nfn f(n: Int) -> Int { return match n { K => 1, _ => 0 } }\nfn main() {}");
    }

    #[test]
    fn match_non_exhaustive_enum_is_rejected() {
        err_has(
            "enum Status { Offline, Online(Int) }\nfn main() { let x = match Status::Offline { Offline => 0 } }",
            codes::MATCH_NOT_EXHAUSTIVE,
        );
    }

    #[test]
    fn match_payload_aware_non_exhaustive_is_rejected() {
        // `Online(true) | Offline` leaves `Online(false)` uncovered (payload-aware, fail-closed).
        err_has(
            "enum Status { Offline, Online(Bool) }\nfn main() { let x = match Status::Offline { Offline => 0, Online(true) => 1 } }",
            codes::MATCH_NOT_EXHAUSTIVE,
        );
    }

    #[test]
    fn match_int_without_wildcard_is_rejected() {
        err_has(
            "fn main() { let x = match 1 { 0 => 1, 1 => 2 } }",
            codes::MATCH_NOT_EXHAUSTIVE,
        );
    }

    #[test]
    fn match_bool_partial_is_rejected() {
        err_has(
            "fn f(b: Bool) -> Int { return match b { true => 1 } }\nfn main() {}",
            codes::MATCH_NOT_EXHAUSTIVE,
        );
    }

    #[test]
    fn match_arm_result_type_mismatch_is_rejected() {
        err_has(
            "fn main() { let x = match 1 { 1 => 10, _ => true } }",
            codes::MATCH_ARM_TYPE,
        );
    }

    #[test]
    fn match_variant_pattern_on_non_enum_is_rejected() {
        err_has(
            "fn main() { let x = match 1 { Foo(n) => n, _ => 0 } }",
            codes::MATCH_PATTERN,
        );
    }

    #[test]
    fn match_unknown_variant_form_is_rejected() {
        err_has(
            "enum Status { Offline, Online(Int) }\nfn main() { let x = match Status::Offline { Nope(n) => n, _ => 0 } }",
            codes::MATCH_PATTERN,
        );
    }

    #[test]
    fn match_bare_payload_variant_is_rejected() {
        // A payload-carrying variant written without its payload pattern.
        err_has(
            "enum Status { Offline, Online(Int) }\nfn main() { let x = match Status::Offline { Offline => 0, Online => 1 } }",
            codes::MATCH_PATTERN,
        );
    }

    #[test]
    fn match_literal_pattern_type_mismatch_is_rejected() {
        err_has(
            "enum Status { Offline }\nfn main() { let x = match Status::Offline { 1 => 0, _ => 1 } }",
            codes::MATCH_PATTERN,
        );
    }

    #[test]
    fn match_in_const_context_is_rejected() {
        err_has(
            "const K = match true { _ => 1 }\nfn main() {}",
            codes::NON_CONST,
        );
    }

    #[test]
    fn composite_equality_is_accepted_same_type_and_equatable() {
        // Structural `==`/`!=` on records/enums of the SAME nominal type type-checks to `Bool`
        // (Equatable always holds in A1). Nested composites too.
        ok("record P { x: Int }\nfn main() { let a = P { x: 1 }\n let b = P { x: 1 }\n let c = a == b }");
        ok("enum E { A, B }\nfn main() { let c = E::A != E::B }");
        ok("enum E { A, B(Int) }\nrecord R { e: E, n: Int }\nfn f(a: R, b: R) -> Bool { return a == b }\nfn main() {}");
    }

    #[test]
    fn composite_equality_different_nominal_types_is_rejected() {
        // Operands of different nominal composite types are not comparable (sema `lt != rt` → E0016).
        err_has(
            "record A { x: Int }\nrecord B { x: Int }\nfn main() { let a = A { x: 1 }\n let b = B { x: 1 }\n let c = a == b }",
            codes::OPERAND_TYPE,
        );
    }

    #[test]
    fn match_payload_binding_is_usable_in_body() {
        // The payload binding `n` is in scope and typed in the arm body.
        ok("enum Box { Val(Int) }\nfn f(b: Box) -> Int { return match b { Val(n) => n + 1 } }\nfn main() {}");
    }

    #[test]
    fn minimal_main_ok() {
        ok("fn main() { let x = 2 + 2 }");
    }

    #[test]
    fn let_var_const_inference_ok() {
        ok("fn main() {\n  let a = 1\n  var b = 2\n  b = b + a\n  const C = 3\n}");
    }

    #[test]
    fn function_args_return_recursion_forward_ref_ok() {
        // `main` calls `fact` declared *after* it (forward reference); `fact` recurses.
        ok("fn main() {\n  let n = fact(5)\n}\nfn fact(n: Int) -> Int {\n  if n < 2 { return 1 }\n  return n * fact(n - 1)\n}");
    }

    #[test]
    fn missing_main_is_error() {
        err_has("fn f() { let x = 1 }", codes::MAIN_MISSING);
    }

    #[test]
    fn duplicate_main_is_error() {
        err_has("fn main() {}\nfn main() {}", codes::MAIN_DUPLICATE);
    }

    #[test]
    fn main_with_params_is_error() {
        err_has("fn main(x: Int) {}", codes::MAIN_SIGNATURE);
    }

    #[test]
    fn main_returning_int_is_error() {
        err_has("fn main() -> Int { return 0 }", codes::MAIN_SIGNATURE);
    }

    #[test]
    fn duplicate_function_is_error() {
        err_has("fn main() {}\nfn g() {}\nfn g() {}", codes::DUP_FUNCTION);
    }

    #[test]
    fn unresolved_name_is_error() {
        err_has("fn main() { let x = y }", codes::UNRESOLVED_NAME);
    }

    #[test]
    fn use_before_declaration_is_unresolved() {
        // `b` is used before it is declared in the same block.
        err_has(
            "fn main() {\n  let a = b\n  let b = 1\n}",
            codes::UNRESOLVED_NAME,
        );
    }

    #[test]
    fn unknown_type_annotation_is_error() {
        err_has("fn main() { let x: Nope = 1 }", codes::UNKNOWN_TYPE);
    }

    #[test]
    fn annotation_mismatch_is_error() {
        err_has("fn main() { let x: Bool = 1 }", codes::ANNOTATION_MISMATCH);
    }

    #[test]
    fn assign_to_let_is_error() {
        err_has(
            "fn main() {\n  let a = 1\n  a = 2\n}",
            codes::ASSIGN_IMMUTABLE,
        );
    }

    #[test]
    fn assign_to_unknown_is_error() {
        err_has("fn main() {\n  x = 2\n}", codes::ASSIGN_UNKNOWN);
    }

    #[test]
    fn assign_type_mismatch_is_error() {
        err_has(
            "fn main() {\n  var a = 1\n  a = true\n}",
            codes::ASSIGN_TYPE,
        );
    }

    #[test]
    fn non_bool_condition_is_error() {
        err_has("fn main() { if 1 { } }", codes::COND_NOT_BOOL);
    }

    #[test]
    fn while_non_bool_condition_is_error() {
        err_has("fn main() { while 1 { } }", codes::COND_NOT_BOOL);
    }

    #[test]
    fn mixed_arithmetic_is_operand_error() {
        err_has("fn main() { let x = 1 + 1.5 }", codes::OPERAND_TYPE);
    }

    #[test]
    fn logic_on_int_is_operand_error() {
        err_has("fn main() { let x = 1 && 2 }", codes::OPERAND_TYPE);
    }

    #[test]
    fn not_on_int_is_operand_error() {
        err_has("fn main() { let x = !1 }", codes::OPERAND_TYPE);
    }

    #[test]
    fn arity_mismatch_is_error() {
        err_has(
            "fn main() { g(1) }\nfn g(a: Int, b: Int) -> Int { return a + b }",
            codes::ARITY,
        );
    }

    #[test]
    fn argument_type_mismatch_is_error() {
        err_has(
            "fn main() { g(true) }\nfn g(a: Int) -> Int { return a }",
            codes::ARG_TYPE,
        );
    }

    #[test]
    fn call_to_undeclared_is_not_callable() {
        err_has("fn main() { nope(1) }", codes::NOT_CALLABLE);
    }

    #[test]
    fn print_builtin_is_ok() {
        ok("fn main() { print(1, true, \"hi\", 2.5) }");
    }

    #[test]
    fn return_type_mismatch_is_error() {
        err_has(
            "fn f() -> Int { return true }\nfn main() {}",
            codes::RETURN_TYPE,
        );
    }

    #[test]
    fn missing_return_is_error() {
        err_has(
            "fn f() -> Int { let x = 1 }\nfn main() {}",
            codes::MISSING_RETURN,
        );
    }

    #[test]
    fn if_without_else_does_not_satisfy_return() {
        err_has(
            "fn f(n: Int) -> Int { if n > 0 { return 1 } }\nfn main() {}",
            codes::MISSING_RETURN,
        );
    }

    #[test]
    fn if_else_both_return_satisfies_return() {
        ok("fn f(n: Int) -> Int { if n > 0 { return 1 } else { return 0 } }\nfn main() {}");
    }

    #[test]
    fn unreachable_valid_code_is_warning_not_error() {
        // D2: semantically valid unreachable code is a non-blocking warning; it does not set
        // has_errors (compilation would not be blocked).
        let (_, d) = check_source(
            "t.pr",
            "fn f() -> Int {\n  return 1\n  let x = 2\n}\nfn main() {}",
        );
        assert!(
            d.semantic_ids().contains(&"semantic:E0019".to_string()),
            "got {:?}",
            d.semantic_ids()
        );
        assert!(
            !d.has_errors(),
            "unreachable valid code must not be an error"
        );
        assert!(d.has_warnings());
    }

    #[test]
    fn unreachable_invalid_code_is_still_rejected() {
        // D2: unreachable code is still subject to semantic rules — an error inside it (here an
        // unresolved name) remains an error and blocks later phases.
        let (_, d) = check_source(
            "t.pr",
            "fn f() -> Int {\n  return 1\n  let x = y\n}\nfn main() {}",
        );
        assert!(
            d.has_errors(),
            "an error in unreachable code must still block"
        );
        assert!(d.semantic_ids().contains(&"semantic:E0006".to_string()));
    }

    #[test]
    fn const_with_call_is_non_const() {
        err_has(
            "fn main() {}\nconst K = f()\nfn f() -> Int { return 1 }",
            codes::NON_CONST,
        );
    }

    #[test]
    fn const_referencing_earlier_const_is_ok() {
        ok("const A = 2\nconst B = A + 1\nfn main() {}");
    }

    #[test]
    fn const_referencing_local_is_non_const() {
        err_has(
            "fn main() {\n  let a = 1\n  const K = a\n}",
            codes::NON_CONST,
        );
    }

    #[test]
    fn redeclaration_in_same_scope_is_error() {
        err_has(
            "fn main() {\n  let a = 1\n  let a = 2\n}",
            codes::REDECLARATION,
        );
    }

    #[test]
    fn shadowing_in_inner_scope_is_ok() {
        ok("fn main() {\n  let a = 1\n  if true {\n    let a = 2\n    print(a)\n  }\n}");
    }

    #[test]
    fn parameters_are_immutable() {
        err_has(
            "fn g(a: Int) -> Int {\n  a = a + 1\n  return a\n}\nfn main() {}",
            codes::ASSIGN_IMMUTABLE,
        );
    }

    #[test]
    fn sema_does_not_run_on_parse_error() {
        // A syntactic error gates semantic analysis: only the syntax diagnostic appears.
        let got = ids("fn main( {");
        assert!(got.iter().all(|g| g.starts_with("syntax:")), "got {got:?}");
    }

    // ---- native builtin contract (checkpoint point 1) --------------------------------

    #[test]
    fn declaring_a_reserved_native_function_is_error() {
        err_has("fn print() {}\nfn main() {}", codes::RESERVED_NATIVE);
    }

    #[test]
    fn declaring_a_reserved_native_const_is_error() {
        err_has("const print = 1\nfn main() {}", codes::RESERVED_NATIVE);
    }

    #[test]
    fn calling_a_value_is_not_callable() {
        err_has("fn main() {\n  let x = 1\n  x(1)\n}", codes::NOT_CALLABLE);
    }

    #[test]
    fn print_wrong_arg_type_is_error() {
        // A `print` argument that is not printable (here `Unit`) is reported.
        err_has("fn u() {}\nfn main() { print(u()) }", codes::ARG_TYPE);
    }

    // ---- return-path analysis (checkpoint point 2) -----------------------------------

    #[test]
    fn nested_conditional_return_is_ok() {
        ok("fn f(n: Int) -> Int {\n  if n > 0 {\n    if n > 1 { return 2 } else { return 1 }\n  } else {\n    return 0\n  }\n}\nfn main() {}");
    }

    #[test]
    fn early_return_then_fallthrough_return_is_ok() {
        ok("fn f(n: Int) -> Int {\n  if n < 0 { return 0 }\n  return n\n}\nfn main() {}");
    }

    #[test]
    fn unit_function_bare_return_is_ok() {
        ok("fn f() { return }\nfn main() {}");
    }

    #[test]
    fn unit_function_returning_value_is_error() {
        err_has("fn f() { return 1 }\nfn main() {}", codes::RETURN_TYPE);
    }

    #[test]
    fn while_body_return_does_not_satisfy_return() {
        // Conservative analysis: a `while` is not a guaranteed return (the condition may be
        // false), so a value-returning function needs a return outside the loop.
        err_has(
            "fn f() -> Int { while true { return 1 } }\nfn main() {}",
            codes::MISSING_RETURN,
        );
    }

    // ---- semantic edge cases (checkpoint point 6) ------------------------------------

    #[test]
    fn use_in_own_initializer_is_unresolved() {
        err_has("fn main() { let x = x }", codes::UNRESOLVED_NAME);
    }

    #[test]
    fn assign_to_const_is_immutable() {
        err_has(
            "fn main() {\n  const C = 1\n  C = 2\n}",
            codes::ASSIGN_IMMUTABLE,
        );
    }

    #[test]
    fn function_const_name_collision_is_error() {
        err_has("fn g() {}\nconst g = 1\nfn main() {}", codes::DUP_CONST);
    }

    #[test]
    fn unit_in_arithmetic_is_operand_error() {
        err_has(
            "fn u() {}\nfn main() { let x = 1 + u() }",
            codes::OPERAND_TYPE,
        );
    }

    #[test]
    fn short_circuit_operands_are_both_validated() {
        // `&&` short-circuits at runtime, but sema validates the right operand regardless: the
        // nested `1 + true` is a type error that must still be reported.
        err_has(
            "fn main() { let b = true && (1 + true) }",
            codes::OPERAND_TYPE,
        );
    }

    #[test]
    fn primary_error_does_not_cascade() {
        // A single unresolved name yields exactly one diagnostic (the `+` does not add a second
        // operand error, because the poisoned operand is treated as compatible).
        let got = ids("fn main() { let x = y + 1 }");
        assert_eq!(got, vec!["semantic:E0006".to_string()], "got {got:?}");
    }

    // ---- M0.3 step 1: semantic output model ------------------------------------------

    /// Parses `src` and returns the resolved model, asserting the program is valid.
    fn model_of(src: &str) -> SemanticModel {
        let (_, p) = pura_parser::parse_source("t.pr", src);
        assert!(!p.diagnostics.has_errors(), "parse errors: {src}");
        analyze(&p.program)
            .model
            .expect("a valid program must produce a model")
    }

    /// Collects every AST node id exactly once (a `Name` shares its inner `Ident`'s id, so it
    /// contributes a single id, not two).
    fn collect_node_ids(program: &Program) -> Vec<NodeId> {
        fn walk_expr(e: &Expr, out: &mut Vec<NodeId>) {
            match e {
                Expr::Name(ident) => out.push(ident.id),
                Expr::Int { id, .. }
                | Expr::Float { id, .. }
                | Expr::Bool { id, .. }
                | Expr::Str { id, .. } => out.push(*id),
                Expr::Unary { id, expr, .. } | Expr::Try { id, expr, .. } => {
                    out.push(*id);
                    walk_expr(expr, out);
                }
                Expr::Binary { id, lhs, rhs, .. } => {
                    out.push(*id);
                    walk_expr(lhs, out);
                    walk_expr(rhs, out);
                }
                Expr::Call {
                    id, callee, args, ..
                } => {
                    out.push(*id);
                    out.push(callee.id);
                    for a in args {
                        walk_expr(a, out);
                    }
                }
                Expr::Apply {
                    id, callee, args, ..
                } => {
                    out.push(*id);
                    walk_expr(callee, out);
                    for a in args {
                        walk_expr(a, out);
                    }
                }
                Expr::GenericName { id, name, .. } => {
                    out.push(*id);
                    out.push(name.id);
                }
                Expr::RecordLit {
                    id,
                    type_name,
                    fields,
                    ..
                } => {
                    out.push(*id);
                    out.push(type_name.id);
                    for fi in fields {
                        out.push(fi.name.id);
                        walk_expr(&fi.value, out);
                    }
                }
                Expr::Field {
                    id, base, field, ..
                } => {
                    out.push(*id);
                    walk_expr(base, out);
                    out.push(field.id);
                }
                Expr::EnumCtor {
                    id,
                    enum_name,
                    variant,
                    args,
                    ..
                } => {
                    out.push(*id);
                    out.push(enum_name.id);
                    out.push(variant.id);
                    for a in args {
                        walk_expr(a, out);
                    }
                }
                Expr::Match {
                    id,
                    scrutinee,
                    arms,
                    ..
                } => {
                    out.push(*id);
                    walk_expr(scrutinee, out);
                    for arm in arms {
                        walk_pattern(&arm.pattern, out);
                        match &arm.body {
                            MatchBody::Expr(e) => walk_expr(e, out),
                            MatchBody::Block(b) => walk_block(b, out),
                        }
                    }
                }
                Expr::Closure(c) => {
                    out.push(c.id);
                    if let Some(n) = &c.name {
                        out.push(n.id);
                    }
                    for p in &c.params {
                        out.push(p.name.id);
                    }
                    walk_block(&c.body, out);
                }
                Expr::ListLit { id, elems, .. } => {
                    out.push(*id);
                    for a in elems.iter() {
                        walk_expr(a, out);
                    }
                }
                Expr::MapLit { id, entries, .. } => {
                    out.push(*id);
                    for en in entries.iter() {
                        walk_expr(&en.key, out);
                        walk_expr(&en.value, out);
                    }
                }
                Expr::Index {
                    id, base, index, ..
                } => {
                    out.push(*id);
                    walk_expr(base, out);
                    walk_expr(index, out);
                }
            }
        }
        fn walk_pattern(p: &Pattern, out: &mut Vec<NodeId>) {
            match p {
                Pattern::Ident(id) => out.push(id.id),
                Pattern::Variant {
                    id,
                    name,
                    subpatterns,
                    ..
                } => {
                    out.push(*id);
                    out.push(name.id);
                    for sp in subpatterns {
                        walk_pattern(sp, out);
                    }
                }
                Pattern::QualifiedVariant(q) => {
                    out.push(q.enum_name.id);
                    out.push(q.id);
                    out.push(q.name.id);
                    for sp in q.subpatterns.iter() {
                        walk_pattern(sp, out);
                    }
                }
                Pattern::Wildcard { .. }
                | Pattern::Int { .. }
                | Pattern::Bool { .. }
                | Pattern::Str { .. }
                | Pattern::Float { .. } => {}
            }
        }
        fn walk_block(b: &Block, out: &mut Vec<NodeId>) {
            for st in &b.stmts {
                walk_stmt(st, out);
            }
        }
        fn walk_stmt(st: &Stmt, out: &mut Vec<NodeId>) {
            match st {
                Stmt::Binding { name, init, .. } => {
                    out.push(name.id);
                    walk_expr(init, out);
                }
                Stmt::Const(c) => {
                    out.push(c.name.id);
                    walk_expr(&c.init, out);
                }
                Stmt::Assign { target, value, .. } => {
                    out.push(target.id);
                    walk_expr(value, out);
                }
                Stmt::If {
                    cond,
                    then_block,
                    else_branch,
                    ..
                } => {
                    walk_expr(cond, out);
                    walk_block(then_block, out);
                    if let Some(eb) = else_branch {
                        match eb.as_ref() {
                            ElseBranch::Block(b) => walk_block(b, out),
                            ElseBranch::If(s) => walk_stmt(s, out),
                        }
                    }
                }
                Stmt::While { cond, body, .. } => {
                    walk_expr(cond, out);
                    walk_block(body, out);
                }
                Stmt::SetField { target, value, .. } => {
                    walk_expr(target, out);
                    walk_expr(value, out);
                }
                Stmt::Return { value, .. } => {
                    if let Some(v) = value {
                        walk_expr(v, out);
                    }
                }
                Stmt::Expr(e) => walk_expr(e, out),
                Stmt::Defer(d) => {
                    out.push(d.id);
                    match &d.body {
                        pura_ast::DeferBody::Block(b) => walk_block(b, out),
                        pura_ast::DeferBody::Expr(e) => walk_expr(e, out),
                    }
                }
                Stmt::Using(u) => {
                    out.push(u.name.id);
                    walk_expr(&u.init, out);
                    walk_block(&u.body, out);
                }
                Stmt::For(f) => {
                    out.push(f.id);
                    out.push(f.first.id);
                    if let Some(b) = &f.second {
                        out.push(b.id);
                    }
                    walk_expr(&f.iterable, out);
                    walk_block(&f.body, out);
                }
                Stmt::SetIndex { target, value, .. } => {
                    walk_expr(target, out);
                    walk_expr(value, out);
                }
                Stmt::Break { .. } | Stmt::Continue { .. } => {}
            }
        }
        let mut out = Vec::new();
        for item in &program.items {
            match item {
                Item::Func(f) => {
                    out.push(f.name.id);
                    for p in &f.params {
                        out.push(p.name.id);
                    }
                    walk_block(&f.body, &mut out);
                }
                Item::Const(c) => {
                    out.push(c.name.id);
                    walk_expr(&c.init, &mut out);
                }
                Item::Record(r) => {
                    out.push(r.name.id);
                    for fd in &r.fields {
                        out.push(fd.name.id);
                    }
                }
                Item::Enum(e) => {
                    out.push(e.name.id);
                    for v in &e.variants {
                        out.push(v.name.id);
                    }
                }
            }
        }
        out
    }

    #[test]
    fn node_ids_are_unique() {
        let (_, p) = pura_parser::parse_source(
            "t.pr",
            "const K = 1 + 2\nfn f(n: Int) -> Int {\n  let a = n\n  var b = a\n  b = b + 1\n  return f(b)\n}\nfn main() { print(f(3), K) }",
        );
        let ids = collect_node_ids(&p.program);
        let set: std::collections::HashSet<_> = ids.iter().copied().collect();
        assert_eq!(ids.len(), set.len(), "NodeIds must be unique: {ids:?}");
    }

    #[test]
    fn node_ids_are_deterministic() {
        let src = "fn main() {\n  let a = 1 + 2 * 3\n  print(a)\n}";
        let (_, p1) = pura_parser::parse_source("t.pr", src);
        let (_, p2) = pura_parser::parse_source("t.pr", src);
        assert_eq!(collect_node_ids(&p1.program), collect_node_ids(&p2.program));
    }

    #[test]
    fn spans_preserved_as_attributes() {
        // A declaration's symbol keeps the declaring span; identity (NodeId) is a separate axis.
        let m = model_of("fn main() { let a = 1 }");
        let a = m.symbols().iter().find(|s| s.name == "a").unwrap();
        assert!(!a.decl_span.is_empty(), "decl span must be preserved");
        assert_eq!(a.kind, SymbolKind::Let);
    }

    #[test]
    fn shadowing_yields_distinct_symbols() {
        let m =
            model_of("fn main() {\n  let a = 1\n  if true {\n    let a = 2\n    print(a)\n  }\n}");
        let a_syms: Vec<_> = m.symbols().iter().filter(|s| s.name == "a").collect();
        assert_eq!(a_syms.len(), 2, "two distinct `a` symbols");
        assert_ne!(a_syms[0].id, a_syms[1].id);
        assert_ne!(
            a_syms[0].scope, a_syms[1].scope,
            "declared in different scopes"
        );
    }

    #[test]
    fn name_use_resolves_to_declared_symbol() {
        let m = model_of("fn main() {\n  let a = 1\n  let b = a\n}");
        // exactly one name use (`a` in `let b = a`); it resolves to the symbol named `a`.
        assert_eq!(m.uses.len(), 1);
        let (_, sym) = m.uses.iter().next().unwrap();
        assert_eq!(m.symbol(*sym).name, "a");
    }

    #[test]
    fn expression_types_recorded() {
        let m = model_of("fn main() { let b = 1 < 2 }");
        let tys: std::collections::HashSet<_> = m.expr_types.values().copied().collect();
        assert!(tys.contains(&Ty::Int), "literals are Int");
        assert!(tys.contains(&Ty::Bool), "comparison is Bool");
        assert!(
            !tys.contains(&Ty::Error),
            "no poisoned types in a valid program"
        );
    }

    #[test]
    fn forward_reference_call_resolves_to_function() {
        let m = model_of("fn main() { f() }\nfn f() {}");
        let target = m.calls.values().next().copied().unwrap();
        match target {
            Callable::Func(fid) => assert_eq!(m.function(fid).name, "f"),
            Callable::Native(_) | Callable::Indirect => panic!("expected a Pura function"),
        }
    }

    #[test]
    fn recursive_call_resolves_to_same_function() {
        let m = model_of(
            "fn f(n: Int) -> Int {\n  if n < 1 { return 0 }\n  return f(n - 1)\n}\nfn main() {}",
        );
        let target = m.calls.values().next().copied().unwrap();
        match target {
            Callable::Func(fid) => assert_eq!(m.function(fid).name, "f"),
            Callable::Native(_) | Callable::Indirect => panic!("expected recursion into `f`"),
        }
    }

    #[test]
    fn distinguishes_pura_and_native_calls() {
        let m = model_of("fn main() {\n  print(1)\n  g()\n}\nfn g() {}");
        let kinds: Vec<_> = m.calls.values().copied().collect();
        assert!(
            kinds.iter().any(|c| matches!(c, Callable::Native(_))),
            "print is native"
        );
        assert!(
            kinds.iter().any(|c| matches!(c, Callable::Func(_))),
            "g is a Pura function"
        );
    }

    #[test]
    fn model_is_complete_for_lowering() {
        // Every expression node has a recorded type, and every name use resolves to a symbol.
        let src = "const K = 10\nfn f(n: Int) -> Int {\n  let a = n + K\n  return a\n}\nfn main() { print(f(2)) }";
        let (_, p) = pura_parser::parse_source("t.pr", src);
        let m = analyze(&p.program).model.expect("valid");
        let all = collect_node_ids(&p.program);
        for id in &all {
            // Every node id is either an expression (has a type) or a declaration (has a symbol)
            // or a resolved use; no relevant node is left without semantic information.
            let known = m.expr_type(*id).is_some()
                || m.decl_symbol(*id).is_some()
                || m.use_symbol(*id).is_some()
                || m.call_target(*id).is_some()
                || m.func_decl(*id).is_some();
            assert!(known, "node {id:?} lacks semantic info");
        }
    }

    #[test]
    fn invalid_program_yields_no_model() {
        // A semantic error means the model must not be produced (partial models are not valid).
        let (_, p) = pura_parser::parse_source("t.pr", "fn main() { let x = y }");
        let analysis = analyze(&p.program);
        assert!(analysis.diagnostics.has_errors());
        assert!(
            analysis.model.is_none(),
            "invalid program must have no model"
        );
    }

    #[test]
    fn name_and_ident_share_one_identity() {
        // A bare `Name` use is one logical node: its expression id equals the use-site id, so it is
        // both typed (expr_types) and resolved (uses) under the same NodeId — intentional, not a
        // collision.
        let m = model_of("fn main() {\n  let a = 1\n  let b = a\n}");
        let (use_id, sym) = m.uses.iter().next().unwrap();
        assert_eq!(
            m.expr_type(*use_id),
            Some(Ty::Int),
            "the name use is also typed"
        );
        assert_eq!(m.symbol(*sym).name, "a");
    }

    #[test]
    fn node_id_domains_are_disjoint() {
        // The resolution tables partition node identities: a node is never both a value use and a
        // call/declaration. Only `expr_types` intentionally overlaps `uses`/`calls` (a resolved
        // node is also a typed expression).
        let m = model_of(
            "const K = 10\nfn f(n: Int) -> Int {\n  var a = n + K\n  a = a + 1\n  return f(a)\n}\nfn main() { print(f(3)) }",
        );
        let uses: std::collections::HashSet<_> = m.uses.keys().copied().collect();
        let calls: std::collections::HashSet<_> = m.calls.keys().copied().collect();
        let decls: std::collections::HashSet<_> = m.decls.keys().copied().collect();
        let fdecls: std::collections::HashSet<_> = m.func_decls.keys().copied().collect();
        assert!(uses.is_disjoint(&calls), "a value use is never a call");
        assert!(
            uses.is_disjoint(&fdecls),
            "a value use is never a function decl"
        );
        assert!(
            uses.is_disjoint(&decls),
            "a value use is never a declaration"
        );
        assert!(
            decls.is_disjoint(&fdecls),
            "a symbol decl is never a function decl"
        );
        assert!(decls.is_disjoint(&calls), "a symbol decl is never a call");
    }

    #[test]
    fn warning_only_program_still_yields_model() {
        // A non-blocking warning (unreachable code) does not suppress the model.
        let (_, p) = pura_parser::parse_source(
            "t.pr",
            "fn f() -> Int {\n  return 1\n  let x = 2\n}\nfn main() {}",
        );
        let analysis = analyze(&p.program);
        assert!(!analysis.diagnostics.has_errors());
        assert!(analysis.diagnostics.has_warnings());
        assert!(
            analysis.model.is_some(),
            "a warning must not suppress the model"
        );
    }
}

#[cfg(test)]
mod exhaustiveness_depth_tests {
    use super::*;

    /// Analyzes `src` with the exhaustiveness depth limit set to `limit`; returns the diagnostics' codes and messages.
    fn check(src: &str, limit: usize) -> Vec<(String, String)> {
        let (_, p) = pura_parser::parse_source("t.pr", src);
        assert!(!p.diagnostics.has_errors(), "parse errors: {src}");
        let mut a = Analyzer::new(
            pura_diagnostics::DEFAULT_DIAGNOSTIC_BUDGET,
            crate::generics::GenericsLimits::DEFAULT,
        );
        a.exhaust_depth_limit = limit;
        a.run(&p.program);
        a.diags
            .items()
            .iter()
            .map(|d| (d.code.to_string(), d.message.clone()))
            .collect()
    }

    /// `A(Bool × n)` matched by every combination of the first `n` literals is exhaustive and its check recurses
    /// exactly `n + 1` levels deep (the enum, then one level per Bool column), with work `O(2^n)` — tiny for small `n`.
    fn all_combinations(n: usize) -> String {
        let mut arms = String::new();
        for bits in 0..(1u32 << n) {
            let row: Vec<&str> = (0..n)
                .map(|i| if bits >> i & 1 == 1 { "true" } else { "false" })
                .collect();
            arms.push_str(&format!("        A({}) => 1,\n", row.join(", ")));
        }
        format!(
            "enum E {{ A({}) }}\nfn pick(x: E) -> Int {{\n    return match x {{\n{arms}    }}\n}}\nfn main() {{\n    print(1)\n}}\n",
            vec!["Bool"; n].join(", ")
        )
    }

    /// 64 variants, each with 200 `Int` payloads and a name `name_len` bytes long, every one matched by `V(_, …)`.
    fn wide_variants(name_len: usize) -> String {
        let name = |i: usize| format!("V{i:0>width$}", width = name_len.max(2) - 1);
        let payloads = vec!["Int"; 200].join(", ");
        let wild = vec!["_"; 200].join(", ");
        let variants: Vec<String> = (0..64)
            .map(|i| format!("{}({payloads})", name(i)))
            .collect();
        let arms: String = (0..64)
            .map(|i| format!("        {}({wild}) => {i},\n", name(i)))
            .collect();
        format!(
            "enum E {{ {} }}\nfn pick(x: E) -> Int {{\n    return match x {{\n{arms}    }}\n}}\nfn main() {{\n    print(1)\n}}\n",
            variants.join(", ")
        )
    }

    /// Runs the analyzer on `src` with the given exhaustiveness work limit; returns the work charged by the (only)
    /// `match` and its diagnostics' codes and messages.
    fn work_of(src: &str, work_limit: u64) -> (u64, Vec<(String, String)>) {
        let (_, p) = pura_parser::parse_source("t.pr", src);
        assert!(!p.diagnostics.has_errors());
        let mut a = Analyzer::new(
            pura_diagnostics::DEFAULT_DIAGNOSTIC_BUDGET,
            crate::generics::GenericsLimits::DEFAULT,
        );
        a.exhaust_work_limit = work_limit;
        a.run(&p.program);
        let diags = a
            .diags
            .items()
            .iter()
            .map(|d| (d.code.to_string(), d.message.clone()))
            .collect();
        (a.exhaust_work, diags)
    }

    #[test]
    fn the_work_charged_is_exact_and_independent_of_variant_name_length() {
        // The initial matrix (64 cells), the payload view (64 variants + 12,800 payload types) and 64 specializations
        // of 401 units each (200 cells, 1 row, 200 payload types): 64 + 12,864 + 25,664.
        const EXPECTED: u64 = 38_592;
        let (work, diags) = work_of(&wide_variants(2), MAX_EXHAUSTIVENESS_WORK);
        assert!(diags.is_empty(), "{diags:?}");
        assert_eq!(work, EXPECTED);
        // Variant names are not copied by the check, so their length costs nothing.
        let (work, diags) = work_of(&wide_variants(2_000), MAX_EXHAUSTIVENESS_WORK);
        assert!(diags.is_empty(), "{diags:?}");
        assert_eq!(work, EXPECTED);
        // The work limit is exact: the same check fits a limit of exactly its work and is refused one unit below.
        let (_, diags) = work_of(&wide_variants(2), EXPECTED);
        assert!(diags.is_empty(), "{diags:?}");
        let (_, diags) = work_of(&wide_variants(2), EXPECTED - 1);
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert_eq!(diags[0].0, codes::EXHAUSTIVENESS_LIMIT);
        assert!(diags[0].1.contains("work units"), "{diags:?}");
    }

    #[test]
    fn the_depth_limit_is_exact_and_reported_as_depth() {
        // Five Bool columns: the check needs 6 levels.
        let src = all_combinations(5);
        assert!(check(&src, 6).is_empty(), "{:?}", check(&src, 6));
        let over = check(&src, 5);
        assert_eq!(over.len(), 1, "{over:?}");
        assert_eq!(over[0].0, codes::EXHAUSTIVENESS_LIMIT);
        assert!(over[0].1.contains("too deep"), "{over:?}");
        assert!(over[0].1.contains("more than 5 nested"), "{over:?}");
        // The same match with the production limit compiles; its work (64 rows) is far below the work budget, so the
        // rejection above is the depth limit alone.
        assert!(check(&src, MAX_EXHAUSTIVENESS_DEPTH).is_empty());
    }
}

#[cfg(test)]
mod qualified_name_tests {
    use super::qualified_decl_name;

    #[test]
    fn qualified_names_are_byte_identical_to_the_formatted_name() {
        let deep = "$app:".to_string() + &"segment".repeat(64);
        for (canonical, name) in [
            ("$app:a", "f"),
            ("lib#d:x.y", "Value"),
            ("$app:é", "ñame"),
            ("", ""),
            (deep.as_str(), "g"),
        ] {
            let q = qualified_decl_name(canonical, name);
            assert_eq!(q, format!("{canonical}.{name}"));
            assert!(q.capacity() >= q.len());
        }
    }
}

#[cfg(test)]
mod closure_tests {
    use super::*;

    #[test]
    fn closure_limits_are_validated_against_their_ratified_ceilings() {
        assert_eq!(ClosureLimits::DEFAULT.validate(), Ok(()));
        assert_eq!(ClosureLimits::SUPPORTED.validate(), Ok(()));
        let zero = ClosureLimits {
            max_captures_per_closure: 0,
            max_closure_nesting: 0,
            max_capture_analysis_work: 0,
        };
        assert_eq!(zero.validate(), Ok(()));
        let s = ClosureLimits::SUPPORTED;
        assert_eq!(
            ClosureLimits {
                max_captures_per_closure: 4097,
                ..s
            }
            .validate(),
            Err(("max_captures_per_closure", 4097, 4096))
        );
        assert_eq!(
            ClosureLimits {
                max_closure_nesting: 257,
                ..s
            }
            .validate(),
            Err(("max_closure_nesting", 257, 256))
        );
        assert_eq!(
            ClosureLimits {
                max_capture_analysis_work: (1 << 24) + 1,
                ..s
            }
            .validate(),
            Err(("max_capture_analysis_work", (1 << 24) + 1, 1 << 24))
        );
    }

    fn analyze_with(src: &str, limits: ClosureLimits) -> Analysis {
        let (_, p) = pura_parser::parse_source("t.pr", src);
        assert!(!p.diagnostics.has_errors(), "parse errors: {src}");
        let mut a = Analyzer::new(
            pura_diagnostics::DEFAULT_DIAGNOSTIC_BUDGET,
            crate::generics::GenericsLimits::DEFAULT,
        );
        // The limits a test configures must be supported ones (the analyzer's only configuration path).
        limits.validate().expect("supported closure limits");
        a.closure_limits = limits;
        a.run(&p.program);
        let model = if a.diags.has_errors() {
            None
        } else {
            Some(a.model)
        };
        Analysis {
            diagnostics: a.diags,
            model,
        }
    }

    fn ids(src: &str, limits: ClosureLimits) -> Vec<String> {
        analyze_with(src, limits).diagnostics.semantic_ids()
    }

    fn model(src: &str) -> SemanticModel {
        analyze_with(src, ClosureLimits::DEFAULT)
            .model
            .expect("a valid program")
    }

    fn the_closures(m: &SemanticModel) -> Vec<&ClosureInfo> {
        let mut v: Vec<(&NodeId, &ClosureInfo)> = m.closures.iter().collect();
        v.sort_by_key(|(id, _)| id.0);
        v.into_iter().map(|(_, c)| c).collect()
    }

    #[test]
    fn the_closure_limits_have_their_specified_defaults() {
        assert_eq!(ClosureLimits::DEFAULT.max_captures_per_closure, 256);
        assert_eq!(ClosureLimits::DEFAULT.max_closure_nesting, 64);
        assert_eq!(ClosureLimits::DEFAULT.max_capture_analysis_work, 1 << 20);
    }

    /// A closure capturing `n` distinct `let` bindings.
    fn capturing(n: usize) -> String {
        let mut s = String::from("fn main() {\n");
        for i in 0..n {
            s.push_str(&format!("    let v{i} = {i}\n"));
        }
        s.push_str("    let f = fn() -> Int {\n        let t = 0");
        for i in 0..n {
            s.push_str(&format!(" + v{i}"));
        }
        s.push_str("\n        return t\n    }\n}\n");
        s
    }

    #[test]
    fn captures_per_closure_are_limited_exactly_at_the_default() {
        assert!(ids(&capturing(256), ClosureLimits::DEFAULT).is_empty());
        assert_eq!(
            ids(&capturing(257), ClosureLimits::DEFAULT),
            vec!["semantic:E0033".to_string()]
        );
        let m = model(&capturing(256));
        assert_eq!(the_closures(&m)[0].captures.len(), 256);
    }

    /// `depth` closure literals nested in one another.
    fn nested(depth: usize) -> String {
        format!(
            "fn main() {{\n    let f = {}1\n{}}}\n",
            "fn() -> Int {\n let g = ".repeat(depth),
            " return 1\n }\n".repeat(depth)
        )
    }

    #[test]
    fn closure_nesting_is_limited_exactly_at_the_default() {
        assert!(ids(&nested(64), ClosureLimits::DEFAULT).is_empty());
        assert_eq!(
            ids(&nested(65), ClosureLimits::DEFAULT),
            vec!["semantic:E0033".to_string()]
        );
    }

    #[test]
    fn capture_analysis_work_is_charged_exactly() {
        // fn main() { let a = 1; let f = fn() -> Int { return a } }: inside the body, `a` crosses one boundary
        // (2 units) and is captured (1 unit): 3 units in total.
        let src = "fn main() {\n    let a = 1\n    let f = fn() -> Int { return a }\n}\n";
        let lim = |w: u64| ClosureLimits {
            max_capture_analysis_work: w,
            ..ClosureLimits::DEFAULT
        };
        assert!(ids(src, lim(3)).is_empty());
        assert_eq!(ids(src, lim(2)), vec!["semantic:E0033".to_string()]);
        // Two levels: the inner use crosses two boundaries (3 units) and is captured by both closures (2 units),
        // the outer closure's own name lookup of `g` is local (1 unit): 6 units.
        let src2 = "fn main() {\n    let a = 1\n    let f = fn() -> Int {\n        let g = fn() -> Int { return a }\n        return g()\n    }\n}\n";
        assert!(ids(src2, lim(6)).is_empty());
        assert_eq!(ids(src2, lim(5)), vec!["semantic:E0033".to_string()]);
        // A lookup that finds no local binding (a top-level function here) is charged too: 1 unit.
        let src3 = "fn top() -> Int { return 1 }\nfn main() {\n    let f = fn() -> Int { return top() }\n}\n";
        assert!(ids(src3, lim(1)).is_empty());
        assert_eq!(ids(src3, lim(0)), vec!["semantic:E0033".to_string()]);
        // Outside closures nothing is charged.
        assert!(ids("fn main() { let a = 1; let b = a }", lim(0)).is_empty());
    }

    #[test]
    fn a_nested_closure_captures_through_every_enclosing_closure() {
        let m = model(
            "fn main() {\n    let a = 1\n    let b = 2\n    let f = fn() -> Int {\n        let g = fn() -> Int { return a + b }\n        return g()\n    }\n}\n",
        );
        let cs = the_closures(&m);
        let names = |c: &ClosureInfo| -> Vec<String> {
            c.captures
                .iter()
                .map(|s| m.symbol(*s).name.clone())
                .collect()
        };
        // The outer literal (smaller node id is the inner one, created first) — find by capture count.
        assert!(cs.iter().all(|c| names(c) == vec!["a", "b"]), "{cs:?}");
    }

    #[test]
    fn local_constants_and_top_level_items_are_not_captured() {
        let m = model(
            "const K = 1\nfn top() -> Int { return 2 }\nfn main() {\n    const L = 3\n    let f = fn() -> Int { return K + L + top() }\n}\n",
        );
        assert!(the_closures(&m)[0].captures.is_empty());
    }

    #[test]
    fn the_own_name_is_bound_inside_the_body_only() {
        let m = model("fn main() {\n    let f = fn me() -> Int { return 1 }\n}\n");
        assert!(the_closures(&m)[0].self_symbol.is_some());
        assert_eq!(
            ids(
                "fn main() {\n    let f = fn me() -> Int { return 1 }\n    let g = me\n}\n",
                ClosureLimits::DEFAULT
            ),
            vec!["semantic:E0006".to_string()]
        );
    }

    /// Analyzes `src`, returning the semantic ids, the capability-derivation work spent and the analyzer.
    fn run_counting(src: &str) -> (Vec<String>, u64, Analyzer) {
        let (_, p) = pura_parser::parse_source("t.pr", src);
        assert!(!p.diagnostics.has_errors(), "parse errors: {src}");
        let mut a = Analyzer::new(
            pura_diagnostics::DEFAULT_DIAGNOSTIC_BUDGET,
            crate::generics::GenericsLimits::DEFAULT,
        );
        a.run(&p.program);
        (a.diags.semantic_ids(), a.caps_work, a)
    }

    #[test]
    fn a_captured_var_becomes_a_cell_only_when_its_type_is_function_free() {
        let (ids, _, a) = run_counting(
            "fn main() {\n    var n = 0\n    var m = 1\n    let f = fn() -> Int { return n }\n}\n",
        );
        assert!(ids.is_empty(), "{ids:?}");
        let cells: Vec<String> = a
            .model
            .cell_vars
            .iter()
            .map(|s| a.model.symbol(*s).name.clone())
            .collect();
        assert_eq!(cells, vec!["n"], "only the captured var is a cell");
        // A function-typed var used twice in a closure: one diagnostic for the binding.
        let (ids, _, _) = run_counting(
            "fn main() {\n    var f = fn() -> Int { return 1 }\n    let g = fn() -> Int { return f() + f() }\n}\n",
        );
        assert_eq!(ids, vec!["semantic:E0032".to_string()]);
    }

    #[test]
    fn function_freedom_is_charged_per_node_reference_and_memo_lookup() {
        // The capability-derivation work of a program without captured vars, and with one or two captured vars of
        // type `R { a: Int, b: Int }`: the first classification costs the type node (1) + the memo lookup of `R` (1),
        // then `R`'s two slot nodes (2) = 4; the second hits the memo: node (1) + lookup (1) = 2.
        let base = "record R { a: Int, b: Int }\nfn main() {\n    var r = R { a: 1, b: 2 }\n    var q = R { a: 1, b: 2 }\n";
        let none = format!("{base}}}\n");
        let one = format!("{base}    let f = fn() -> Int {{ return r.a }}\n}}\n");
        let two = format!("{base}    let f = fn() -> Int {{ return r.a + q.b }}\n}}\n");
        let (i0, w0, _) = run_counting(&none);
        let (i1, w1, _) = run_counting(&one);
        let (i2, w2, _) = run_counting(&two);
        assert!(i0.is_empty() && i1.is_empty() && i2.is_empty());
        assert_eq!((w1 - w0, w2 - w1), (4, 2));
    }

    #[test]
    fn escape_sites_are_recorded() {
        let m = model(
            "record Box { f: fn() -> Int }\nfn take(f: fn() -> Int) -> Int { return f() }\nfn mk() -> fn() -> Int {\n    let f = fn() -> Int { return 1 }\n    let b = Box { f: f }\n    let x = take(f)\n    return f\n}\nfn main() {}\n",
        );
        let kinds: Vec<EscapeKind> = the_closures(&m)[0].escapes.iter().map(|e| e.kind).collect();
        assert_eq!(
            kinds,
            vec![
                EscapeKind::StoredInComposite,
                EscapeKind::PassedAsArgument,
                EscapeKind::Returned
            ]
        );
    }
}

#[cfg(test)]
mod generic_value_tests {
    use super::*;

    /// Runs the analysis with the given generics limits; returns the diagnostics' ids, the model (when valid) and
    /// the substitution work (L7) consumed.
    fn run_with(
        src: &str,
        limits: crate::generics::GenericsLimits,
    ) -> (Vec<String>, Option<SemanticModel>, u64) {
        let (_, p) = pura_parser::parse_source("t.pr", src);
        assert!(!p.diagnostics.has_errors(), "parse errors: {src}");
        let mut a = Analyzer::new(pura_diagnostics::DEFAULT_DIAGNOSTIC_BUDGET, limits);
        a.run(&p.program);
        let work = a.subst_work;
        let ids = a.diags.semantic_ids();
        let model = (!a.diags.has_errors()).then_some(a.model);
        (ids, model, work)
    }

    fn run(src: &str) -> (Vec<String>, Option<SemanticModel>, u64) {
        run_with(src, crate::generics::GenericsLimits::DEFAULT)
    }

    const OPEN: &str = "record Box<T> { v: T }\n\
        fn ap<T>(f: fn(T) -> T, x: T) -> T { return f(x) }\n\
        fn twice<T>(f: fn(T) -> T) -> fn(T) -> T { return fn(x: T) -> T { return f(f(x)) } }\n\
        fn ident<T>(x: T) -> T { return x }\n\
        fn wrap<T>(x: T) -> fn(Box<T>) -> Box<T> { return ident::<Box<T>> }\n\
        fn boxed<T>(f: fn(T) -> T) -> Box<fn(T) -> T> { return Box { v: f } }\n\
        fn inc(x: Int) -> Int { return x + 1 }\n\
        fn main() { let t = twice::<Int>(inc)\n let w = wrap::<Bool>(true)\n print(ap::<Int>(t, 1)) }\n";

    #[test]
    fn open_function_types_stay_in_their_generic_body() {
        // Every function type of the concrete table has closed components; every open one lives in the arena of the
        // generic function whose body or signature names it.
        let (ids, model, _) = run(OPEN);
        assert!(ids.is_empty(), "{ids:?}");
        let m = model.expect("valid");
        for f in m.func_types() {
            for c in f.params.iter().chain(std::iter::once(&f.ret)) {
                assert!(!c.is_symbolic(), "a concrete function type holds {c:?}");
            }
        }
        for i in m.instances() {
            assert!(
                i.args.iter().all(|a| !a.is_symbolic()),
                "a concrete instance holds a symbolic argument: {:?}",
                i.args
            );
        }
        let names: Vec<(&str, usize)> = m
            .generic_funcs()
            .iter()
            .map(|g| (g.name.as_str(), g.open_funcs.len()))
            .collect();
        // ap: fn(T) -> T. twice: fn(T) -> T (shared by the signature, the closure and its type). ident: none.
        // wrap: fn(Box<T>) -> Box<T> (the return type and the value's type are one entry). boxed: fn(T) -> T, also as
        // the argument of the open application `Box<fn(T) -> T>`.
        assert_eq!(
            names,
            vec![
                ("ap", 1),
                ("twice", 1),
                ("ident", 0),
                ("wrap", 1),
                ("boxed", 1)
            ]
        );
    }

    #[test]
    fn a_captured_var_of_open_type_is_rejected_once_per_binding() {
        let src = "record Box<T> { v: T }\n\
            fn a<T>(x: T) -> fn() -> T { var y = x\n return fn() -> T { return y + y } }\n\
            fn c<T>(x: Box<T>) -> fn() -> Box<T> { var y = x\n return fn() -> Box<T> { let z = y\n return y } }\n\
            fn d<T>(f: fn(T) -> T) -> fn() -> Unit { var g = f\n return fn() { g = f } }\n\
            fn e<T>(x: T) -> fn() -> Int { var n = 0\n return fn() -> Int { n = n + 1\n return n } }\n\
            fn main() {}\n";
        let (ids, _, _) = run(src);
        let e32 = ids.iter().filter(|i| *i == "semantic:E0032").count();
        // `a` (T; `y` read twice), `c` (Box<T>; read twice) and `d` (fn(T) -> T): one each. `e` captures an `Int`.
        assert_eq!(e32, 3, "{ids:?}");
    }

    #[test]
    fn an_inferred_generic_function_value_is_recorded_with_its_type_arguments() {
        let src = "fn pair<A, B>(a: A, b: B) -> A { return a }\n\
            fn main() { let q: fn(Int, Bool) -> Int = pair\n print(q(1, true)) }\n";
        let (ids, model, _) = run(src);
        assert!(ids.is_empty(), "{ids:?}");
        let m = model.expect("valid");
        let vals: Vec<&FuncValueRef> = m.func_values.values().collect();
        assert_eq!(vals.len(), 1);
        assert!(
            matches!(vals[0], FuncValueRef::Generic(_, t) if t == &vec![Ty::Int, Ty::Bool]),
            "{vals:?}"
        );
    }

    #[test]
    fn expected_type_matching_is_charged_to_l7_before_the_work() {
        // Inferring `ident`'s type argument from `fn(Int) -> Int` examines the two signature nodes (parameter and
        // return): exactly 2 more units than the same value with explicit type arguments.
        let inferred =
            "fn ident<T>(x: T) -> T { return x }\nfn main() { let a: fn(Int) -> Int = ident }\n";
        let explicit =
            "fn ident<T>(x: T) -> T { return x }\nfn main() { let a: fn(Int) -> Int = ident::<Int> }\n";
        let (i1, _, w_inf) = run(inferred);
        let (i2, _, w_exp) = run(explicit);
        assert!(i1.is_empty() && i2.is_empty(), "{i1:?} {i2:?}");
        assert_eq!(w_inf - w_exp, 2);
        // With exactly that work the program is accepted; with one unit less the analysis fails closed (one budget
        // diagnostic), never accepting a partial match.
        let lim = |n: u64| crate::generics::GenericsLimits {
            max_substitution_work: n,
            ..crate::generics::GenericsLimits::DEFAULT
        };
        let (ok_ids, ok_model, _) = run_with(inferred, lim(w_inf));
        assert!(ok_ids.is_empty() && ok_model.is_some(), "{ok_ids:?}");
        let (bad_ids, bad_model, _) = run_with(inferred, lim(w_inf - 1));
        assert_eq!(bad_ids, vec!["semantic:E0031".to_string()]);
        assert!(bad_model.is_none());
    }
}

#[cfg(test)]
mod ff_recursion_tests {
    use super::*;

    #[test]
    fn a_captured_var_of_a_recursive_record_reports_only_the_recursion() {
        // `A` contains itself: E0024. Classifying the captured `var y: A` meets `A` while it is being examined and stops
        // there (not function-free), so no capability-derivation budget is exhausted and no second diagnostic appears.
        let src = "record A { n: Int, a: A }\n\
            fn mk(v: A) -> fn() -> Int {\n    var y = v\n    return fn() -> Int { return y.n }\n}\nfn main() {}\n";
        let (_, p) = pura_parser::parse_source("t.pr", src);
        assert!(!p.diagnostics.has_errors());
        let mut a = Analyzer::new(
            pura_diagnostics::DEFAULT_DIAGNOSTIC_BUDGET,
            crate::generics::GenericsLimits::DEFAULT,
        );
        a.run(&p.program);
        let ids = a.diags.semantic_ids();
        assert!(ids.iter().any(|i| i == "semantic:E0024"), "{ids:?}");
        assert!(!ids.iter().any(|i| i == "semantic:E0031"), "{ids:?}");
        assert!(!ids.iter().any(|i| i == "semantic:E0032"), "{ids:?}");
        // The work is proportional to the definition (a handful of units), far below the budget.
        assert!(
            a.caps_work < 64,
            "capability-derivation work {}",
            a.caps_work
        );
    }

    #[test]
    fn a_second_captured_var_of_the_same_recursive_record_reports_nothing_more() {
        // The second binding finds `A` already classified; the memoized result keeps its "recursive" mark, so neither
        // binding adds a diagnostic to the program's E0024.
        let src = "record A { n: Int, a: A }\n\
            fn mk(v: A, w: A) -> fn() -> Int {\n    var y = v\n    var z = w\n    return fn() -> Int { return y.n + z.n }\n}\nfn main() {}\n";
        let (_, p) = pura_parser::parse_source("t.pr", src);
        assert!(!p.diagnostics.has_errors());
        let mut a = Analyzer::new(
            pura_diagnostics::DEFAULT_DIAGNOSTIC_BUDGET,
            crate::generics::GenericsLimits::DEFAULT,
        );
        a.run(&p.program);
        let ids = a.diags.semantic_ids();
        assert!(ids.iter().any(|i| i == "semantic:E0024"), "{ids:?}");
        assert!(
            !ids.iter()
                .any(|i| i == "semantic:E0032" || i == "semantic:E0031"),
            "{ids:?}"
        );
    }
}

#[cfg(test)]
mod prelude_tests {
    //! Intrinsic `Option`/`Result`: availability, shadowing, demand materialization, constructor shorthand and
    //! expected-type completion (with its exact inference charge).
    use super::*;

    fn run(src: &str) -> TestRun {
        let (_, p) = pura_parser::parse_source("t.pr", src);
        assert!(
            !p.diagnostics.has_errors(),
            "{:?}",
            p.diagnostics.semantic_ids()
        );
        analyze_for_test(&p.program, crate::generics::GenericsLimits::DEFAULT)
    }

    fn ids(src: &str) -> Vec<String> {
        run(src).diagnostics.semantic_ids()
    }

    fn model(src: &str) -> SemanticModel {
        let (_, p) = pura_parser::parse_source("t.pr", src);
        assert!(!p.diagnostics.has_errors());
        let a = analyze(&p.program);
        assert!(
            !a.diagnostics.has_errors(),
            "{:?}",
            a.diagnostics.semantic_ids()
        );
        a.model.expect("model")
    }

    #[test]
    fn an_unused_prelude_is_registered_after_user_enums_and_not_emitted() {
        let m = model("enum Opt<T> { None, Some(T) }\nfn main() { print(Opt::Some(1)) }\n");
        let names: Vec<&str> = m.generic_enums().iter().map(|d| d.name.as_str()).collect();
        assert_eq!(names, vec!["Opt", "Option", "Result"]);
        assert_eq!(
            (0..3)
                .map(|g| m.generic_enum_emitted(g))
                .collect::<Vec<_>>(),
            vec![true, false, false]
        );
    }

    #[test]
    fn only_the_used_prelude_enum_is_emitted() {
        let m = model("fn f() -> Result<Int, Bool> { return Ok(1) }\nfn main() { print(f()) }\n");
        assert!(!m.generic_enum_emitted(0), "Option is unused");
        assert!(m.generic_enum_emitted(1), "Result is used");
    }

    #[test]
    fn a_type_used_only_in_a_generic_signature_is_emitted() {
        let m = model("fn wrap<T>(x: T) -> Option<T> { return Some(x) }\nfn main() {}\n");
        assert!(m.generic_enum_emitted(0));
        assert!(!m.generic_enum_emitted(1));
    }

    #[test]
    fn a_top_level_declaration_shadows_the_prelude_name_and_is_reported() {
        // A user `Result` replaces the prelude one (and hides `Ok`/`Err`); the warning names it.
        let got = ids("enum Result { A, B }\nfn main() { print(Result::A) }\n");
        assert_eq!(got, vec!["semantic:E0041".to_string()]);
        let m = model("enum Result { A, B }\nfn main() { print(Result::A) }\n");
        assert_eq!(
            m.generic_enums()
                .iter()
                .map(|d| d.name.as_str())
                .collect::<Vec<_>>(),
            vec!["Option"]
        );
        // `Ok` is hidden with its type: it resolves to nothing.
        let got = ids("enum Result { A, B }\nfn main() { print(Ok(1)) }\n");
        assert_eq!(
            got,
            vec!["semantic:E0041".to_string(), "semantic:E0007".to_string()]
        );
    }

    #[test]
    fn a_user_function_named_like_a_shorthand_keeps_its_meaning() {
        let got = ids("fn Some(x: Int) -> Int { return x }\nfn main() { print(Some(1) + 1) }\n");
        assert_eq!(got, vec!["semantic:E0041".to_string()]);
    }

    #[test]
    fn a_local_binding_shadows_a_shorthand_lexically() {
        assert!(ids("fn main() {\n    let None = 3\n    print(None + 1)\n}\n").is_empty());
        // A local of a non-function type in call position is not callable (inherited rule), never the prelude.
        assert_eq!(
            ids("fn main() {\n    let Some = 3\n    print(Some(1))\n}\n"),
            vec!["semantic:E0007".to_string()]
        );
    }

    #[test]
    fn a_nullary_shorthand_without_an_expected_type_is_not_inferred() {
        assert_eq!(
            ids("fn main() {\n    let x = None\n    print(1)\n}\n"),
            vec!["semantic:E0031".to_string()]
        );
    }

    #[test]
    fn shorthands_take_no_type_arguments() {
        assert_eq!(
            ids("fn main() { print(Some::<Int>(1)) }\n"),
            vec!["semantic:E0031".to_string()]
        );
    }

    #[test]
    fn completion_never_overrides_a_payload_fixed_argument() {
        // `Some(true)` is `Option<Bool>`; the annotation `Option<Int>` does not change it — a mismatch.
        assert_eq!(
            ids("fn main() {\n    let x: Option<Int> = Some(true)\n    print(1)\n}\n"),
            vec!["semantic:E0010".to_string()]
        );
        // Here completion does run (`T` is unfixed) while the payload fixes `E = Bool`: the expected `E = Int` must not
        // replace it, so the value is `Result<Int, Bool>` and the annotation mismatches.
        assert_eq!(
            ids("fn main() {\n    let x: Result<Int, Int> = Err(true)\n    print(1)\n}\n"),
            vec!["semantic:E0010".to_string()]
        );
    }

    #[test]
    fn a_constructor_fixed_by_its_payloads_keeps_the_inherited_path() {
        // With and without an expected type, a payload-fixed constructor costs the same inference work: it never takes
        // the completion path (which charges extra work and resolves the expected type first), so programs written
        // before completion existed are typed — and interned — exactly as before.
        let with_expected = run("enum Opt<T> { None, Some(T) }\nfn f() -> Opt<Int> { return Opt::Some(1) }\nfn main() {}\n");
        let without = run("enum Opt<T> { None, Some(T) }\nfn f() -> Opt<Int> {\n    let x = Opt::Some(1)\n    return x\n}\nfn main() {}\n");
        assert!(!with_expected.diagnostics.has_errors() && !without.diagnostics.has_errors());
        assert_eq!(with_expected.infer_work, without.infer_work);
    }

    #[test]
    fn completion_reaches_every_expected_type_position() {
        let src = "record R { o: Option<Int> }\n\
            fn take(o: Option<Int>) -> Int { return 1 }\n\
            fn ret() -> Result<Option<Int>, Bool> { return Ok(None) }\n\
            fn main() {\n\
                let a: Option<Int> = None\n\
                var b: Result<Int, Bool> = Ok(1)\n\
                b = Err(true)\n\
                let r = R { o: None }\n\
                print(take(None) + 1)\n\
                let f = fn(o: Option<Bool>) -> Int { return 1 }\n\
                print(f(None))\n\
                print(a)\n\
                print(b)\n\
                print(r.o)\n\
                print(ret())\n\
            }\n";
        assert!(ids(src).is_empty(), "{:?}", ids(src));
    }

    #[test]
    fn completion_charges_one_inference_unit_per_type_parameter() {
        // The same construction typed with a turbofish and by completion: completion adds exactly `n_params` units
        // of inference work (L8), charged before the expected arguments are read.
        let turbofish = run(
            "fn f() -> Result<Int, Bool> { return Result::<Int, Bool>::Err(true) }\nfn main() {}\n",
        );
        let completed = run("fn f() -> Result<Int, Bool> { return Err(true) }\nfn main() {}\n");
        assert!(!turbofish.diagnostics.has_errors() && !completed.diagnostics.has_errors());
        assert_eq!(completed.infer_work, turbofish.infer_work + 2);
        let opt_t = run("fn f() -> Option<Int> { return Option::<Int>::None }\nfn main() {}\n");
        let opt_c = run("fn f() -> Option<Int> { return None }\nfn main() {}\n");
        assert_eq!(opt_c.infer_work, opt_t.infer_work + 1);
    }

    #[test]
    fn completion_fails_closed_when_the_inference_budget_is_exhausted() {
        let (_, p) = pura_parser::parse_source(
            "t.pr",
            "fn f() -> Result<Int, Bool> { return Err(true) }\nfn main() {}\n",
        );
        // Enough for the plain construction (cost of `Result` + its one argument), not for the completion charge.
        let baseline = run(
            "fn f() -> Result<Int, Bool> { return Result::<Int, Bool>::Err(true) }\nfn main() {}\n",
        );
        let limits = crate::generics::GenericsLimits {
            max_inference_work: baseline.infer_work + 1,
            ..crate::generics::GenericsLimits::DEFAULT
        };
        let r = analyze_for_test(&p.program, limits);
        let got = r.diagnostics.semantic_ids();
        assert!(got.iter().any(|i| i == "semantic:E0031"), "{got:?}");
        assert!(r.diagnostics.has_errors());
    }

    #[test]
    fn enum_constructors_and_record_literals_are_not_constant_expressions() {
        // Previously a top-level `const` with a generic construction or call reached an uncomputed cost table (a
        // compiler panic); now every such initializer is reported, before any generic metadata is consulted.
        for src in [
            "enum Opt<T> { None, Some(T) }\nconst X = Opt::<Int>::None\nfn main() {}\n",
            "record P<T> { a: T }\nconst X = P { a: 1 }\nfn main() {}\n",
            "enum E { A }\nconst X = E::A\nfn main() {}\n",
            "record Q { a: Int }\nconst X = Q { a: 1 }\nfn main() {}\n",
            "const X = None\nfn main() {}\n",
            "fn main() {\n    const X = Some(1)\n}\n",
        ] {
            assert_eq!(ids(src), vec!["semantic:E0020".to_string()], "{src}");
        }
        let got = ids("fn id<T>(x: T) -> T { return x }\nconst X = id(1)\nfn main() {}\n");
        assert!(got.iter().all(|i| i == "semantic:E0020"), "{got:?}");
        assert!(!got.is_empty());
    }
}

#[cfg(test)]
mod open_match_tests {
    //! `match` on open applications of generic enums inside generic bodies: typing, exhaustiveness, recorded payloads.
    use super::*;

    fn ids(src: &str) -> Vec<String> {
        let (_, p) = pura_parser::parse_source("t.pr", src);
        assert!(
            !p.diagnostics.has_errors(),
            "{:?}",
            p.diagnostics.semantic_ids()
        );
        analyze_for_test(&p.program, crate::generics::GenericsLimits::DEFAULT)
            .diagnostics
            .semantic_ids()
    }

    #[test]
    fn a_complete_match_on_an_open_application_is_exhaustive_and_typed() {
        let src = "fn or_else<T>(o: Option<T>, d: T) -> T {\n    return match o {\n        Some(v) => v,\n        None => d,\n    }\n}\nfn main() {}\n";
        assert!(ids(src).is_empty(), "{:?}", ids(src));
    }

    #[test]
    fn a_missing_variant_of_an_open_application_is_reported() {
        let src = "fn f<T>(o: Option<T>) -> Int {\n    return match o {\n        Some(_) => 1,\n    }\n}\nfn main() {}\n";
        assert_eq!(ids(src), vec!["semantic:E0028".to_string()]);
        let src = "fn f<T>(o: Option<Option<T>>) -> Int {\n    return match o {\n        Some(Some(_)) => 1,\n        None => 0,\n    }\n}\nfn main() {}\n";
        assert_eq!(ids(src), vec!["semantic:E0028".to_string()]);
    }

    #[test]
    fn a_payload_binding_has_the_symbolic_payload_type() {
        // `v: T` cannot be returned as `Int`; `Ok(n)` over `Result<Int, E>` binds an `Int`.
        let src = "fn f<T>(o: Option<T>) -> Int {\n    return match o {\n        Some(v) => v,\n        None => 0,\n    }\n}\nfn main() {}\n";
        assert!(
            ids(src).contains(&"semantic:E0029".to_string()),
            "{:?}",
            ids(src)
        );
        let src = "fn g<E>(r: Result<Int, E>) -> Int {\n    return match r {\n        Ok(n) => n + 1,\n        Err(_) => 0,\n    }\n}\nfn main() {}\n";
        assert!(ids(src).is_empty(), "{:?}", ids(src));
    }

    #[test]
    fn open_patterns_record_their_payload_types_for_lowering() {
        let (_, p) = pura_parser::parse_source(
            "t.pr",
            "fn f<T>(o: Option<T>) -> Int {\n    return match o {\n        Some(_) => 1,\n        None => 0,\n    }\n}\nfn main() {}\n",
        );
        let a = analyze(&p.program);
        let m = a.model.expect("model");
        assert_eq!(
            m.open_pattern_payloads.len(),
            1,
            "only the open variant pattern with payloads is recorded"
        );
        let tys = m.open_pattern_payloads.values().next().expect("one entry");
        assert_eq!(tys.len(), 1);
        assert!(matches!(tys[0], Ty::Param(_)), "{tys:?}");
    }

    #[test]
    fn turbofish_calls_give_constructor_arguments_their_parameter_types() {
        let src = "fn or_else<T>(o: Option<T>, d: T) -> T {\n    return match o {\n        Some(v) => v,\n        None => d,\n    }\n}\nfn main() {\n    print(or_else::<String>(None, \"d\"))\n}\n";
        assert!(ids(src).is_empty(), "{:?}", ids(src));
        // Without explicit type arguments the parameter type is not known: the argument is not completed.
        let src = "fn or_else<T>(o: Option<T>, d: T) -> T {\n    return match o {\n        Some(v) => v,\n        None => d,\n    }\n}\nfn main() {\n    print(or_else(None, \"d\"))\n}\n";
        assert!(
            ids(src).contains(&"semantic:E0031".to_string()),
            "{:?}",
            ids(src)
        );
    }
}

#[cfg(test)]
mod try_tests {
    //! The `?` operator, the unused-`Result`/`Option` warning and the `let _` discard.
    use super::*;

    fn ids(src: &str) -> Vec<String> {
        let (_, p) = pura_parser::parse_source("t.pr", src);
        assert!(
            !p.diagnostics.has_errors(),
            "{:?}",
            p.diagnostics.semantic_ids()
        );
        analyze_for_test(&p.program, crate::generics::GenericsLimits::DEFAULT)
            .diagnostics
            .semantic_ids()
    }

    const GET: &str = "fn get() -> Result<Int, Int> { return Ok(1) }\n";

    #[test]
    fn try_has_the_success_payload_type() {
        let src = format!("{GET}fn f() -> Result<Bool, Int> {{\n    let v: Int = get()?\n    return Ok(v == 1)\n}}\nfn main() {{}}\n");
        assert!(ids(&src).is_empty(), "{:?}", ids(&src));
        let src = format!("{GET}fn f() -> Result<Bool, Int> {{\n    let v: Bool = get()?\n    return Ok(v)\n}}\nfn main() {{}}\n");
        assert_eq!(ids(&src), vec!["semantic:E0010".to_string()]);
    }

    #[test]
    fn each_incompatible_context_is_reported_once_with_its_code() {
        for (src, code) in [
            (format!("{GET}fn main() {{\n    let v = get()?\n}}\n"), "semantic:E0035"),
            (format!("{GET}fn f() -> Option<Int> {{\n    return Some(get()?)\n}}\nfn main() {{}}\n"), "semantic:E0035"),
            (format!("{GET}fn f() -> Result<Int, Bool> {{\n    return Ok(get()?)\n}}\nfn main() {{}}\n"), "semantic:E0035"),
            ("fn f() -> Result<Int, Int> {\n    return Ok(1?)\n}\nfn main() {}\n".to_string(), "semantic:E0034"),
        ] {
            assert_eq!(ids(&src), vec![code.to_string()], "{src}");
        }
    }

    #[test]
    fn try_inside_a_closure_checks_the_closure_return_type() {
        let ok = format!("{GET}fn main() {{\n    let g = fn() -> Result<Int, Int> {{ return Ok(get()? + 1) }}\n    print(g())\n}}\n");
        assert!(ids(&ok).is_empty(), "{:?}", ids(&ok));
        // The enclosing function returns `Result<…, Int>`, but the closure returns `Unit`: rejected.
        let bad = format!("{GET}fn f() -> Result<Int, Int> {{\n    let g = fn() {{ let v = get()? }}\n    return Ok(1)\n}}\nfn main() {{}}\n");
        assert_eq!(ids(&bad), vec!["semantic:E0035".to_string()]);
    }

    #[test]
    fn the_error_type_must_be_identical_in_generic_bodies() {
        let ok = "fn f<E>(r: Result<Int, E>) -> Result<Bool, E> {\n    return Ok(r? == 1)\n}\nfn main() {}\n";
        assert!(ids(ok).is_empty(), "{:?}", ids(ok));
        let bad = "fn f<E, F>(r: Result<Int, E>) -> Result<Int, F> {\n    return Ok(r?)\n}\nfn main() {}\n";
        assert_eq!(ids(bad), vec!["semantic:E0035".to_string()]);
    }

    #[test]
    fn the_propagation_target_is_recorded_for_lowering() {
        let (_, p) = pura_parser::parse_source(
            "t.pr",
            "fn get() -> Option<Int> { return None }\nfn f() -> Option<Bool> {\n    return Some(get()? == 1)\n}\nfn main() {}\n",
        );
        let m = analyze(&p.program).model.expect("model");
        assert_eq!(m.try_returns.len(), 1);
        let ret = *m.try_returns.values().next().expect("one");
        assert!(matches!(ret, Ty::Instance(_)), "{ret:?}");
    }

    #[test]
    fn an_unused_fallible_value_warns_and_a_discard_does_not() {
        let src = format!("{GET}fn main() {{\n    get()\n}}\n");
        assert_eq!(ids(&src), vec!["semantic:E0036".to_string()]);
        let src = format!("{GET}fn main() {{\n    let _ = get()\n    let _ = get()\n}}\n");
        assert!(ids(&src).is_empty(), "{:?}", ids(&src));
        // A user type named `Result` is not the prelude type: no warning.
        let src = "enum Result { A }\nfn get() -> Result { return Result::A }\nfn main() {\n    get()\n}\n";
        assert_eq!(ids(src), vec!["semantic:E0041".to_string()]);
        // Other expression statements are unaffected.
        assert!(ids("fn one() -> Int { return 1 }\nfn main() {\n    one()\n}\n").is_empty());
    }

    #[test]
    fn a_discard_keeps_the_inherited_binding_meaning() {
        // `_` stays readable; `var _` and parameters keep the redeclaration rule.
        assert!(ids("fn main() {\n    let _ = 1\n    let _ = 2\n    print(_)\n}\n").is_empty());
        assert_eq!(
            ids("fn main() {\n    var _ = 1\n    var _ = 2\n}\n"),
            vec!["semantic:E0021".to_string()]
        );
        assert_eq!(
            ids("fn f(_: Int, _: Int) {}\nfn main() {}\n"),
            vec!["semantic:E0021".to_string()]
        );
    }
}

#[cfg(test)]
mod a4_single_unit_tests {
    use super::*;

    fn sema_ids(src: &str) -> Vec<String> {
        let (_, parsed) = pura_parser::parse_source("t.pr", src);
        assert!(
            !parsed.diagnostics.has_errors(),
            "{:?}",
            parsed.diagnostics.semantic_ids()
        );
        analyze(&parsed.program).diagnostics.semantic_ids()
    }

    #[test]
    fn an_import_in_single_unit_analysis_is_rejected_not_ignored() {
        // Each import is reported (E0052); the names it would bind are then unresolved by the ordinary checks.
        let ids =
            sema_ids("import geo.shapes\nfrom geo import area\nfn main() { print(area(1)) }\n");
        assert_eq!(
            ids.iter().filter(|d| *d == "semantic:E0052").count(),
            2,
            "{ids:?}"
        );
        assert!(ids.iter().any(|d| d != "semantic:E0052"), "{ids:?}");
    }

    #[test]
    fn a_single_module_that_shadows_the_prelude_types_never_meets_their_intrinsic_values() {
        // In one module, natives are the only source of intrinsic prelude values, and the shadowing
        // module cannot call them, so E0050 cannot trigger; the diagnostics are exactly the A3 ones.
        let ids = sema_ids(
            "record Option { v: Int }\nenum Result { A }\nrecord Error { c: Int }\n\
             fn main() {\n    let o = Option { v: 1 }\n    print(o.v)\n}\n",
        );
        assert!(!ids.iter().any(|d| d == "semantic:E0050"), "{ids:?}");
        assert_eq!(
            ids.iter().filter(|d| *d == "semantic:E0041").count(),
            3,
            "{ids:?}"
        );
    }

    #[test]
    fn pub_items_in_a_single_unit_are_analyzed_like_private_ones() {
        // Visibility has no effect inside one module; a `pub` program behaves exactly like its unmarked twin.
        let a = sema_ids("pub fn f() -> Int {\n  return 1\n}\nfn main() { print(f()) }\n");
        let b = sema_ids("fn f() -> Int {\n  return 1\n}\nfn main() { print(f()) }\n");
        assert_eq!(a, b);
        assert!(a.is_empty(), "{a:?}");
    }
}
