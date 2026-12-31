//! Bytecode model and instruction contracts for the Milestone 0 subset of Pura-Lang.
//!
//! This is **M0.3 step 2**: the in-memory representation of a compiled module — the instruction
//! set, the constant pool, and the versioned-format identity — together with the contracts each
//! carries. It defines *what a module is*, not how it is produced (lowering = step 4/5), encoded
//! (step 6), verified (step 7), or executed (the VM, crate `pura-vm`).
//!
//! Design (MILESTONE_0 §7). Classification: **[C]** normative contract · **[EI]** initial
//! strategy · **[OF]** future optimization.
//!
//! - **[C]** Register-based model; registers are **frame-relative** (`Reg`). A `Move` copies a
//!   value and is **not** an ownership transfer (for a reference-counted value the runtime
//!   increments the count — M0.4).
//! - **[C]** Values live in a tagged union at runtime; a **constant pool** holds the compile-time
//!   constants. The pool stores the **serialized** constant form (plain `i64`, `f64` bits, exact
//!   UTF-8), which is distinct from the runtime value representation and its reference counting
//!   (M0.4).
//! - **[C]** A versioned **format identity** (magic + format version) distinct from the language
//!   version, the edition, and the compiler version.
//! - **[EI]** The exact opcode set below is the initial M0 strategy; operators that reduce to
//!   existing instructions get **no** dedicated opcode (e.g. `&&`/`||` short-circuit lowers to
//!   conditional jumps). Integer and float arithmetic are distinct because their semantics differ
//!   (checked overflow vs. IEEE-754), not for convenience.
//! - This crate has **no frontend dependency** (only `std`), so the future `pura-vm` can consume
//!   it without depending on the lexer/parser/sema (MILESTONE_0 §12).

use std::collections::HashMap;

pub mod encode;
pub use encode::{
    decode, decode_with_limits, encode, DecodeError, DecodeLimits, EncodeError,
    DEFAULT_CAPTURES_PER_CLOSURE, DEFAULT_FUNCTION_TYPE_PARAMS, MAX_FORMAT_FIELD,
    MAX_SUPPORTED_CAPTURES_PER_CLOSURE, MAX_SUPPORTED_FUNCTION_TYPE_PARAMS,
    MAX_SUPPORTED_INSTANTIATION_DEPTH, MAX_SUPPORTED_TYPE_PARAMS_PER_DECL,
};

pub mod verify;
pub use verify::{
    first_generic_construct, verify, verify_with_limits, HandleTypeSig, InlineScalar, NTy,
    NativeArity, NativeRegistry, NativeRet, NativeSig, ParamSig, ResolverBuildError, TypeResolver,
    ValTy, Verified, VerifyError, VerifyLimits, VmObligation,
    MAX_SUPPORTED_CAPABILITY_DERIVATION_WORK, MAX_SUPPORTED_CLEANUP_DEPTH,
    MAX_SUPPORTED_DISTINCT_INSTANTIATIONS, MAX_SUPPORTED_FIXPOINT_WORK,
    MAX_SUPPORTED_FUNCTION_INSTANTIATIONS, MAX_SUPPORTED_GENERIC_METADATA_BYTES,
    MAX_SUPPORTED_STATE_ENTRIES, MAX_SUPPORTED_SUBSTITUTION_WORK, MAX_SUPPORTED_TOTAL_INSTRUCTIONS,
    MAX_SUPPORTED_TYPE_EXPR_NODES,
};
/// A hand-built test module with the imports (format v13) that `reg` requires for the natives it calls: the module
/// itself when it already has them (no copy), otherwise a copy that has them (no imports when it calls an index the
/// registry does not have).
#[cfg(test)]
pub(crate) fn test_imported<'m>(
    m: &'m BytecodeModule,
    reg: &NativeRegistry,
) -> std::borrow::Cow<'m, BytecodeModule> {
    let imports = Imports::required(m, reg).unwrap_or_default();
    if imports == m.imports {
        return std::borrow::Cow::Borrowed(m);
    }
    let mut m = m.clone();
    m.imports = imports;
    std::borrow::Cow::Owned(m)
}
mod catalog;
mod imports;
pub use imports::{
    ContractId, HandleImport, ImportError, Imports, NativeImport, ValueTypeImport,
    MAX_HANDLE_IMPORTS, MAX_IMPORT_NAME_BYTES, MAX_NATIVE_IMPORTS, MAX_TYPE_IMPORTS,
    MAX_VALUE_TYPE_IMPORTS,
};
mod function_free;
mod regmap;
mod verify_generic;

#[cfg(test)]
mod function_tests;
#[cfg(test)]
mod resolver_fault_tests;
#[cfg(test)]
mod v6_tests;

// ---- Versioned format identity (MILESTONE_0 §7) ----------------------------------------

/// Magic bytes at the start of an encoded module (step 6 will write these). `P U R b` =
/// "Pura bytecode". **[C]**
pub const MAGIC: [u8; 4] = *b"PURb";

/// Version of the **bytecode container format** (encoding/layout). It is independent of, and must
/// not be confused with, the **language version**, the **edition**, and the **compiler version**
/// (MILESTONE_0 §7): the same language version may emit different format versions over time, and a
/// verifier rejects an incompatible format version. **[C]**
///
/// **v2 (ADR-0025):** carried authoritative per-function signatures (`params`/`ret` [`TypeTag`]s).
///
/// **v3 (Alpha Batch 02):** added a **type-definition section** (records/enums)
/// between the constant pool and the function table, for composite types.
///
/// **v4 (Alpha Batch 03, A1.3 generics):** generalizes the type-definition
/// section to generic `TypeDefV4` (type-parameter bounds + open `TypeExpr` slots), inserts a canonical
/// **module instance table** (closed canonical instantiations) between the type-definition section and
/// the function table, extends `FunctionChunk` with generic parameters + a function-owned
/// open-`TypeExpr` table, changes the `Call`/`NewRecord`/`NewEnum` operand encodings, and appends the
/// `ValueEq`/`ValueCmp` opcodes.
///
/// **v5 (Alpha Batch 04, functions):** generalizes the instance table to a **closed type table** whose
/// entries are either instances or structural function types ([`ClosedEntry`]), adds the `Func` type
/// expression, gives every `FunctionChunk` an explicit kind (plain function or closure body) and a
/// capture-slot list, and appends opcodes 26–33 (`MakeFunc`, `MakeClosure`, `CallIndirect`, `GetCapture`,
/// `CellNew`, `CellGet`, `CellSet`, `LoadSelf`). The active pipeline accepts **only v5** and rejects every
/// earlier version (`UnsupportedVersion`); there is no dual runtime. Historical layouts are preserved in
/// Git; previously accepted source programs recompile to v5.
///
/// **v6 (Alpha, errors and resources):** adds the `Error` and `Handle` primitive leaves, an intrinsic marker on
/// the prelude enum definitions (type-definition kind `2`), module-relative native return shapes, and appends
/// opcodes 34–37 (`CleanupPushClosure`, `CleanupPushDispose`, `CleanupRun`, `ErrAppend`).
///
/// **v7 (calling convention: overlapping register windows):** the byte layout and instruction set are v6's; the
/// **calling convention** changes. A callee's register window starts at its caller's argument window (`Call`'s and
/// `CallIndirect`'s `base`): the arguments are not copied, the callee's parameters *are* those registers. Consequently,
/// after a `Call` or `CallIndirect` with argument window base `b`, every caller register `>= b` is **invalidated**
/// except the call's result register, until it is written again; the verifier rejects a read of an invalidated
/// register ([`VerifyError::ReadAfterCallWindow`]). `CallNative` is unaffected. A v6 module may read such registers (v6
/// copied the arguments and left the caller's window intact), so v6 is **not** reinterpreted: the active pipeline
/// is not reinterpreted.
///
/// **v8 (collections and weak references):** v7's layout, calling convention and instructions, plus the type tags
/// `0x0C..=0x0F` (`List<E>`, `Map<K, V>`, `Set<T>`, `Weak<T>`; the argument count is implied by the tag), the closed
/// type-table kind `0x02` (a collection or weak type), and opcodes 38–47 (`CollNew`, `CollExtend`, `IndexGet`,
/// `IndexSet`, `Len`, `IterInit`, `IterNext`, `MakeWeak`, `Upgrade`, `CallNativeT`). Existing encodings are unchanged
/// byte for byte. The active pipeline accepts **only v8** and rejects every earlier version (`UnsupportedVersion`);
/// there is no dual runtime: a v7 module is recompiled.
///
/// **v11:** v10 plus the map match instruction (opcode 53, [`Instr::MapMatch`]). Existing encodings are
/// unchanged byte for byte; a v10 module is refused by version (it is recompiled).
///
/// **v12:** v11 plus the typed map index write (opcode 54, [`Instr::MapSetInt`]). Existing encodings are
/// unchanged byte for byte; a v11 module is refused by version (it is recompiled).
///
/// **v13 (native identity):** v12 plus the **imports** section between the closed type table and the function table
/// ([`Imports`]): for every native index the module calls, the qualified name and contract version it expects there,
/// and the same for every catalog handle type it relies on. Verification binds them to the host registry's identities
/// before any instruction runs. Instruction encodings are unchanged byte for byte; a v12 module is refused by version
/// (it is recompiled). Format 13 also adds the integer bit operation (opcode 55, [`Instr::IntBits`]); no earlier
/// opcode's encoding changes.
pub const BYTECODE_FORMAT_VERSION: u16 = 13;

// ---- Strongly-typed indices ------------------------------------------------------------

/// A frame-relative register index. **[C]** registers are relative to the current call frame.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct Reg(pub u32);

/// An index into a module's constant pool.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct ConstIdx(pub u32);

/// An index into a module's function table (a Pura function).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct FuncIdx(pub u32);

/// An index into the native-function registry (resolved/validated at runtime — M0.4; the bytecode
/// never stores Rust pointers, MILESTONE_0 §9).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct NativeIdx(pub u32);

/// An offset into a function's instruction vector (a jump target). Resolved at lowering (step 5).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct CodeOffset(pub u32);

// ---- Shared index-range predicates -----------------------------------------------------
//
// The **single source** of same-module index validity, used by both the decoder's lightweight
// well-formedness check (step 6) and the verifier's structural pass (step 7), so the two never
// diverge on what "in range" means.

/// True if `k` indexes into a constant pool of `n_consts` entries.
#[must_use]
pub fn const_in_range(k: ConstIdx, n_consts: usize) -> bool {
    (k.0 as usize) < n_consts
}

/// True if `f` indexes into a function table of `n_funcs` functions.
#[must_use]
pub fn func_in_range(f: FuncIdx, n_funcs: usize) -> bool {
    (f.0 as usize) < n_funcs
}

/// True if `target` indexes into a code vector of `code_len` instructions.
#[must_use]
pub fn offset_in_range(target: CodeOffset, code_len: usize) -> bool {
    (target.0 as usize) < code_len
}

// ---- Constant pool ---------------------------------------------------------------------

/// The bit pattern of an `f64` constant. Equality and hashing are by **bit representation**, not
/// numeric value, so `+0.0` and `-0.0` are distinct constants and `NaN` payloads are preserved
/// (MILESTONE_0 §3; approved constant-pool contract). This is deliberately *not* `f64`'s
/// `PartialEq` (which makes `+0.0 == -0.0` and `NaN != NaN`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FloatBits(pub u64);

impl FloatBits {
    #[must_use]
    pub fn from_f64(v: f64) -> Self {
        FloatBits(v.to_bits())
    }
    #[must_use]
    pub fn to_f64(self) -> f64 {
        f64::from_bits(self.0)
    }
}

/// A compile-time constant, in its **serialized** form (distinct from the runtime value + RC).
/// Equality/hashing is exact: `Int` by value, `Float` by bit pattern, `Str` by exact UTF-8
/// content (no Unicode normalization), `Bool`/`Unit` trivially.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Const {
    Int(i64),
    Float(FloatBits),
    Str(String),
    Bool(bool),
    Unit,
}

/// A deduplicated, indexed pool of constants. Interning returns a stable [`ConstIdx`]; equal
/// constants (by the exact equality above) share one entry.
#[derive(Clone, Debug, Default)]
pub struct ConstPool {
    entries: Vec<Const>,
    index: HashMap<Const, ConstIdx>,
}

impl ConstPool {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Interns `c`, returning its index. Deduplicates by exact equality (floats by bits, so
    /// `+0.0` and `-0.0` get distinct indices).
    pub fn intern(&mut self, c: Const) -> ConstIdx {
        if let Some(&idx) = self.index.get(&c) {
            return idx;
        }
        let idx = ConstIdx(self.entries.len() as u32);
        self.entries.push(c.clone());
        self.index.insert(c, idx);
        idx
    }

    #[must_use]
    pub fn get(&self, idx: ConstIdx) -> Option<&Const> {
        self.entries.get(idx.0 as usize)
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Constants in index order (deterministic).
    #[must_use]
    pub fn entries(&self) -> &[Const] {
        &self.entries
    }

    /// Rebuilds a pool from a list of constants (used by decoding). Interning order is preserved,
    /// so a pool produced by the encoder (already deduplicated) round-trips to identical indices.
    #[must_use]
    pub fn from_entries(entries: Vec<Const>) -> Self {
        let mut pool = ConstPool::new();
        for c in entries {
            pool.intern(c);
        }
        pool
    }
}

// ---- Instruction set -------------------------------------------------------------------

/// A binary numeric operation. The semantics are fixed at execution (M0.4): integer ops are
/// **checked** (overflow / divide-by-zero → a controlled Pura panic, MILESTONE_0 §3); float ops
/// are IEEE-754.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NumBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

/// A bitwise or shift operation on `Int` (i64, two's complement): the sub-operation of [`Instr::IntBits`]. Wire values
/// `0..=5`; any other is rejected at decode.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum IntBitsOp {
    /// `a & b`.
    And,
    /// `a | b`.
    Or,
    /// `a ^ b`.
    Xor,
    /// `a << b`: bits shifted out are discarded (no overflow check). `b` must be in `0..=63`.
    Shl,
    /// `a >> b`: arithmetic shift (the sign bit is replicated). `b` must be in `0..=63`.
    Shr,
    /// `a >>> b`: logical shift (zeros are shifted in; the result is the bit pattern read as an `Int`). `b` must be in
    /// `0..=63`.
    UShr,
}

impl IntBitsOp {
    /// Every operation, in wire order.
    pub const ALL: [IntBitsOp; 6] = [
        IntBitsOp::And,
        IntBitsOp::Or,
        IntBitsOp::Xor,
        IntBitsOp::Shl,
        IntBitsOp::Shr,
        IntBitsOp::UShr,
    ];

    /// The wire byte.
    #[must_use]
    pub const fn to_byte(self) -> u8 {
        match self {
            IntBitsOp::And => 0,
            IntBitsOp::Or => 1,
            IntBitsOp::Xor => 2,
            IntBitsOp::Shl => 3,
            IntBitsOp::Shr => 4,
            IntBitsOp::UShr => 5,
        }
    }

    /// The operation for a wire byte, or `None`.
    #[must_use]
    pub const fn from_byte(b: u8) -> Option<IntBitsOp> {
        Some(match b {
            0 => IntBitsOp::And,
            1 => IntBitsOp::Or,
            2 => IntBitsOp::Xor,
            3 => IntBitsOp::Shl,
            4 => IntBitsOp::Shr,
            5 => IntBitsOp::UShr,
            _ => return None,
        })
    }

    /// Whether the operation is a shift (its right operand is a count that must be in `0..=63`).
    #[must_use]
    pub const fn is_shift(self) -> bool {
        matches!(self, IntBitsOp::Shl | IntBitsOp::Shr | IntBitsOp::UShr)
    }
}

/// A comparison producing a `Bool`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CmpOp {
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
}

/// A single instruction. Operands are register / constant / function / offset indices; the exact
/// byte encoding is step 6. Each instruction's contract (operands, register effects,
/// preconditions, possible failures) is on its variant.
///
/// A `Move` is **not** an ownership transfer. Jump targets are instruction indices within the same
/// function. Arithmetic is split `Int`/`Float` because the two have different semantics.
///
/// No longer `Copy` (bytecode v3): the composite constructor/match instructions carry register/arm
/// vectors. Instructions are cloned explicitly where an owned copy is needed.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Instr {
    /// `dst := consts[k]`. Pre: `k` is a valid pool index. Writes `dst`.
    LoadConst { dst: Reg, k: ConstIdx },
    /// `dst := src` (copy). Not an ownership transfer; the runtime adjusts reference counts for
    /// heap values (M0.4). Pre: `src` initialized. Writes `dst`.
    Move { dst: Reg, src: Reg },

    /// `dst := a <op> b` on `Int` (i64). Failure: checked overflow / divide-by-zero → controlled
    /// Pura panic at runtime. Pre: `a`, `b` are `Int`. Writes `dst`.
    IntArith {
        op: NumBinOp,
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    /// `dst := a <op> b` on `Float` (IEEE-754 binary64). Pre: `a`, `b` are `Float`. Writes `dst`.
    FloatArith {
        op: NumBinOp,
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    /// `dst := -a` on `Int` (checked: `-i64::MIN` overflows → controlled panic). Writes `dst`.
    NegInt { dst: Reg, a: Reg },
    /// `dst := a <op> b` on `Int` (format 13; opcode 55): a bitwise operation (`&`, `|`, `^`) or a shift (`<<`, `>>`
    /// arithmetic, `>>>` logical) with the semantics of [`ops::int_bits`]. Failure: a shift count outside `0..=63` →
    /// controlled Pura panic at runtime. Pre: `a`, `b` are `Int`. Writes `dst` (an `Int`) only on success. The bitwise
    /// complement `~a` is `a ^ -1` (no unary opcode).
    IntBits {
        op: IntBitsOp,
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    /// `dst := -a` on `Float`. Writes `dst`.
    NegFloat { dst: Reg, a: Reg },
    /// `dst := !a` on `Bool`. Writes `dst`.
    Not { dst: Reg, a: Reg },

    /// `dst := (a <op> b) : Bool`, numeric comparison on `Int`. Writes `dst`.
    IntCmp { op: CmpOp, dst: Reg, a: Reg, b: Reg },
    /// `dst := (a <op> b) : Bool`, numeric comparison on `Float` (NaN per IEEE-754). Writes `dst`.
    FloatCmp { op: CmpOp, dst: Reg, a: Reg, b: Reg },
    /// `dst := (a == b)` or `(a != b)` on `Bool`. Writes `dst`.
    BoolEq { ne: bool, dst: Reg, a: Reg, b: Reg },
    /// `dst := (a == b)` or `(a != b)` on `String` (exact content). Writes `dst`.
    StrEq { ne: bool, dst: Reg, a: Reg, b: Reg },

    /// Unconditional jump to `target` (instruction index). Pre: `target` in range.
    Jump { target: CodeOffset },
    /// If `cond` (a `Bool`) is false, jump to `target`. Lowers `if`/`while` and `&&`/`||`
    /// short-circuit. Pre: `cond` is `Bool`, `target` in range.
    JumpIfFalse { cond: Reg, target: CodeOffset },

    /// Call Pura function `func`: arguments occupy registers `[base, base + argc)`, the result is
    /// written to `dst`. **[C]** calling convention. Pre: arity matches, args initialized.
    ///
    /// v4 (A1.3): `targs` are the generic type arguments at this call site, scoped to the **caller's**
    /// generic parameters. `targs.len()` must equal `funcs[func].generic_params.len()` (`0` for a
    /// non-generic callee). Each `targs[j]` is discharged against the callee's bound `generic_params[j]`.
    Call {
        func: FuncIdx,
        base: Reg,
        argc: u16,
        dst: Reg,
        targs: Vec<TypeExpr>,
    },
    /// Call native function `native` via the generic native-call path (RFC-0019); same convention
    /// as `Call`. The native identity is resolved/validated at runtime (no Rust pointers in the
    /// bytecode).
    CallNative {
        native: NativeIdx,
        base: Reg,
        argc: u16,
        dst: Reg,
    },
    /// Return from the current function with the value in `src`, or `Unit` when `None`.
    Return { src: Option<Reg> },

    // ---- Composite types (bytecode v3; A1.1–A1.2) --------------------------------------------
    /// `dst := Record<ty>{ fields[0]=f0, … }`. Constructs a record value from `field_regs` (in
    /// declaration order). v4 (A1.3): `ty` is a [`TypeRef`] — `Instance(i)` names a closed canonical
    /// module instance directly; `Open(e)` names this function's `type_exprs[e]`, resolved against the
    /// activation's `tenv` at runtime. Pre: the resolved instance's base is a record; `field_regs.len()`
    /// equals its field count; each field reg's type matches the substituted field type. Writes `dst`.
    NewRecord {
        dst: Reg,
        ty: TypeRef,
        field_regs: Vec<Reg>,
    },
    /// `dst := src.field[field_idx]`. Reads a record field. Pre: `src` is a composite of the matching
    /// record type; `field_idx` in range. Writes `dst`.
    GetField { dst: Reg, src: Reg, field_idx: u16 },
    /// `target.field[field_idx] := value` with **copy-on-write** value semantics: the target is
    /// made uniquely owned before the write (a shared value is cloned with a fresh allocation stamp),
    /// so other bindings are unaffected. Pre: `target` is a composite record; `field_idx` in range;
    /// `value` type matches the field.
    SetField {
        target: Reg,
        field_idx: u16,
        value: Reg,
    },
    /// `dst := Enum<ty>::variant(arg_regs…)`. Constructs an enum value. v4 (A1.3): `ty` is a [`TypeRef`]
    /// (see [`Instr::NewRecord`]). Pre: the resolved instance's base is an enum; `variant` in range;
    /// `arg_regs.len()` equals that variant's payload count; each payload reg's type matches the
    /// substituted payload type. Writes `dst`.
    NewEnum {
        dst: Reg,
        ty: TypeRef,
        variant: u16,
        arg_regs: Vec<Reg>,
    },
    /// `dst := tag(src)` — the enum variant index, as an `Int`, for match dispatch. Pre: `src` is an
    /// enum composite. Writes `dst`.
    GetTag { dst: Reg, src: Reg },
    /// `dst := src.payload(variant, slot)`. Extracts a payload component of an enum value. The runtime
    /// **rejects** extraction when `src`'s actual variant tag ≠ `variant` (malformed-bytecode guard).
    /// Pre: `variant`/`slot` in range for the enum type. Writes `dst`.
    GetPayload {
        dst: Reg,
        src: Reg,
        variant: u16,
        slot: u16,
    },
    /// Jump to the arm for `scrutinee`'s enum variant tag: the first `(tag, target)` whose `tag`
    /// matches, else `default`. Pre: `scrutinee` is an enum composite; all targets in range. Does not
    /// write a register (the matched arm binds payloads via `GetPayload`).
    MatchDispatch {
        scrutinee: Reg,
        arms: Vec<(u16, CodeOffset)>,
        default: CodeOffset,
    },
    /// `dst := (a == b)` (or `a != b` when `ne`) by **structural** equality of two composites
    /// (A1.2). Pre: `a` and `b` are composites of the **same** module-local type (verifier), and that type is
    /// `Equatable`. Equality is computed by the single fallible, resource-bounded engine
    /// (`structural_eq` + `EqBudget`); exceeding the work budget is a controlled runtime error for **both**
    /// `==` and `!=`, never a silent result. No allocation-identity shortcut (IEEE `NaN` preserved). Writes
    /// `dst` with a `Bool`.
    CompositeEq { ne: bool, dst: Reg, a: Reg, b: Reg },

    // ---- Generic value-polymorphic ops (bytecode v4; A1.3) -----------------------------------
    /// `dst := (a == b)` (or `a != b` when `ne`) by **value-polymorphic structural** equality
    /// (opcode 24). Operands may be any value type, including a generic `Param`-typed register; the
    /// verifier requires the two operands to have the **same** static type and the operand type to be
    /// `Equatable`. Computed by the single resource-bounded structural-equality engine (IEEE `NaN`
    /// preserved: `NaN ≠ NaN`); exceeding the work budget is a controlled runtime error for both `==`
    /// and `!=`. Writes `dst` with a `Bool`.
    ValueEq { ne: bool, dst: Reg, a: Reg, b: Reg },
    /// `dst := (a <op> b) : Bool` (opcode 25), ordering over `{Int, Float, String}` only. `Int`
    /// signed; `Float` per IEEE-754 (any ordered comparison with `NaN` is false); `String`
    /// lexicographic by Unicode scalar value. The verifier requires both operands to have the **same**
    /// static type and that type to be `Comparable`. Writes `dst` with a `Bool`.
    ValueCmp { op: CmpOp, dst: Reg, a: Reg, b: Reg },

    // ---- Functions and closures (bytecode v5; A2) ----------------------------------------------------
    /// `dst := ` the **plain function value** of `func` (opcode 26) under the type arguments `targs`
    /// (resolved against the current activation's environment). Pre: `func` is a plain function;
    /// `targs.len()` equals its generic-parameter count. The value's identity is (`func`, canonical
    /// closed type-argument ids); its type is the function's signature under those arguments.
    MakeFunc {
        dst: Reg,
        func: FuncIdx,
        targs: Vec<TypeExpr>,
    },
    /// `dst := ` a **new closure instance** (opcode 27) of the closure body `func`, with stored type
    /// environment `targs` and capture operands `caps` (one per capture slot; may be empty). Every
    /// execution allocates a new instance.
    MakeClosure {
        dst: Reg,
        func: FuncIdx,
        targs: Vec<TypeExpr>,
        caps: Vec<Reg>,
    },
    /// Calls the function value in `callee` (opcode 28) with the arguments in `[base, base + argc)`;
    /// the result is written to `base` (the call-window convention). Pre: `callee`'s static type is a
    /// function type with exactly `argc` parameters whose types match the arguments.
    CallIndirect { base: Reg, argc: u16, callee: Reg },
    /// `dst := ` capture slot `idx` of the active closure (opcode 29). Valid only in a closure body.
    GetCapture { dst: Reg, idx: u16 },
    /// `dst := ` a new cell holding `src` (opcode 30), element type `ty`.
    CellNew { dst: Reg, src: Reg, ty: TypeRef },
    /// `dst := ` a copy of the content of the cell in `cell` (opcode 31).
    CellGet { dst: Reg, cell: Reg },
    /// Replaces the content of the cell in `cell` with `src` (opcode 32).
    CellSet { cell: Reg, src: Reg },
    /// `dst := ` the **active callee value** (opcode 33): the plain function value (function, frame type
    /// arguments) in a plain function, or the closure instance being called in a closure body.
    LoadSelf { dst: Reg },
    /// Registers a cleanup entry of the current frame (opcode 34, v6) holding a **new closure instance** of the
    /// zero-parameter closure body `func`, with type environment `targs` and capture operands `caps` (exactly as
    /// `MakeClosure`). The instance is built inside the entry and never exists in a register, so it cannot be
    /// copied, stored, returned or called except by `CleanupRun` or unwinding.
    CleanupPushClosure {
        func: FuncIdx,
        targs: Vec<TypeExpr>,
        caps: Vec<Reg>,
    },
    /// Registers a cleanup entry of the current frame (opcode 35, v6) that disposes the native handle in `handle`
    /// through the disposer of the catalog's handle type `ty`. The type is an operand so the cleanup-shape analysis
    /// knows the entry's kind (the disposer's fallibility) without the register types; the type check then requires
    /// `handle` to hold exactly `Handle(ty)`.
    CleanupPushDispose { handle: Reg, ty: u16 },
    /// Removes the current frame's most recent cleanup entry, then runs it (opcode 36, v6). `dst` receives `Unit`
    /// (infallible entry) or the entry's `Result<Unit, Error>` (fallible entry). `ctx`, when present, holds the
    /// in-flight `Error` recorded as context if the cleanup raises a controlled panic.
    CleanupRun { dst: Reg, ctx: Option<Reg> },
    /// `dst := ` `primary` with `secondary` appended as its next secondary error (opcode 37, v6), subject to the
    /// secondaries and weight limits (an excess is counted as omitted, never silently dropped).
    ErrAppend {
        dst: Reg,
        primary: Reg,
        secondary: Reg,
    },

    // ---- Collections and weak references (bytecode v8; A5) ---------------------------------------------
    /// `dst := ` a new, **empty** collection of type `ty` (opcode 38) whose storage for `reserve` entries is admitted
    /// and allocated before anything else (the construction protocol: no element expression runs before it). Writes
    /// `dst`.
    CollNew { dst: Reg, ty: TypeRef, reserve: u32 },
    /// Appends the register window `[base, base + w)` to the collection in `coll` (opcode 39): `w = count` for a list
    /// or set, `2·count` for a map (key, value interleaved, key first); each entry is applied as a single insertion
    /// (a map keeps the first position of a repeated key and takes the later value; a set ignores a later duplicate),
    /// atomically: all `count ≥ 1` entries or none. Window registers keep their values (they are duplicated).
    CollExtend { coll: Reg, base: Reg, count: u16 },
    /// `dst := coll[key]` (opcode 40): a list element (`key: Int`, out of range → controlled error) or a map value
    /// (absent key → controlled error). Writes `dst`.
    IndexGet { dst: Reg, coll: Reg, key: Reg },
    /// `coll[key] := src` (opcode 41): replaces a list element in range (not structural), or inserts or replaces a
    /// map entry (structural when the key is new).
    IndexSet { coll: Reg, key: Reg, src: Reg },
    /// `dst := ` the number of entries of a list, map or set (opcode 42). Writes `dst` with an `Int`.
    Len { dst: Reg, coll: Reg },
    /// Starts an iteration over `coll` (opcode 43) in `mode` ([`IterMode`]): writes the hidden state window
    /// `[state, state + 3)` (the collection, the position, the generation snapshot), readable only by
    /// [`Instr::IterNext`].
    IterInit {
        state: Reg,
        coll: Reg,
        mode: IterMode,
    },
    /// Advances the iteration in `state` (opcode 44): writes the next value into `dst` (and the second value of an
    /// enumerate or entries iteration into `dst2`) and falls through, or, at the end, releases the state and jumps
    /// to `exit`. A structural change of the collection since `IterInit` is a controlled error.
    IterNext {
        state: Reg,
        dst: Reg,
        dst2: Option<Reg>,
        exit: CodeOffset,
    },
    /// `dst := ` a weak reference to the collection in `src` (opcode 45). Owns no count.
    MakeWeak { dst: Reg, src: Reg },
    /// `dst := ` `Some(collection)` if the weak reference in `src` still names a live object, else `None`
    /// (opcode 46). `ty` names the `Option` instance of the result.
    Upgrade { dst: Reg, src: Reg, ty: TypeRef },
    /// Call a generic native whose return type depends on its arguments (opcode 47): as [`Instr::CallNative`],
    /// with `ret` declaring the return type at this site (checked by the verifier against the native's parametric
    /// signature, never trusted).
    CallNativeT {
        native: NativeIdx,
        base: Reg,
        argc: u16,
        dst: Reg,
        ret: TypeRef,
    },

    // ---- Open upvalues (bytecode v9; experimental) --------------------------------------------------------
    /// `dst := ` the upvalue (an internal reference, the same kind as a cell) of the local `src` of the current frame
    /// (opcode 48), element type `ty`: the frame's existing **open** upvalue for `src` if there is one, else a new one.
    /// While open, the upvalue designates the register itself: the declaring function keeps reading and writing `src`
    /// directly, and every closure holding the upvalue reads and writes the same variable. It is **closed** (its content
    /// becomes a heap copy of the register's value, detached from the register) by [`Instr::UpvalClose`] or when the
    /// frame exits by any path (return, unwinding, run teardown). Marks `src` open for the verifier: until it is closed,
    /// every write to `src` keeps the element type and no call window may cover it.
    UpvalOpen { dst: Reg, src: Reg, ty: TypeRef },
    /// Closes the current frame's open upvalue for the local `reg`, if any (opcode 49): the end of the variable's scope
    /// (a fresh binding per execution of its declaration). Reads nothing; a register that is not open is left as is.
    UpvalClose { reg: Reg },
    /// `dst := ` a copy of the content of the upvalue in capture slot `idx` of the active closure (opcode 50): the
    /// declaring frame's register while the upvalue is open, else its closed content. The slot must be a cell slot.
    GetUpval { dst: Reg, idx: u16 },
    /// Replaces the content of the upvalue in capture slot `idx` of the active closure with a copy of `src`
    /// (opcode 51). The slot must be a cell slot.
    SetUpval { idx: u16, src: Reg },

    // ---- Register-operand collection key operations (format 10; opcode 52) ------------------------------
    /// `dst := coll.op(key)` (opcode 52): a collection member operation with a key, its operands read directly from
    /// `coll` and `key` instead of a native call window. The same operation (same key equality, hashing and ordering,
    /// same key-work and table-work metering, same errors) as the `CallNativeT` of the corresponding catalog member
    /// (`Map.contains_key`, `Set.contains`, `Set.insert`, `Set.remove`; `List.push`, whose `key` is the pushed value);
    /// the result, always inline, is a `Bool` (`Unit` for `List.push`). `coll` and `key` are read and left unchanged
    /// unless `dst` names one of them. If `dst` names neither, its previous content is released before the operation
    /// (set to `false`), where the generic call releases it; if `dst` names `coll` (a temporary receiver) or `key`
    /// (hand-written bytecode only), that operand is released by the result write. The result is written only on
    /// success; after a refusal `dst` holds `false` or the aliased operand (never observed).
    CollKey {
        op: KeyOp,
        dst: Reg,
        coll: Reg,
        key: Reg,
    },

    // ---- Map match (format 11; opcode 53) ---------------------------------------------------------------------
    /// `match map.get(key) { Some(v) => …, None => … }` / the same with `map.remove(key)` (opcode 53), its operands
    /// read directly from `map` and `key` (both left unchanged): the same operation as the `CallNativeT` of the catalog
    /// member (`Map.get` / `Map.remove`: same key equality, hashing, key-work and table-work metering, same removal and
    /// errors) followed by the variant test of its `Option` result, without the `Option` value: the admission of the
    /// `Option` object the member would allocate is still checked (the same refusals under the same limits), but no
    /// object is built. When the key is present, the value (of the inline scalar type `val`: `Unit`, `Bool`, `Int` or
    /// `Float`, which must be the map's value type) is written to `dst` (when present) and execution falls through;
    /// otherwise nothing is written and execution continues at `none`.
    MapMatch {
        op: MapMatchOp,
        map: Reg,
        key: Reg,
        dst: Option<Reg>,
        val: PrimTy,
        none: CodeOffset,
    },

    // ---- Typed map index write (format 12; opcode 54) ----------------------------------------------------------
    /// `map[key] := src` on a `Map<Int, V>` whose value type `V` is the inline scalar `val` (`Unit`, `Bool`, `Int` or
    /// `Float`) (opcode 54): exactly the map case of [`Instr::IndexSet`] (same key equality, hashing, key-work and
    /// table-work metering, same insertion order, replacement in place, accounting and errors). The compiler emits it
    /// only from the receiver's static type; the verifier requires `map` to hold exactly a `Map<Int, val>`, `key` an
    /// `Int` and `src` a `val`. No register is written.
    MapSetInt {
        map: Reg,
        key: Reg,
        src: Reg,
        val: PrimTy,
    },
}

/// The member operation of [`Instr::MapMatch`]. Wire values `0..=1`; any other is rejected at decode.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MapMatchOp {
    /// `Map.get(key)`.
    Get,
    /// `Map.remove(key)`.
    Remove,
}

impl MapMatchOp {
    /// The wire byte.
    #[must_use]
    pub const fn to_byte(self) -> u8 {
        match self {
            MapMatchOp::Get => 0,
            MapMatchOp::Remove => 1,
        }
    }

    /// The operation for a wire byte, or `None`.
    #[must_use]
    pub const fn from_byte(b: u8) -> Option<MapMatchOp> {
        Some(match b {
            0 => MapMatchOp::Get,
            1 => MapMatchOp::Remove,
            _ => return None,
        })
    }
}

/// Whether `t` is a value type [`Instr::MapMatch`] can carry (an inline scalar: `Unit`, `Bool`, `Int`, `Float`).
#[must_use]
pub const fn map_match_val_ok(t: PrimTy) -> bool {
    matches!(t, PrimTy::Unit | PrimTy::Bool | PrimTy::Int | PrimTy::Float)
}

/// The member operation of [`Instr::CollKey`]. Wire values `0..=4`; any other is rejected at decode.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum KeyOp {
    /// `Map.contains_key(key)`.
    MapContainsKey,
    /// `Set.contains(key)`.
    SetContains,
    /// `Set.insert(key)` (true when the key was absent).
    SetInsert,
    /// `Set.remove(key)` (true when the key was present).
    SetRemove,
    /// `List.push(value)` (the `key` operand is the pushed value; the result is `Unit`).
    ListPush,
}

impl KeyOp {
    /// The wire byte.
    #[must_use]
    pub const fn to_byte(self) -> u8 {
        match self {
            KeyOp::MapContainsKey => 0,
            KeyOp::SetContains => 1,
            KeyOp::SetInsert => 2,
            KeyOp::SetRemove => 3,
            KeyOp::ListPush => 4,
        }
    }

    /// The operation for a wire byte, or `None`.
    #[must_use]
    pub const fn from_byte(b: u8) -> Option<KeyOp> {
        Some(match b {
            0 => KeyOp::MapContainsKey,
            1 => KeyOp::SetContains,
            2 => KeyOp::SetInsert,
            3 => KeyOp::SetRemove,
            4 => KeyOp::ListPush,
            _ => return None,
        })
    }

    /// Whether the operation applies to a map (else to a set).
    #[must_use]
    pub const fn on_map(self) -> bool {
        matches!(self, KeyOp::MapContainsKey)
    }

    /// Whether the operation applies to a list (its result is then `Unit`, else `Bool`).
    #[must_use]
    pub const fn on_list(self) -> bool {
        matches!(self, KeyOp::ListPush)
    }
}

/// The view an iteration yields (bytecode v8). Wire values `0..=4`; any other is rejected at decode.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum IterMode {
    /// List or set elements.
    Elements,
    /// List `(index, element)` pairs.
    Enumerate,
    /// Map keys.
    Keys,
    /// Map values.
    Values,
    /// Map `(key, value)` pairs.
    Entries,
}

impl IterMode {
    /// The wire byte.
    #[must_use]
    pub const fn to_byte(self) -> u8 {
        match self {
            IterMode::Elements => 0,
            IterMode::Enumerate => 1,
            IterMode::Keys => 2,
            IterMode::Values => 3,
            IterMode::Entries => 4,
        }
    }

    /// The mode for a wire byte, or `None`.
    #[must_use]
    pub const fn from_byte(b: u8) -> Option<IterMode> {
        Some(match b {
            0 => IterMode::Elements,
            1 => IterMode::Enumerate,
            2 => IterMode::Keys,
            3 => IterMode::Values,
            4 => IterMode::Entries,
            _ => return None,
        })
    }

    /// Whether the iteration yields two values per step.
    #[must_use]
    pub const fn yields_pair(self) -> bool {
        matches!(self, IterMode::Enumerate | IterMode::Entries)
    }
}

/// A built-in collection type constructor (bytecode v8). Its argument count is fixed by the constructor (and by its
/// wire tag), so an arity mismatch is unrepresentable.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum CollCtor {
    /// `List<E>`.
    List,
    /// `Map<K, V>`.
    Map,
    /// `Set<T>`.
    Set,
    /// `Weak<T>` (`T` a list, map or set type).
    Weak,
}

impl CollCtor {
    /// The fixed number of type arguments.
    #[must_use]
    pub const fn arity(self) -> usize {
        match self {
            CollCtor::Map => 2,
            CollCtor::List | CollCtor::Set | CollCtor::Weak => 1,
        }
    }

    /// The constructor's index `0..=3` (the closed-entry byte; the open tag is `0x0C + index`).
    #[must_use]
    pub const fn index(self) -> u8 {
        match self {
            CollCtor::List => 0,
            CollCtor::Map => 1,
            CollCtor::Set => 2,
            CollCtor::Weak => 3,
        }
    }

    /// The constructor for an index `0..=3`, or `None`.
    #[must_use]
    pub const fn from_index(b: u8) -> Option<CollCtor> {
        Some(match b {
            0 => CollCtor::List,
            1 => CollCtor::Map,
            2 => CollCtor::Set,
            3 => CollCtor::Weak,
            _ => return None,
        })
    }

    /// Whether values of this type are collections (not weak references).
    #[must_use]
    pub const fn is_collection(self) -> bool {
        !matches!(self, CollCtor::Weak)
    }
}

// ---- Module / function model -----------------------------------------------------------

/// Serialized function-signature type tag (bytecode v2; ADR-0025).
///
/// A compact 1-byte encoding of a parameter or return type. A1.0 represents only the primitive
/// categories; higher byte values are **reserved** for future nominal/generic categories
/// (A1.1–A1.3) and are rejected by the A1.0 decoder/verifier. The poison type is never encodable.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TypeTag {
    Unit,
    Bool,
    Int,
    Float,
    Str,
    /// A composite (record/enum) type, referenced by its **module-local** index into the
    /// type-definition section (bytecode v3). Serialized as tag byte
    /// `0x05` followed by a `u32` index (handled by the encoder/decoder, not [`TypeTag::to_byte`]).
    Composite(u32),
}

impl TypeTag {
    /// The serialized discriminant byte for this tag. For [`TypeTag::Composite`] this is `0x05`; the
    /// `u32` type-def index is written separately by the encoder (`to_byte` cannot carry it).
    #[must_use]
    pub const fn to_byte(self) -> u8 {
        match self {
            TypeTag::Unit => 0,
            TypeTag::Bool => 1,
            TypeTag::Int => 2,
            TypeTag::Float => 3,
            TypeTag::Str => 4,
            TypeTag::Composite(_) => 5,
        }
    }

    /// Decode a **primitive** tag byte, or `None` for an unknown/reserved value. The composite tag
    /// (`0x05`) is **not** decoded here because it carries a trailing `u32` index — the decoder reads
    /// it explicitly (`dec_type_tag`). A total 1:1 helper for primitives only.
    #[must_use]
    pub const fn from_byte(b: u8) -> Option<Self> {
        match b {
            0 => Some(TypeTag::Unit),
            1 => Some(TypeTag::Bool),
            2 => Some(TypeTag::Int),
            3 => Some(TypeTag::Float),
            4 => Some(TypeTag::Str),
            _ => None,
        }
    }

    /// Display name (matches the language's type names). Composite types share one generic label here
    /// (their declaration name lives in the module's type-definition table, not in the tag).
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            TypeTag::Unit => "Unit",
            TypeTag::Bool => "Bool",
            TypeTag::Int => "Int",
            TypeTag::Float => "Float",
            TypeTag::Str => "String",
            TypeTag::Composite(_) => "composite",
        }
    }
}

// ---- Generics type model (bytecode v4; A1.3) -------------------------------------------
//
// The v4 format (`docs/internals/bytecode-encoding.md`) extends v3
// with generic type definitions, a canonical module instance table, function-owned open-`TypeExpr`
// tables, and `TypeRef` operands. These types are the **in-memory** model; the exact little-endian
// wire encoding and all staged structural/reference validation live in `encode`/`verify`. Identity is
// positional (a def/instance is its index), never its name.

/// A primitive leaf of a [`TypeExpr`] or [`ClosedArg`] (format v4). The five M0 primitive categories,
/// with the **same** stable discriminant bytes as the primitive [`TypeTag`]s (`0x00..=0x04`), so v4
/// primitives and v3 signature primitives share one byte encoding. Format v6 adds two leaves that are not
/// composites: `Error` (tag `0x0A`) and `Handle(id)` (tag `0x0B` followed by the `u16` handle-type id of the
/// native catalog).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum PrimTy {
    Unit,
    Bool,
    Int,
    Float,
    Str,
    /// The prelude `Error` value type (v6): immutable, opaque, printable, never a composite.
    Error,
    /// An opaque native resource handle of the native catalog's handle type `id` (v6). Confined by the verifier
    /// to registers, native boundaries and disposal entries.
    Handle(u16),
    /// An opaque **value** of the native catalog's value type `id` (format v13): immutable, with exactly the
    /// capabilities the catalog declares for the type. Value types and handle types are numbered separately.
    Opaque(u16),
}

impl PrimTy {
    /// The stable discriminant byte (`Unit=0 … Str=4`), identical to the primitive [`TypeTag`] bytes.
    #[must_use]
    pub const fn to_byte(self) -> u8 {
        match self {
            PrimTy::Unit => 0,
            PrimTy::Bool => 1,
            PrimTy::Int => 2,
            PrimTy::Float => 3,
            PrimTy::Str => 4,
            PrimTy::Error => 0x0A,
            // The wire form is this byte followed by the `u16` handle-type id (written by the encoder).
            PrimTy::Handle(_) => 0x0B,
            // Followed by the `u16` value-type id (format v13).
            PrimTy::Opaque(_) => 0x10,
        }
    }

    /// Decode a primitive byte, or `None` for a non-primitive/reserved value.
    #[must_use]
    pub const fn from_byte(b: u8) -> Option<Self> {
        match b {
            0 => Some(PrimTy::Unit),
            1 => Some(PrimTy::Bool),
            2 => Some(PrimTy::Int),
            3 => Some(PrimTy::Float),
            4 => Some(PrimTy::Str),
            0x0A => Some(PrimTy::Error),
            // `0x0B` (a handle) carries a `u16` operand and is decoded by the decoder itself.
            _ => None,
        }
    }

    /// Whether this leaf is an opaque native handle.
    #[must_use]
    pub const fn is_handle(self) -> bool {
        matches!(self, PrimTy::Handle(_))
    }

    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            PrimTy::Unit => "Unit",
            PrimTy::Bool => "Bool",
            PrimTy::Int => "Int",
            PrimTy::Float => "Float",
            PrimTy::Str => "String",
            PrimTy::Error => "Error",
            PrimTy::Handle(_) => "handle",
            PrimTy::Opaque(_) => "opaque value",
        }
    }
}

/// A capability bitset (format v4): the static capabilities a type parameter is bounded by, or a type
/// supports. `bit0 Equatable | bit1 Hashable | bit2 Comparable | bit3 Printable`; **bits 4..=7 are
/// reserved and MUST be zero** (a set reserved bit is malformed bytecode). A bound of `0` is the
/// unconstrained parameter.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct CapabilityBits(pub u8);

impl CapabilityBits {
    pub const EQUATABLE: CapabilityBits = CapabilityBits(1 << 0);
    pub const HASHABLE: CapabilityBits = CapabilityBits(1 << 1);
    pub const COMPARABLE: CapabilityBits = CapabilityBits(1 << 2);
    pub const PRINTABLE: CapabilityBits = CapabilityBits(1 << 3);
    /// Bits that must be zero in a well-formed `CapabilityBits` (the reserved high nibble).
    pub const RESERVED_MASK: u8 = 0xF0;

    /// The empty (unconstrained) set.
    #[must_use]
    pub const fn empty() -> Self {
        CapabilityBits(0)
    }

    /// True iff no reserved bit is set (decode validity, format v4).
    #[must_use]
    pub const fn is_well_formed(self) -> bool {
        self.0 & Self::RESERVED_MASK == 0
    }

    /// True iff every capability in `needed` is present in `self` (bound entailment: `needed ⊆ self`).
    #[must_use]
    pub const fn contains(self, needed: CapabilityBits) -> bool {
        self.0 & needed.0 == needed.0
    }

    /// The union of two capability sets.
    #[must_use]
    pub const fn union(self, other: CapabilityBits) -> Self {
        CapabilityBits(self.0 | other.0)
    }

    /// The intersection of two capability sets.
    #[must_use]
    pub const fn intersect(self, other: CapabilityBits) -> Self {
        CapabilityBits(self.0 & other.0)
    }

    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }
}

/// An **open** type expression: the form used in generic def slots, function signatures, and
/// function-owned open-`TypeExpr` tables. It may contain `Param(k)` (the k-th parameter of the
/// enclosing generic scope), an inline `App` (a generic application whose arguments may themselves
/// be open) and a structural function type `Func`. A fully closed `TypeExpr` (no `Param`) canonicalizes to
/// a [`ClosedEntry`]. Wire tags: `0x00..=0x04` prim, `0x06` `Param`, `0x07` `App`, `0x09` `Func` (`0x05`,
/// `0x08` and `≥0x0A` are rejected at decode). A serialized `TypeExpr` is a tree: repeated subterms are
/// serialized repeatedly and every node counts toward the type-expression node budget.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum TypeExpr {
    /// A primitive leaf.
    Prim(PrimTy),
    /// The k-th type parameter of the enclosing generic declaration/function.
    Param(u16),
    /// A generic application `base<args...>`: `base` indexes the module typedef table; `args.len()`
    /// must equal `typedefs[base].n_params` (checked at decode/verify). `App` nesting depth is bounded
    /// by L4 (`max_instantiation_depth`).
    App { base: u32, args: Vec<TypeExpr> },
    /// A structural function type `fn(params…) -> ret` (format v5). Invariant: it matches only an
    /// identical function type. Its parameter count is bounded by `max_function_type_params`, checked
    /// before any child is read; it adds one nesting level, shared with `App`, for the depth limit.
    Func {
        params: Vec<TypeExpr>,
        ret: Box<TypeExpr>,
    },
    /// A built-in collection or weak type (format v8): `args.len() == ctor.arity()` (the wire tag implies the count;
    /// the decoder never reads one). It adds one nesting level, shared with `App`, for the depth limit.
    Coll { ctor: CollCtor, args: Vec<TypeExpr> },
}

/// A **closed, canonical** argument of a [`ClosedEntry`] (format v5): a primitive, or a reference to a
/// strictly-earlier closed entry (an instance or a function type), giving structural sharing and the
/// acyclic/occurs-check guarantee. It contains **no** `Param` and **no** inline `App`/`Func`. Wire tags:
/// `0x00..=0x04` prim, `0x08` reference (`idx < this entry's index`).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum ClosedArg {
    Prim(PrimTy),
    /// A nested closed argument: a strictly-earlier closed entry (`idx < this entry's index`).
    Ref(u32),
}

/// A **closed canonical instance** (an entry of the closed type table): a generic base applied to ordered
/// closed canonical arguments. The table is structurally interned (duplicate-free) and topologically
/// ordered (every reference points to a strictly-earlier index). Its position is its type identity; runtime
/// composite values carry that id.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct InstanceEntry {
    /// The generic base typedef index (`< n_typedefs`).
    pub base: u32,
    /// Ordered closed canonical arguments (`len == typedefs[base].n_params`).
    pub args: Vec<ClosedArg>,
}

/// A closed structural **function type** (an entry of the closed type table, format v5): ordered closed
/// parameter types and a closed return type. Two function types are the same type iff their parameter
/// counts are equal and their parameter and return identities are pairwise identical; the entry's index
/// is that identity. This is **type** identity only: function *value* identity is separate.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct FuncTypeEntry {
    pub params: Vec<ClosedArg>,
    pub ret: ClosedArg,
}

/// One entry of the module's **closed type table** (format v5): a closed canonical instance or a closed
/// structural function type. The table is structurally interned, duplicate-free and topologically ordered;
/// an entry's index is its type identity (`TypeInstanceId` for instances, the function-type identity for
/// function types). Wire kinds: `0x00` instance, `0x01` function type.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum ClosedEntry {
    Instance(InstanceEntry),
    Func(FuncTypeEntry),
    /// A closed collection or weak type (format v8, kind `0x02`): `args.len() == ctor.arity()`.
    Coll(CollEntry),
}

/// A closed built-in collection or weak type (an entry of the closed type table, format v8).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct CollEntry {
    pub ctor: CollCtor,
    /// Ordered closed arguments (`len == ctor.arity()`).
    pub args: Vec<ClosedArg>,
}

impl ClosedEntry {
    /// The instance view, or `None` for a function type.
    #[must_use]
    pub fn as_instance(&self) -> Option<&InstanceEntry> {
        match self {
            ClosedEntry::Instance(e) => Some(e),
            ClosedEntry::Func(_) | ClosedEntry::Coll(_) => None,
        }
    }

    /// The function-type view, or `None` for an instance.
    #[must_use]
    pub fn as_func(&self) -> Option<&FuncTypeEntry> {
        match self {
            ClosedEntry::Func(f) => Some(f),
            ClosedEntry::Instance(_) | ClosedEntry::Coll(_) => None,
        }
    }

    /// The collection-type view (format v8), or `None`.
    #[must_use]
    pub fn as_coll(&self) -> Option<&CollEntry> {
        match self {
            ClosedEntry::Coll(c) => Some(c),
            ClosedEntry::Instance(_) | ClosedEntry::Func(_) => None,
        }
    }

    /// The closed arguments in order (an instance's arguments, or a function type's parameters followed by
    /// its return type).
    pub fn args(&self) -> impl Iterator<Item = &ClosedArg> {
        let (a, r): (&[ClosedArg], Option<&ClosedArg>) = match self {
            ClosedEntry::Instance(e) => (&e.args, None),
            ClosedEntry::Func(f) => (&f.params, Some(&f.ret)),
            ClosedEntry::Coll(c) => (&c.args, None),
        };
        a.iter().chain(r)
    }
}

impl From<InstanceEntry> for ClosedEntry {
    fn from(e: InstanceEntry) -> Self {
        ClosedEntry::Instance(e)
    }
}

impl From<CollEntry> for ClosedEntry {
    fn from(c: CollEntry) -> Self {
        ClosedEntry::Coll(c)
    }
}

impl From<FuncTypeEntry> for ClosedEntry {
    fn from(f: FuncTypeEntry) -> Self {
        ClosedEntry::Func(f)
    }
}

/// A construction/operand **type reference** (format v4), used by `NewRecord`/`NewEnum`. Either a closed
/// canonical module instance, or an open expression resolved against the current activation's `tenv`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TypeRef {
    /// Index into the MODULE closed type table (closed, canonical; must name an instance for a
    /// construction). Non-generic code uses only this.
    Instance(u32),
    /// Index into the ENCLOSING FUNCTION's `type_exprs` table (open; resolved against `tenv`). Barred
    /// in a non-generic function.
    Open(u32),
}

/// The explicit kind of a function chunk (format v5). Wire byte `0` plain, `1` closure body.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FunctionKind {
    /// A top-level function: directly callable by `Call` and referenceable by `MakeFunc`. Has no captures.
    Plain,
    /// The body of a closure literal: runs only through a closure instance created by `MakeClosure`.
    ClosureBody,
}

/// The kind of one capture slot of a closure body (format v5). Wire byte `0` value, `1` cell.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CaptureKind {
    /// A read-only copy of the captured value, taken when the closure is created.
    Value,
    /// A shared cell holding a captured mutable binding.
    Cell,
}

/// One capture slot of a closure body (format v5): its kind and its type (for a cell slot, the element
/// type), scoped to the chunk's generic parameters.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CaptureSlot {
    pub kind: CaptureKind,
    pub ty: TypeExpr,
}

/// One function's compiled body. `num_registers` is the size of the register window the function
/// needs; it is filled by **register allocation in the compiler** (step 4), not here. Source
/// mapping (instruction → span) is added in step 8.
///
/// v4 (`FunctionChunkV4`): `params_ty`/`ret_ty` carry the authoritative signature as open
/// [`TypeExpr`]s (`params_ty.len()` must equal `arity`, enforced by the verifier). `generic_params`
/// holds the type-parameter bounds (empty for a non-generic function); `type_exprs` is this function's
/// **function-owned** open-`TypeExpr` table, indexed by `TypeRef::Open`. A non-generic
/// function has `generic_params`/`type_exprs` empty and all-closed `params_ty`/`ret_ty`, and may not
/// emit `TypeRef::Open`.
#[derive(Clone, Debug)]
pub struct FunctionChunk {
    pub name: String,
    pub arity: u16,
    pub num_registers: u32,
    /// The function's kind (format v5). A plain function has no captures.
    pub kind: FunctionKind,
    /// Type-parameter capability bounds (v4). Empty for a non-generic function.
    pub generic_params: Vec<CapabilityBits>,
    /// Ordered parameter types (v4), scoped to `generic_params`. Length must equal `arity`.
    pub params_ty: Vec<TypeExpr>,
    /// Return type (v4), scoped to `generic_params`.
    pub ret_ty: TypeExpr,
    /// Function-owned open-`TypeExpr` table (format v4); `TypeRef::Open(i)` indexes `type_exprs[i]`. Each
    /// `Param(k)` within it requires `k < generic_params.len()`. Empty for a non-generic function.
    pub type_exprs: Vec<TypeExpr>,
    /// Capture slots (format v5): empty for a plain function; at most `max_captures_per_closure` for a
    /// closure body.
    pub captures: Vec<CaptureSlot>,
    pub code: Vec<Instr>,
}

impl FunctionChunk {
    /// Create an empty non-generic chunk with `arity` parameters (defaulted to `Unit`) and a `Unit`
    /// return. The v4 signature invariant `params_ty.len() == arity` holds by construction (the decoder
    /// reads exactly `arity` parameter `TypeExpr`s, so a chunk must always carry that many). Callers that
    /// need specific parameter/return/generic types override the signature fields, keeping
    /// `params_ty.len() == arity`.
    #[must_use]
    pub fn new(name: impl Into<String>, arity: u16) -> Self {
        FunctionChunk {
            name: name.into(),
            arity,
            num_registers: 0,
            kind: FunctionKind::Plain,
            generic_params: Vec::new(),
            params_ty: vec![TypeExpr::Prim(PrimTy::Unit); arity as usize],
            ret_ty: TypeExpr::Prim(PrimTy::Unit),
            type_exprs: Vec::new(),
            captures: Vec::new(),
            code: Vec::new(),
        }
    }

    /// True iff this function declares type parameters (is generic).
    #[must_use]
    pub fn is_generic(&self) -> bool {
        !self.generic_params.is_empty()
    }
}

/// One variant of an enum type definition (bytecode v4). Payloads are **positional** and are
/// open [`TypeExpr`]s scoped to the enclosing def's type parameters (format v4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EnumVariant {
    /// Variant name (unique within the enum). Diagnostics only — identity is the ordinal.
    pub name: String,
    /// Positional payload types, in declaration order (open `TypeExpr`, scoped to the def's params).
    pub payloads: Vec<TypeExpr>,
}

/// A composite type definition carried in a v4 module's **type-definition section** (`TypeDefV4`,
/// v4 format). A composite is referenced by its **index into this
/// module's `type_defs` table** — a deterministic module-local identity (the `name` is diagnostics
/// only). `params` are the type parameters' capability bounds (empty for a non-generic def, which has
/// all-closed slots). Slots are open [`TypeExpr`]s scoped to `params`; a `Param(k)` is valid only when
/// `k < params.len()`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeDef {
    /// A record: the type-parameter bounds, ordered `(field-name, open field-type)` pairs and which fields are
    /// private (format v13).
    Record {
        name: String,
        params: Vec<CapabilityBits>,
        fields: Vec<(String, TypeExpr)>,
        /// Which fields are private to the declaring module. It has no execution semantics (construction, field
        /// access, equality and hashing treat every field alike); `print` renders only the public fields.
        visibility: FieldVisibility,
    },
    /// An enum: the type-parameter bounds and ordered variants, each with positional open payloads.
    Enum {
        name: String,
        params: Vec<CapabilityBits>,
        variants: Vec<EnumVariant>,
        /// The intrinsic prelude enum this definition is (v6), or `None` for an ordinary definition. Natives whose
        /// return shape is `Option`/`Result` resolve against the marked definition; the verifier checks its exact
        /// shape and that each marker occurs at most once in a module.
        intrinsic: Option<Intrinsic>,
    },
}

/// The field visibility of a record definition (format v13). Privacy is a compile-time access rule of the declaring
/// module; in a module it only decides how `print` renders a record: its public fields, then `..` (no private field
/// value is visited).
///
/// The representation is canonical: a record without private fields is [`FieldVisibility::ALL_PUBLIC`] (encoded as
/// type-definition kind `0`, byte for byte as before), and one with private fields holds the strictly increasing
/// positions of its **public** fields (kind `3`), so rendering walks only the fields it shows. The only state the type
/// cannot exclude on its own is a mismatch with the record's field count; [`FieldVisibility::fits`] checks it and the
/// verifier rejects a module whose record does not fit.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FieldVisibility {
    /// `None`: every field is public. `Some(p)`: at least one field is private and `p` are the public positions,
    /// strictly increasing.
    public: Option<Box<[usize]>>,
}

impl FieldVisibility {
    /// Every field public.
    pub const ALL_PUBLIC: FieldVisibility = FieldVisibility { public: None };

    /// The visibility of a record whose field at position `k` is private when the `k`-th flag is `true`. With no
    /// `true` flag it is [`FieldVisibility::ALL_PUBLIC`].
    #[must_use]
    pub fn from_private_flags(flags: impl IntoIterator<Item = bool>) -> Self {
        let mut public = Vec::new();
        let mut any_private = false;
        for (k, private) in flags.into_iter().enumerate() {
            if private {
                any_private = true;
            } else {
                public.push(k);
            }
        }
        if any_private {
            FieldVisibility {
                public: Some(public.into_boxed_slice()),
            }
        } else {
            Self::ALL_PUBLIC
        }
    }

    /// Whether every field is public.
    #[must_use]
    pub fn is_all_public(&self) -> bool {
        self.public.is_none()
    }

    /// The positions of the public fields, strictly increasing, when at least one field is private; `None` when every
    /// field is public.
    #[must_use]
    pub fn public_positions(&self) -> Option<&[usize]> {
        self.public.as_deref()
    }

    /// Whether the field at `position` is private.
    #[must_use]
    pub fn is_private(&self, position: usize) -> bool {
        self.public
            .as_deref()
            .is_some_and(|p| p.binary_search(&position).is_err())
    }

    /// Whether this visibility describes a record of `n_fields` fields: every public position is below `n_fields`
    /// and, when restricted, at least one of the `n_fields` positions is private.
    #[must_use]
    pub fn fits(&self, n_fields: usize) -> bool {
        match self.public.as_deref() {
            None => true,
            Some(p) => p.len() < n_fields && p.last().is_none_or(|&last| last < n_fields),
        }
    }
}

/// The intrinsic prelude enums a type definition may be marked as (format v6, type-definition kind `2`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Intrinsic {
    /// `Option<T> { None, Some(T) }`.
    Option,
    /// `Result<T, E> { Ok(T), Err(E) }`.
    Result,
}

impl Intrinsic {
    /// The wire byte following type-definition kind `2`.
    #[must_use]
    pub const fn to_byte(self) -> u8 {
        match self {
            Intrinsic::Option => 1,
            Intrinsic::Result => 2,
        }
    }

    /// Decodes the marker byte; `None` for an unknown value.
    #[must_use]
    pub const fn from_byte(b: u8) -> Option<Self> {
        match b {
            1 => Some(Intrinsic::Option),
            2 => Some(Intrinsic::Result),
            _ => None,
        }
    }
}

impl TypeDef {
    /// The declaration name (non-authoritative; identity is the module-local index).
    #[must_use]
    pub fn name(&self) -> &str {
        match self {
            TypeDef::Record { name, .. } | TypeDef::Enum { name, .. } => name,
        }
    }

    /// The type-parameter capability bounds (empty for a non-generic def).
    #[must_use]
    pub fn params(&self) -> &[CapabilityBits] {
        match self {
            TypeDef::Record { params, .. } | TypeDef::Enum { params, .. } => params,
        }
    }

    /// The number of type parameters (`n_params`; the required arity of any application of this base).
    #[must_use]
    pub fn n_params(&self) -> usize {
        self.params().len()
    }
}

/// A compiled module: the format version, the constant pool, the **type-definition section**, the closed
/// type table (v5), and the function table. This is the in-memory model; the on-disk/wire encoding is step 6, and
/// verification is step 7.
#[derive(Clone, Debug)]
pub struct BytecodeModule {
    pub format_version: u16,
    pub consts: ConstPool,
    /// Composite type definitions (v4). Empty for M0/primitive-only modules. Referenced by index.
    pub type_defs: Vec<TypeDef>,
    /// The canonical module **closed type table** (format v5): closed canonical instances and closed
    /// structural function types, structurally interned and topologically ordered. An entry's index is its
    /// type identity. A non-generic composite `Foo` appears here as the single instance `App(Foo, [])`.
    pub closed: Vec<ClosedEntry>,
    /// The natives and catalog handle types the module uses, with the identities it was compiled against (format
    /// v13). Bound to the host registry by verification.
    pub imports: Imports,
    pub functions: Vec<FunctionChunk>,
}

impl Default for BytecodeModule {
    fn default() -> Self {
        BytecodeModule {
            format_version: BYTECODE_FORMAT_VERSION,
            consts: ConstPool::new(),
            type_defs: Vec::new(),
            closed: Vec::new(),
            imports: Imports::default(),
            functions: Vec::new(),
        }
    }
}

impl BytecodeModule {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    #[must_use]
    pub fn function(&self, idx: FuncIdx) -> Option<&FunctionChunk> {
        self.functions.get(idx.0 as usize)
    }
}

// ---- Shared scalar operation semantics (MILESTONE_0 §3) ---------------------------------

/// The M0 scalar-operation semantics, as pure functions over `i64`/`f64`/`bool`.
///
/// This is the **single source** of the arithmetic/comparison semantics, shared (minimally) by the
/// compile-time **constant evaluator** (now) and the future **virtual machine** (M0.4), so the two
/// never duplicate the semantics. It implements no VM and introduces no value representation: it
/// operates on raw scalars that each side extracts from its own representation. The "constant
/// folding = runtime" equivalence (MILESTONE_0 §3) is upheld by both calling these functions.
pub mod ops {
    use super::{CmpOp, IntBitsOp, NumBinOp};

    /// A controlled failure of an integer operation. At runtime this becomes a controlled Pura
    /// panic (M0.4); during constant evaluation it becomes a compile-time diagnostic. The *kind*
    /// (overflow / divide-by-zero / remainder-by-zero) is the same on both sides.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum ArithError {
        IntOverflow,
        DivByZero,
        RemByZero,
        /// A shift count outside `0..=63` (format 13: `<<`, `>>`, `>>>`).
        ShiftCount,
    }

    /// Integer arithmetic (i64), **checked**. Division truncates toward zero; the remainder takes
    /// the sign of the dividend (both as in Rust). `i64::MIN / -1` and `i64::MIN % -1` overflow;
    /// `/ 0` and `% 0` are the zero-divisor failures.
    #[inline]
    pub fn int_arith(op: NumBinOp, a: i64, b: i64) -> Result<i64, ArithError> {
        match op {
            NumBinOp::Add => a.checked_add(b).ok_or(ArithError::IntOverflow),
            NumBinOp::Sub => a.checked_sub(b).ok_or(ArithError::IntOverflow),
            NumBinOp::Mul => a.checked_mul(b).ok_or(ArithError::IntOverflow),
            NumBinOp::Div => {
                if b == 0 {
                    Err(ArithError::DivByZero)
                } else {
                    a.checked_div(b).ok_or(ArithError::IntOverflow)
                }
            }
            NumBinOp::Rem => {
                if b == 0 {
                    Err(ArithError::RemByZero)
                } else {
                    a.checked_rem(b).ok_or(ArithError::IntOverflow)
                }
            }
        }
    }

    /// Integer bit operations (i64, two's complement). `&`, `|` and `^` never fail. A shift requires its count `b` in
    /// `0..=63` and otherwise fails with [`ArithError::ShiftCount`] (the count is never masked); `<<` discards the bits
    /// shifted out (a shift is a bit operation, not a multiplication: it has no overflow), `>>` replicates the sign bit
    /// and `>>>` shifts in zeros, the result being the bit pattern read back as an `Int`.
    #[inline]
    pub fn int_bits(op: IntBitsOp, a: i64, b: i64) -> Result<i64, ArithError> {
        match op {
            IntBitsOp::And => Ok(a & b),
            IntBitsOp::Or => Ok(a | b),
            IntBitsOp::Xor => Ok(a ^ b),
            IntBitsOp::Shl | IntBitsOp::Shr | IntBitsOp::UShr => {
                let n = shift_count(b)?;
                Ok(match op {
                    IntBitsOp::Shl => ((a as u64) << n) as i64,
                    IntBitsOp::Shr => a >> n,
                    _ => ((a as u64) >> n) as i64,
                })
            }
        }
    }

    /// The count of a shift: `b` itself when it is in `0..=63`.
    #[inline]
    fn shift_count(b: i64) -> Result<u32, ArithError> {
        if (0..=63).contains(&b) {
            Ok(b as u32)
        } else {
            Err(ArithError::ShiftCount)
        }
    }

    /// Integer negation (checked: `-i64::MIN` overflows).
    #[inline]
    pub fn int_neg(a: i64) -> Result<i64, ArithError> {
        a.checked_neg().ok_or(ArithError::IntOverflow)
    }

    /// Float arithmetic (IEEE-754 binary64). Division by zero yields `±inf`/`NaN`; it never fails.
    #[must_use]
    #[inline]
    pub fn float_arith(op: NumBinOp, a: f64, b: f64) -> f64 {
        match op {
            NumBinOp::Add => a + b,
            NumBinOp::Sub => a - b,
            NumBinOp::Mul => a * b,
            NumBinOp::Div => a / b,
            NumBinOp::Rem => a % b,
        }
    }

    #[must_use]
    #[inline]
    pub fn float_neg(a: f64) -> f64 {
        -a
    }

    #[must_use]
    #[inline]
    pub fn int_cmp(op: CmpOp, a: i64, b: i64) -> bool {
        cmp_apply(op, a.partial_cmp(&b))
    }

    /// Float comparison following IEEE-754: any ordered comparison with `NaN` is false, and
    /// `NaN != x` is true.
    #[must_use]
    #[inline]
    pub fn float_cmp(op: CmpOp, a: f64, b: f64) -> bool {
        match op {
            CmpOp::Eq => a == b,
            CmpOp::Ne => a != b,
            _ => cmp_apply(op, a.partial_cmp(&b)),
        }
    }

    fn cmp_apply(op: CmpOp, ord: Option<std::cmp::Ordering>) -> bool {
        use std::cmp::Ordering::{Equal, Greater, Less};
        match (op, ord) {
            (CmpOp::Lt, Some(Less)) => true,
            (CmpOp::Le, Some(Less | Equal)) => true,
            (CmpOp::Gt, Some(Greater)) => true,
            (CmpOp::Ge, Some(Greater | Equal)) => true,
            (CmpOp::Eq, Some(Equal)) => true,
            (CmpOp::Ne, ord) => ord != Some(Equal),
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn format_identity_is_stable() {
        // Current format is v13: v12 plus the imports section (native identity).
        // Historical identities are preserved in the Git history of this test.
        assert_eq!(&MAGIC, b"PURb");
        assert_eq!(BYTECODE_FORMAT_VERSION, 13);
        assert_eq!(BytecodeModule::new().format_version, 13);
    }

    #[test]
    fn type_tag_byte_roundtrip_and_reserved_rejection() {
        // The five primitive tags round-trip through their stable byte encoding (ADR-0025).
        for t in [
            TypeTag::Unit,
            TypeTag::Bool,
            TypeTag::Int,
            TypeTag::Float,
            TypeTag::Str,
        ] {
            assert_eq!(TypeTag::from_byte(t.to_byte()), Some(t));
        }
        // Stable byte values are pinned (part of the format identity).
        assert_eq!(TypeTag::Unit.to_byte(), 0);
        assert_eq!(TypeTag::Str.to_byte(), 4);
        // BC-03: every value above the primitive range is reserved and MUST NOT decode — the A1.0
        // pipeline rejects reserved/unknown tags rather than guessing a future composite meaning.
        for b in 5u8..=255 {
            assert_eq!(TypeTag::from_byte(b), None, "tag byte {b} must be reserved");
        }
    }

    #[test]
    fn const_pool_dedups_equal_values() {
        let mut p = ConstPool::new();
        let a = p.intern(Const::Int(7));
        let b = p.intern(Const::Int(7));
        assert_eq!(a, b, "equal ints share one entry");
        assert_eq!(p.len(), 1);
        let c = p.intern(Const::Int(8));
        assert_ne!(a, c);
        assert_eq!(p.len(), 2);
    }

    #[test]
    fn const_pool_strings_are_exact() {
        let mut p = ConstPool::new();
        let a = p.intern(Const::Str("á".to_string()));
        let b = p.intern(Const::Str("á".to_string()));
        let c = p.intern(Const::Str("a".to_string()));
        assert_eq!(a, b, "identical UTF-8 dedups");
        assert_ne!(a, c, "different content is a different constant");
        assert_eq!(p.len(), 2);
    }

    #[test]
    fn const_pool_distinguishes_positive_and_negative_zero() {
        let mut p = ConstPool::new();
        let pos = p.intern(Const::Float(FloatBits::from_f64(0.0)));
        let neg = p.intern(Const::Float(FloatBits::from_f64(-0.0)));
        assert_ne!(
            pos, neg,
            "+0.0 and -0.0 are distinct constants (dedup by bits)"
        );
        assert_eq!(p.len(), 2);
        // The two are numerically equal but bit-distinct — exactly why pool dedup uses bits.
        assert_ne!(FloatBits::from_f64(0.0), FloatBits::from_f64(-0.0));
    }

    #[test]
    fn const_pool_dedups_floats_by_bits_and_preserves_nan() {
        let mut p = ConstPool::new();
        let a = p.intern(Const::Float(FloatBits::from_f64(1.5)));
        let b = p.intern(Const::Float(FloatBits::from_f64(1.5)));
        assert_eq!(a, b, "same bits dedup");
        let nan = f64::NAN;
        let n1 = p.intern(Const::Float(FloatBits::from_f64(nan)));
        let n2 = p.intern(Const::Float(FloatBits(nan.to_bits())));
        assert_eq!(n1, n2, "same NaN bit pattern dedups (not value equality)");
        assert!(p.get(n1).is_some());
    }

    #[test]
    fn float_bits_round_trip() {
        for v in [0.0_f64, -0.0, 1.5, -2.25, f64::INFINITY, f64::NEG_INFINITY] {
            assert_eq!(FloatBits::from_f64(v).to_f64().to_bits(), v.to_bits());
        }
    }

    #[test]
    fn function_chunk_and_module_shape() {
        let mut m = BytecodeModule::new();
        let mut f = FunctionChunk::new("main", 0);
        let k = m.consts.intern(Const::Int(2));
        f.code.push(Instr::LoadConst { dst: Reg(0), k });
        f.code.push(Instr::IntArith {
            op: NumBinOp::Add,
            dst: Reg(1),
            a: Reg(0),
            b: Reg(0),
        });
        f.code.push(Instr::Return { src: Some(Reg(1)) });
        f.num_registers = 2;
        m.functions.push(f);
        let chunk = m.function(FuncIdx(0)).unwrap();
        assert_eq!(chunk.name, "main");
        assert_eq!(chunk.code.len(), 3);
        assert!(matches!(chunk.code[2], Instr::Return { src: Some(Reg(1)) }));
    }

    #[test]
    fn instructions_clone_and_compare() {
        // `Instr` is `Clone + PartialEq` (no longer `Copy` in v3: composite instructions carry
        // register/arm vectors). A clone equals the original.
        let i = Instr::Move {
            dst: Reg(1),
            src: Reg(0),
        };
        let j = i.clone();
        assert_eq!(i, j);
    }

    // ---- shared scalar ops (MILESTONE_0 §3 boundaries) -------------------------------

    use ops::ArithError;

    /// Hand-derived values of the bit operations (independent of `ops::int_bits`), including the extremes.
    #[test]
    fn int_bits_hand_derived_values() {
        use IntBitsOp as B;
        let cases: &[(B, i64, i64, i64)] = &[
            (B::And, 0b1100, 0b1010, 0b1000),
            (B::Or, 0b1100, 0b1010, 0b1110),
            (B::Xor, 0b1100, 0b1010, 0b0110),
            (B::And, -1, i64::MIN, i64::MIN),
            (B::Or, i64::MAX, i64::MIN, -1),
            (B::Xor, i64::MAX, -1, i64::MIN),
            (B::Xor, 0, -1, -1),
            (B::Shl, 1, 0, 1),
            (B::Shl, 1, 1, 2),
            (B::Shl, 1, 63, i64::MIN),
            (B::Shl, 3, 62, i64::MIN | (1 << 62)),
            (B::Shl, i64::MAX, 1, -2),
            (B::Shl, -1, 63, i64::MIN),
            (B::Shr, -8, 1, -4),
            (B::Shr, i64::MIN, 63, -1),
            (B::Shr, i64::MAX, 63, 0),
            (B::Shr, -1, 63, -1),
            (B::UShr, -8, 1, i64::MAX - 3),
            (B::UShr, -8, 60, 15),
            (B::UShr, i64::MIN, 63, 1),
            (B::UShr, -1, 1, i64::MAX),
            (B::UShr, -1, 0, -1),
            (B::Shr, 5, 0, 5),
        ];
        for &(op, a, b, want) in cases {
            assert_eq!(ops::int_bits(op, a, b), Ok(want), "{op:?} {a} {b}");
        }
    }

    /// Every operation over the extremes and every in-range count, against Rust's own operators (an oracle that does not
    /// go through `ops::int_bits`); every out-of-range count is refused for each shift and never masked.
    #[test]
    fn int_bits_extremes_and_shift_counts() {
        use IntBitsOp as B;
        let xs = [
            i64::MIN,
            i64::MIN + 1,
            -2,
            -1,
            0,
            1,
            2,
            i64::MAX - 1,
            i64::MAX,
        ];
        for &a in &xs {
            for &b in &xs {
                assert_eq!(ops::int_bits(B::And, a, b), Ok(a & b));
                assert_eq!(ops::int_bits(B::Or, a, b), Ok(a | b));
                assert_eq!(ops::int_bits(B::Xor, a, b), Ok(a ^ b));
            }
            for n in 0..64u32 {
                let c = i64::from(n);
                assert_eq!(ops::int_bits(B::Shl, a, c), Ok(a.wrapping_shl(n)));
                assert_eq!(ops::int_bits(B::Shr, a, c), Ok(a.wrapping_shr(n)));
                assert_eq!(
                    ops::int_bits(B::UShr, a, c),
                    Ok((a as u64).wrapping_shr(n) as i64)
                );
            }
            for c in [64, 65, 127, 128, -1, -64, i64::MAX, i64::MIN] {
                for op in [B::Shl, B::Shr, B::UShr] {
                    assert_eq!(
                        ops::int_bits(op, a, c),
                        Err(ArithError::ShiftCount),
                        "{op:?} {a} by {c}"
                    );
                }
            }
        }
        // `>>` and `>>>` differ exactly on negative operands with a non-zero count.
        assert_ne!(ops::int_bits(B::Shr, -2, 1), ops::int_bits(B::UShr, -2, 1));
        assert_eq!(ops::int_bits(B::Shr, 2, 1), ops::int_bits(B::UShr, 2, 1));
    }

    /// The sub-operation's wire bytes are stable (`0..=5`); every other byte is refused.
    #[test]
    fn int_bits_op_wire_bytes() {
        for (i, op) in IntBitsOp::ALL.iter().enumerate() {
            assert_eq!(op.to_byte(), i as u8);
            assert_eq!(IntBitsOp::from_byte(i as u8), Some(*op));
            assert_eq!(op.is_shift(), i >= 3);
        }
        for b in 6..=u8::MAX {
            assert_eq!(IntBitsOp::from_byte(b), None);
        }
    }

    #[test]
    fn int_arith_checked_boundaries() {
        assert_eq!(ops::int_arith(NumBinOp::Add, 2, 2), Ok(4));
        assert_eq!(
            ops::int_arith(NumBinOp::Add, i64::MAX, 1),
            Err(ArithError::IntOverflow)
        );
        assert_eq!(
            ops::int_arith(NumBinOp::Mul, i64::MAX, 2),
            Err(ArithError::IntOverflow)
        );
        assert_eq!(
            ops::int_arith(NumBinOp::Div, 10, 0),
            Err(ArithError::DivByZero)
        );
        assert_eq!(
            ops::int_arith(NumBinOp::Rem, 10, 0),
            Err(ArithError::RemByZero)
        );
        // i64::MIN / -1 and i64::MIN % -1 overflow (two's complement).
        assert_eq!(
            ops::int_arith(NumBinOp::Div, i64::MIN, -1),
            Err(ArithError::IntOverflow)
        );
        assert_eq!(
            ops::int_arith(NumBinOp::Rem, i64::MIN, -1),
            Err(ArithError::IntOverflow)
        );
    }

    #[test]
    fn int_division_truncates_and_remainder_takes_dividend_sign() {
        assert_eq!(ops::int_arith(NumBinOp::Div, 7, 2), Ok(3)); // toward zero
        assert_eq!(ops::int_arith(NumBinOp::Div, -7, 2), Ok(-3)); // toward zero
        assert_eq!(ops::int_arith(NumBinOp::Rem, 7, -3), Ok(1)); // sign of dividend
        assert_eq!(ops::int_arith(NumBinOp::Rem, -7, 3), Ok(-1));
    }

    #[test]
    fn int_neg_min_overflows() {
        assert_eq!(ops::int_neg(5), Ok(-5));
        assert_eq!(ops::int_neg(i64::MIN), Err(ArithError::IntOverflow));
    }

    #[test]
    fn float_arith_is_ieee() {
        assert_eq!(ops::float_arith(NumBinOp::Add, 1.5, 0.5), 2.0);
        assert!(ops::float_arith(NumBinOp::Div, 1.0, 0.0).is_infinite());
        assert!(ops::float_arith(NumBinOp::Div, 0.0, 0.0).is_nan());
        assert_eq!(ops::float_neg(0.0).to_bits(), (-0.0_f64).to_bits());
    }

    #[test]
    fn comparisons_follow_ieee_for_nan() {
        assert!(ops::int_cmp(CmpOp::Lt, 1, 2));
        assert!(ops::int_cmp(CmpOp::Ge, 2, 2));
        let nan = f64::NAN;
        assert!(!ops::float_cmp(CmpOp::Lt, nan, 1.0));
        assert!(!ops::float_cmp(CmpOp::Eq, nan, nan));
        assert!(ops::float_cmp(CmpOp::Ne, nan, nan));
    }

    #[test]
    fn field_visibility_is_canonical_and_fits_exactly() {
        // No private flag (including no flag at all) is the single all-public value.
        assert_eq!(
            FieldVisibility::from_private_flags([]),
            FieldVisibility::ALL_PUBLIC
        );
        assert_eq!(
            FieldVisibility::from_private_flags([false; 3]),
            FieldVisibility::ALL_PUBLIC
        );
        assert_eq!(FieldVisibility::default(), FieldVisibility::ALL_PUBLIC);
        assert!(FieldVisibility::ALL_PUBLIC.is_all_public());
        assert_eq!(FieldVisibility::ALL_PUBLIC.public_positions(), None);
        let v = FieldVisibility::from_private_flags([false, true, false, true]);
        assert!(!v.is_all_public());
        assert_eq!(v.public_positions(), Some(&[0usize, 2][..]));
        assert_eq!(
            (0..5).map(|k| v.is_private(k)).collect::<Vec<_>>(),
            [false, true, false, true, true]
        );
        let all = FieldVisibility::from_private_flags([true; 2]);
        assert_eq!(all.public_positions(), Some(&[][..]));
        // Fit: every public position below the field count and at least one private field among them.
        assert!(FieldVisibility::ALL_PUBLIC.fits(0));
        assert!(FieldVisibility::ALL_PUBLIC.fits(7));
        assert!(v.fits(4)); // public 0, 2; private 1, 3
        assert!(v.fits(3)); // public 0, 2; private 1
        assert!(!v.fits(2)); // public position 2 is out of range
        assert!(all.fits(1) && all.fits(2));
        assert!(!all.fits(0));
        let trailing = FieldVisibility::from_private_flags([false, false, true]);
        assert!(trailing.fits(3));
        assert!(!trailing.fits(2)); // its only private field is beyond a two-field record
    }
}
