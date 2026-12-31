//! Bytecode encoding and decoding (M0.3 step 6).
//!
//! A compiled [`BytecodeModule`](crate::BytecodeModule) is serialized to a byte buffer and
//! decoded back. The format is an **explicit, little-endian** byte layout defined here — Rust
//! structs/enums are **not** serialized directly (no `serde`/`bincode` of the internal layout),
//! so the on-disk/wire shape is a stable contract independent of the in-memory representation
//! (MILESTONE_0 §7).
//!
//! **Safety of decoding (MILESTONE_0 §7/§11).** [`decode`] treats its input as untrusted: every
//! read is bounds-checked (no panic / no out-of-bounds), lengths are validated against the
//! remaining bytes **before** data is consumed (no uncontrolled allocation — the decoder never
//! pre-reserves from an attacker-controlled count), unknown opcodes/enum tags and malformed UTF-8
//! are rejected, and an incompatible format version is rejected. All errors are returned as a
//! [`DecodeError`]; decoding **never** panics or triggers UB on malformed bytes.
//!
//! **Scope.** This is *structural* encode/decode plus a lightweight **well-formedness** check of
//! same-module references (constant indices, jump targets, and Pura-function indices). The full
//! **semantic verifier** — register initialization on all paths, control-flow validity,
//! arity-against-signature, type consistency, and the native-function registry (`NativeIdx`) — is
//! **step 7** and is intentionally *not* done here. Execution is the VM (M0.4).

use std::fmt;

use crate::{
    BytecodeModule, CapabilityBits, CaptureKind, CaptureSlot, ClosedArg, ClosedEntry, CmpOp,
    CollCtor, CollEntry, Const, ConstPool, EnumVariant, FieldVisibility, FloatBits, FuncIdx,
    FuncTypeEntry, FunctionChunk, FunctionKind, InstanceEntry, Instr, IntBitsOp, Intrinsic,
    IterMode, NativeIdx, NumBinOp, PrimTy, Reg, TypeDef, TypeExpr, TypeRef,
    BYTECODE_FORMAT_VERSION, MAGIC,
};

// ---- Errors ----------------------------------------------------------------------------

/// The largest value any count or length field can hold in the binary format: a `u32`. This is a
/// **format representability limit** (the first of four distinct limit layers — see
/// `docs/internals/bytecode-encoding.md`), not a decoder/verifier/VM admission limit.
pub const MAX_FORMAT_FIELD: u64 = u32::MAX as u64;

/// The largest **supported** configured application-depth limit (L4) for [`DecodeLimits`] and
/// [`VerifyLimits`](crate::VerifyLimits). Decoding, verification, runtime resolution and the derived
/// `Clone`/`Eq`/`Hash`/`Debug`/`Drop` of type expressions recurse once per nesting level, so the
/// configurable depth must stay within what the native stack can hold. The supported minimum thread stack
/// is 2 MiB (the Rust default for spawned threads); this value is exercised in debug and release builds
/// on 2 MiB and 1 MiB threads (measured margins are host-dependent evidence, not a universal guarantee).
/// A configuration above it is rejected before any input is processed; it is never clamped.
/// The default limit is 32. A type expression built in memory deeper than the configured limit is rejected
/// by the verifier's iterative structural pre-pass without recursing over it; encoding, cloning or dropping
/// such a host-built value recurses and is the host's responsibility.
pub const MAX_SUPPORTED_INSTANTIATION_DEPTH: u32 = 256;

/// The supported ceiling of the configurable type-parameter limit per declaration (L1) of [`DecodeLimits`] and
/// [`VerifyLimits`](crate::VerifyLimits), equal to its default. A configuration above it is rejected before any input
/// is processed (or, by the verifier, before any module-dependent work); it is never clamped.
pub const MAX_SUPPORTED_TYPE_PARAMS_PER_DECL: u16 = 16;

/// The default capture-slot limit (L14) of [`DecodeLimits`] and [`VerifyLimits`](crate::VerifyLimits): the single
/// definition both use, equal to the compiler's own default so compiler output is always admitted.
pub const DEFAULT_CAPTURES_PER_CLOSURE: u16 = 256;

/// The default function-type parameter limit (L15) of [`DecodeLimits`] and [`VerifyLimits`](crate::VerifyLimits):
/// the single definition both use, equal to the compiler's own limit so compiler output is always admitted.
pub const DEFAULT_FUNCTION_TYPE_PARAMS: u16 = 255;

/// The hard ceiling of the configurable capture-slot limit (L14) of [`DecodeLimits`] and
/// [`VerifyLimits`](crate::VerifyLimits). A configuration above it is rejected before any input is processed.
pub const MAX_SUPPORTED_CAPTURES_PER_CLOSURE: u16 = 4096;

/// The hard ceiling of the configurable function-type parameter limit (L15) of [`DecodeLimits`] and
/// [`VerifyLimits`](crate::VerifyLimits). A configuration above it is rejected before any input is processed.
pub const MAX_SUPPORTED_FUNCTION_TYPE_PARAMS: u16 = 4096;

/// A controlled encoding failure. Encoding a module the compiler built normally succeeds; the only
/// failure is a model that **cannot be represented** in the binary format (a count or length that
/// would overflow the `u32` the format reserves for it). The encoder returns this instead of
/// truncating, wrapping, or panicking, and it **never** hands back a partially serialized buffer.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum EncodeError {
    /// A count or length (named by `what`) exceeds [`MAX_FORMAT_FIELD`]. `value` is the offending
    /// count/length; `max` is the format limit.
    FieldTooLarge {
        what: &'static str,
        value: u64,
        max: u64,
    },
}

impl fmt::Display for EncodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EncodeError::FieldTooLarge { what, value, max } => write!(
                f,
                "{what} ({value}) exceeds the bytecode format limit of {max}; module is not representable"
            ),
        }
    }
}

impl std::error::Error for EncodeError {}

/// A controlled decoding failure. Decoding never panics; every malformed input yields one of
/// these.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum DecodeError {
    /// The leading magic bytes did not match [`MAGIC`].
    BadMagic,
    /// The format version is not the one this build supports.
    UnsupportedVersion { found: u16, expected: u16 },
    /// The input ended while more bytes were expected (truncated).
    UnexpectedEof,
    /// The host refused memory the decoder needed (a fallible reservation failed); not a format or limit violation.
    StorageUnavailable { what: &'static str },
    /// An unknown instruction opcode byte.
    BadOpcode(u8),
    /// An out-of-range tag for a small enum (named by `what`).
    BadTag { what: &'static str, value: u8 },
    /// A composite type-definition `kind` byte was not `0` (record), `1` (enum), `2` (intrinsic enum) or `3` (record
    /// with field flags, format v13).
    BadTypeDefKind { kind: u8 },
    /// A string field was not valid UTF-8.
    BadUtf8,
    /// A same-module reference index is out of range (named by `what`).
    IndexOutOfRange { what: &'static str },
    /// Bytes remained after a complete module was decoded.
    TrailingBytes,
    /// A decoder **load limit** was exceeded (named by `what`) — a controlled rejection enforced
    /// **during** decoding, before the proportional allocation.
    LimitExceeded { what: &'static str },

    // ---- v4 generics (A1.3) --------------------------------------------------------------
    /// A `CapabilityBits` byte set a reserved high-nibble bit (format v4).
    MalformedCapabilityBits { value: u8 },
    /// A type definition or function declares more than `max_type_params_per_decl` type parameters (L1).
    TooManyTypeParams { what: &'static str },
    /// An application (`TypeExpr::App`) nesting depth exceeds `max_instantiation_depth` (L4).
    InstantiationTooDeep,
    /// The [`DecodeLimits`] configuration itself is unsupported (named by `what`): e.g. an application
    /// depth limit above [`MAX_SUPPORTED_INSTANTIATION_DEPTH`]. Reported before any input is read.
    UnsupportedLimit {
        what: &'static str,
        configured: u64,
        supported_max: u64,
    },
    /// The serialized instance-table count exceeds `max_distinct_instantiations` (L3, decode side). The
    /// aggregate frozen universe (serialized + closure-generated) is re-checked at verify.
    InstantiationBudget,
    /// The aggregate `TypeExpr` node count exceeds `max_type_expr_nodes` (L5, decode side).
    TypeExprBudget,
    /// The aggregate generic-metadata byte estimate exceeds `max_generic_metadata_bytes` (L10, decode).
    MetadataBudget,
    /// A closed-table entry contained a `Param` (a closed type must be closed).
    OpenClosedType,
    /// Two serialized closed entries are the same structure (the table must be duplicate-free).
    DuplicateClosedType,
    /// A closed-argument reference named this entry's own index or a later one (not acyclic /
    /// topologically ordered) — doubles as the closed-type occurs-check.
    ClosedCycle,
    /// A `TypeExpr` tag byte is not a defined tag (`0x05`, `0x08`, `0x11..=0xFF`; `0x0C..=0x0F` are the format-8
    /// collection tags and `0x10` the format-13 opaque value leaf).
    UnknownTypeExprTag { value: u8 },
    /// A closed-table entry kind byte was neither `0x00` (instance) nor `0x01` (function type).
    UnknownClosedKind { value: u8 },
    /// A function kind byte was not `0` (plain) or `1` (closure body), or a plain function declared
    /// capture slots (format v5).
    MalformedFunctionKind,
    /// A capture-slot kind byte was neither `0` (value) nor `1` (cell) (format v5).
    MalformedCaptureSlot { value: u8 },
    /// A function type declares more parameters than `max_function_type_params` (L15).
    TooManyFunctionTypeParams,
    /// A closure body declares more capture slots than `max_captures_per_closure` (L14).
    TooManyCaptures,
    /// A closed-argument tag byte was not a primitive (`0x00..=0x04`, `0x0A`, the handle leaf `0x0B` or the opaque value
    /// leaf `0x10`) or a reference (`0x08`).
    MalformedClosedArg { value: u8 },
    /// A catalog-type import had a kind byte other than `0` (handle type) or `1` (value type), or a handle-type import
    /// followed a value-type import (format v13).
    MalformedImport { kind: u8 },
    /// A `TypeRef` tag byte was neither `Instance` (`0x00`) nor `Open` (`0x01`).
    UnknownTypeRefTag { value: u8 },
    /// A non-generic function used a `TypeRef::Open` other than as the element type of `CellNew` (it has no `tenv`
    /// to resolve an open construction against).
    OpenInNonGeneric,
    /// A non-generic function's type-expression table holds an open expression (a type parameter): the table of a
    /// function without type parameters may hold only closed types (used by `CellNew`).
    OpenTableInNonGeneric,
}

/// Configurable **decoder load limits**: bounds enforced **during** decoding, **before**
/// the allocation they guard, so a structurally representable but hostile module cannot force a large
/// allocation (the bounded amplification of KL-0011). They are a separate layer from the format's
/// representability limits (the `u32` field width) and from the verifier's admissibility budget
///. The defaults are **generous** (they reject no realistic M0 module); tighter values for
/// M0 homologation are proposed for ratification, not hard-coded as permanent language limits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DecodeLimits {
    /// Maximum total input length in bytes.
    pub max_input_len: usize,
    /// Maximum number of constants.
    pub max_constants: u32,
    /// Maximum number of functions.
    pub max_functions: u32,
    /// Maximum instructions per function. Independently, the module's total instructions are admitted against the
    /// supported module-wide cap (2^22) before each function's code is allocated.
    pub max_code_len: u32,
    /// Maximum length of a single string (name or string constant).
    pub max_string_len: u32,
    /// Maximum aggregate string bytes across the whole module.
    pub max_total_string_bytes: u64,
    /// Maximum parameter count per function signature (v2; in v4 the signature's `arity`). Bounded by the
    /// `arity` width (`u16`) and checked before the parameter-type loop. The tag vector is **not** pre-allocated to this count
    /// (BC-04): it grows as real input bytes are read, so a declared count cannot force an allocation
    /// larger than the input (`max_input_len`).
    pub max_params: u16,
    /// Maximum number of composite type definitions in the type-definition section (v3).
    pub max_type_defs: u32,
    /// Maximum fields in a single record definition (v3).
    pub max_record_fields: u16,
    /// Maximum variants in a single enum definition (v3).
    pub max_enum_variants: u16,
    /// Maximum positional payloads in a single enum variant (v3).
    pub max_variant_payloads: u16,

    // ---- v4 generics (A1.3; ratified initial Alpha defaults) -------------------------
    /// **L1** — maximum type parameters per definition/function (default 16; at most
    /// [`MAX_SUPPORTED_TYPE_PARAMS_PER_DECL`], otherwise [`DecodeError::UnsupportedLimit`] before any input is read).
    pub max_type_params_per_decl: u16,
    /// **L3** — maximum serialized instance-table entries that apply a generic definition (default 4096).
    /// The trivial entry `App(d, [])` of a non-generic definition does not count; the table may hold at
    /// most one per non-generic definition. The aggregate frozen universe (serialized + closure-generated)
    /// is re-checked against L3 at verify.
    pub max_distinct_instantiations: u32,
    /// **L4** — maximum `TypeExpr::App` nesting depth (default 32; at most
    /// [`MAX_SUPPORTED_INSTANTIATION_DEPTH`], otherwise [`DecodeError::UnsupportedLimit`]).
    pub max_instantiation_depth: u32,
    /// **L5** — maximum aggregate `TypeExpr` node count across the module at decode (default 65536). The
    /// *generated* node count is re-checked against this at verify.
    pub max_type_expr_nodes: u64,
    /// **L10** — maximum aggregate generic-metadata bytes at decode pre-allocation (default 16 MiB).
    pub max_generic_metadata_bytes: u64,

    // ---- v5 functions (A2) ------------------------------------------------------------
    /// **L14** — maximum capture slots per closure body (default 256; at most
    /// [`MAX_SUPPORTED_CAPTURES_PER_CLOSURE`], otherwise [`DecodeError::UnsupportedLimit`]). Checked before
    /// the slots are read.
    pub max_captures_per_closure: u16,
    /// **L15** — maximum parameters of one function type (default 255; at most
    /// [`MAX_SUPPORTED_FUNCTION_TYPE_PARAMS`], otherwise [`DecodeError::UnsupportedLimit`]). Checked before
    /// any parameter is read.
    pub max_function_type_params: u16,
}

impl Default for DecodeLimits {
    fn default() -> Self {
        // Provisional values from the initial resource-limit evaluation; generous
        // for M0, awaiting final human ratification. Not permanent limits for long-running desktop
        // apps; resource-limit layers are documented in the internals docs.
        DecodeLimits {
            max_input_len: 64 << 20,          // 64 MiB
            max_constants: 1 << 20,           // 1,048,576
            max_functions: 1 << 16,           // 65,536
            max_code_len: 1 << 20,            // 1,048,576 instructions/function
            max_string_len: 16 << 20,         // 16 MiB/string
            max_total_string_bytes: 64 << 20, // 64 MiB aggregate
            max_params: u16::MAX, // parameter count is already bounded by the arity width
            max_type_defs: 1 << 16, // 65,536 composite definitions per module
            max_record_fields: u16::MAX, // bounded by the u16 field-count width
            max_enum_variants: u16::MAX, // bounded by the u16 variant-count width
            max_variant_payloads: u16::MAX, // bounded by the u16 payload-count width
            // v4 generics — ratified initial Alpha defaults. Configurable,
            // evidence-subject, not benchmark-proven optimal.
            max_type_params_per_decl: 16,                           // L1
            max_distinct_instantiations: 4096,                      // L3
            max_instantiation_depth: 32,                            // L4
            max_type_expr_nodes: 65536,                             // L5
            max_generic_metadata_bytes: 16 << 20,                   // L10 (16 MiB)
            max_captures_per_closure: DEFAULT_CAPTURES_PER_CLOSURE, // L14
            max_function_type_params: DEFAULT_FUNCTION_TYPE_PARAMS, // L15
        }
    }
}

impl fmt::Display for DecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DecodeError::BadMagic => write!(f, "bad magic (not a Pura bytecode module)"),
            DecodeError::UnsupportedVersion { found, expected } => {
                write!(
                    f,
                    "unsupported format version {found} (expected {expected})"
                )
            }
            DecodeError::UnexpectedEof => write!(f, "unexpected end of input (truncated)"),
            DecodeError::StorageUnavailable { what } => {
                write!(f, "the host could not provide memory for the {what}")
            }
            DecodeError::BadOpcode(op) => write!(f, "unknown opcode {op}"),
            DecodeError::BadTag { what, value } => write!(f, "invalid {what} tag {value}"),
            DecodeError::BadTypeDefKind { kind } => {
                write!(f, "invalid type-definition kind byte {kind}")
            }
            DecodeError::BadUtf8 => write!(f, "invalid UTF-8 in a string constant"),
            DecodeError::IndexOutOfRange { what } => write!(f, "{what} index out of range"),
            DecodeError::TrailingBytes => write!(f, "trailing bytes after the module"),
            DecodeError::LimitExceeded { what } => write!(f, "decoder load limit exceeded: {what}"),
            DecodeError::MalformedCapabilityBits { value } => {
                write!(
                    f,
                    "malformed capability bits {value:#04x} (reserved bit set)"
                )
            }
            DecodeError::TooManyTypeParams { what } => {
                write!(f, "too many type parameters in {what} (exceeds L1)")
            }
            DecodeError::InstantiationTooDeep => {
                write!(f, "type application nesting too deep (exceeds L4)")
            }
            DecodeError::InstantiationBudget => {
                write!(f, "serialized instance-table count exceeds budget (L3)")
            }
            DecodeError::UnsupportedLimit {
                what,
                configured,
                supported_max,
            } => write!(
                f,
                "unsupported decoder limit configuration: {what} = {configured} (supported maximum {supported_max})"
            ),
            DecodeError::TypeExprBudget => write!(f, "type-expression node budget exceeded (L5)"),
            DecodeError::MetadataBudget => write!(f, "generic metadata byte budget exceeded (L10)"),
            DecodeError::OpenClosedType => write!(f, "closed-table entry contains an open Param"),
            DecodeError::DuplicateClosedType => {
                write!(f, "duplicate canonical entry in the closed type table")
            }
            DecodeError::ClosedCycle => {
                write!(
                    f,
                    "closed-type reference is not acyclic / topologically ordered"
                )
            }
            DecodeError::MalformedClosedArg { value } => {
                write!(f, "malformed closed-argument tag {value:#04x}")
            }
            DecodeError::MalformedImport { kind } => write!(
                f,
                "malformed catalog-type import (kind {kind:#04x}, or a handle type after a value type)"
            ),
            DecodeError::UnknownTypeExprTag { value } => {
                write!(f, "unknown type-expression tag {value:#04x}")
            }
            DecodeError::UnknownClosedKind { value } => {
                write!(f, "unknown closed-table entry kind {value:#04x}")
            }
            DecodeError::MalformedFunctionKind => {
                write!(f, "malformed function kind (unknown kind byte, or a plain function with captures)")
            }
            DecodeError::MalformedCaptureSlot { value } => {
                write!(f, "malformed capture-slot kind {value:#04x}")
            }
            DecodeError::TooManyFunctionTypeParams => {
                write!(f, "function type has too many parameters (exceeds L15)")
            }
            DecodeError::TooManyCaptures => {
                write!(f, "closure body has too many capture slots (exceeds L14)")
            }
            DecodeError::UnknownTypeRefTag { value } => {
                write!(f, "unknown TypeRef tag {value:#04x}")
            }
            DecodeError::OpenInNonGeneric => {
                write!(
                    f,
                    "TypeRef::Open used in a non-generic function outside CellNew"
                )
            }
            DecodeError::OpenTableInNonGeneric => {
                write!(
                    f,
                    "open type expression in a non-generic function's type table"
                )
            }
        }
    }
}

impl std::error::Error for DecodeError {}

// ---- Opcode bytes (stable) -------------------------------------------------------------

mod op {
    pub const LOAD_CONST: u8 = 0;
    pub const MOVE: u8 = 1;
    pub const INT_ARITH: u8 = 2;
    pub const FLOAT_ARITH: u8 = 3;
    pub const NEG_INT: u8 = 4;
    pub const NEG_FLOAT: u8 = 5;
    pub const NOT: u8 = 6;
    pub const INT_CMP: u8 = 7;
    pub const FLOAT_CMP: u8 = 8;
    pub const BOOL_EQ: u8 = 9;
    pub const STR_EQ: u8 = 10;
    pub const JUMP: u8 = 11;
    pub const JUMP_IF_FALSE: u8 = 12;
    pub const CALL: u8 = 13;
    pub const CALL_NATIVE: u8 = 14;
    pub const RETURN: u8 = 15;
    // Composite types (bytecode v3; A1.1–A1.2).
    pub const NEW_RECORD: u8 = 16;
    pub const GET_FIELD: u8 = 17;
    pub const SET_FIELD: u8 = 18;
    pub const NEW_ENUM: u8 = 19;
    pub const GET_TAG: u8 = 20;
    pub const GET_PAYLOAD: u8 = 21;
    pub const MATCH_DISPATCH: u8 = 22;
    pub const COMPOSITE_EQ: u8 = 23;
    // Generic value-polymorphic ops (bytecode v4; A1.3). Opcode numbers appended; no renumbering.
    pub const VALUE_EQ: u8 = 24;
    pub const VALUE_CMP: u8 = 25;
    // Functions and closures (bytecode v5; A2). Appended; no renumbering.
    pub const MAKE_FUNC: u8 = 26;
    pub const MAKE_CLOSURE: u8 = 27;
    pub const CALL_INDIRECT: u8 = 28;
    pub const GET_CAPTURE: u8 = 29;
    pub const CELL_NEW: u8 = 30;
    pub const CELL_GET: u8 = 31;
    pub const CELL_SET: u8 = 32;
    pub const LOAD_SELF: u8 = 33;
    pub const CLEANUP_PUSH_CLOSURE: u8 = 34;
    pub const CLEANUP_PUSH_DISPOSE: u8 = 35;
    pub const CLEANUP_RUN: u8 = 36;
    pub const ERR_APPEND: u8 = 37;
    // Format v8 (A5): collections and weak references.
    pub const COLL_NEW: u8 = 38;
    pub const COLL_EXTEND: u8 = 39;
    pub const INDEX_GET: u8 = 40;
    pub const INDEX_SET: u8 = 41;
    pub const LEN: u8 = 42;
    pub const ITER_INIT: u8 = 43;
    pub const ITER_NEXT: u8 = 44;
    pub const MAKE_WEAK: u8 = 45;
    pub const UPGRADE: u8 = 46;
    pub const CALL_NATIVE_T: u8 = 47;
    // Format v9 (experimental): open upvalues.
    pub const UPVAL_OPEN: u8 = 48;
    pub const UPVAL_CLOSE: u8 = 49;
    pub const GET_UPVAL: u8 = 50;
    pub const SET_UPVAL: u8 = 51;
    // Register-operand collection key operation (format 10). Appended; no renumbering.
    pub const COLL_KEY: u8 = 52;
    // Map match (format 11). Appended; no renumbering.
    pub const MAP_MATCH: u8 = 53;
    // Typed map index write (format 12). Appended; no renumbering.
    pub const MAP_SET_INT: u8 = 54;
    // Integer bit operation (format 13). Appended; no renumbering.
    pub const INT_BITS: u8 = 55;
}

/// `TypeExpr` wire tags (format v8). `0x00..=0x04` and `0x0A` (`Error`) primitives, `0x0B` + `u16` a handle leaf,
/// `0x06` `Param`, `0x07` `App`, `0x09` `Func`, `0x0C..=0x0F` `List`/`Map`/`Set`/`Weak` (the tag implies the argument
/// count). `0x05`, `0x08` and `≥0x10` are rejected.
mod te {
    pub const PARAM: u8 = 0x06;
    pub const APP: u8 = 0x07;
    pub const FUNC: u8 = 0x09;
    pub const COLL_FIRST: u8 = 0x0C;
    pub const COLL_LAST: u8 = 0x0F;
}

/// Closed-argument wire tags (format v5): `0x00..=0x04` primitives, `0x08` reference.
mod ia {
    pub const CLOSED_REF: u8 = 0x08;
}

/// Closed-table entry kinds (format v5).
mod ck {
    pub const INSTANCE: u8 = 0x00;
    pub const FUNC_TYPE: u8 = 0x01;
    /// Format v8: a collection or weak type (`u8 ctor` `0..=3`, then exactly `arity(ctor)` closed arguments).
    pub const COLL: u8 = 0x02;
}

/// Function kinds and capture-slot kinds (format v5).
mod fk {
    pub const PLAIN: u8 = 0;
    pub const CLOSURE_BODY: u8 = 1;
    pub const SLOT_VALUE: u8 = 0;
    pub const SLOT_CELL: u8 = 1;
}

/// `TypeRef` wire tags (format v4).
mod tr {
    pub const INSTANCE: u8 = 0x00;
    pub const OPEN: u8 = 0x01;
}

/// Constant tag bytes (stable).
mod ctag {
    pub const INT: u8 = 0;
    pub const FLOAT: u8 = 1;
    pub const STR: u8 = 2;
    pub const BOOL: u8 = 3;
    pub const UNIT: u8 = 4;
}

fn num_binop_tag(op: NumBinOp) -> u8 {
    match op {
        NumBinOp::Add => 0,
        NumBinOp::Sub => 1,
        NumBinOp::Mul => 2,
        NumBinOp::Div => 3,
        NumBinOp::Rem => 4,
    }
}

fn num_binop_from(tag: u8) -> Result<NumBinOp, DecodeError> {
    match tag {
        0 => Ok(NumBinOp::Add),
        1 => Ok(NumBinOp::Sub),
        2 => Ok(NumBinOp::Mul),
        3 => Ok(NumBinOp::Div),
        4 => Ok(NumBinOp::Rem),
        v => Err(DecodeError::BadTag {
            what: "NumBinOp",
            value: v,
        }),
    }
}

fn cmp_tag(op: CmpOp) -> u8 {
    match op {
        CmpOp::Lt => 0,
        CmpOp::Le => 1,
        CmpOp::Gt => 2,
        CmpOp::Ge => 3,
        CmpOp::Eq => 4,
        CmpOp::Ne => 5,
    }
}

fn cmp_from(tag: u8) -> Result<CmpOp, DecodeError> {
    match tag {
        0 => Ok(CmpOp::Lt),
        1 => Ok(CmpOp::Le),
        2 => Ok(CmpOp::Gt),
        3 => Ok(CmpOp::Ge),
        4 => Ok(CmpOp::Eq),
        5 => Ok(CmpOp::Ne),
        v => Err(DecodeError::BadTag {
            what: "CmpOp",
            value: v,
        }),
    }
}

// ---- Writer ----------------------------------------------------------------------------

#[derive(Default)]
struct Writer {
    out: Vec<u8>,
}

impl Writer {
    fn u8(&mut self, v: u8) {
        self.out.push(v);
    }
    fn u16(&mut self, v: u16) {
        self.out.extend_from_slice(&v.to_le_bytes());
    }
    fn u32(&mut self, v: u32) {
        self.out.extend_from_slice(&v.to_le_bytes());
    }
    fn u64(&mut self, v: u64) {
        self.out.extend_from_slice(&v.to_le_bytes());
    }
    fn i64(&mut self, v: i64) {
        self.out.extend_from_slice(&v.to_le_bytes());
    }
    fn reg(&mut self, r: Reg) {
        self.u32(r.0);
    }
    /// Length-prefixed bytes (`u32` length, then the bytes). Fails (before writing anything) if the
    /// length is not representable in the format's `u32` field.
    fn bytes(&mut self, b: &[u8], what: &'static str) -> Result<(), EncodeError> {
        self.u32(field_u32(b.len(), what)?);
        self.out.extend_from_slice(b);
        Ok(())
    }
}

/// Validates that a collection length / count fits the `u32` the format uses for every count and
/// length, returning the checked `u32` or a controlled [`EncodeError`].
///
/// **Representability.** The format caps each count and length at [`MAX_FORMAT_FIELD`]. The
/// encoder **never** truncates, wraps, or panics: a non-representable field yields `FieldTooLarge`
/// and no artifact is produced. For every module the M0 compiler can build this holds by
/// construction; the check exists so the contract is enforced *mechanically*, not merely argued.
///
/// This function is **pure over its numeric argument** (it never touches the collection), so the
/// boundary — zero, representable values, the maximum, and the first non-representable value — is
/// unit-tested directly, with no giant allocation.
fn field_u32(n: usize, what: &'static str) -> Result<u32, EncodeError> {
    u32::try_from(n).map_err(|_| EncodeError::FieldTooLarge {
        what,
        value: n as u64,
        max: MAX_FORMAT_FIELD,
    })
}

/// A `usize` count that must fit `u16` (e.g. a function's parameter count, bounded by `arity`).
fn field_u16(n: usize, what: &'static str) -> Result<u16, EncodeError> {
    u16::try_from(n).map_err(|_| EncodeError::FieldTooLarge {
        what,
        value: n as u64,
        max: u16::MAX as u64,
    })
}

// ---- Reader (bounds-checked) -----------------------------------------------------------

struct Reader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(buf: &'a [u8]) -> Self {
        Reader { buf, pos: 0 }
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], DecodeError> {
        let end = self.pos.checked_add(n).ok_or(DecodeError::UnexpectedEof)?;
        if end > self.buf.len() {
            return Err(DecodeError::UnexpectedEof);
        }
        let s = &self.buf[self.pos..end];
        self.pos = end;
        Ok(s)
    }

    fn u8(&mut self) -> Result<u8, DecodeError> {
        Ok(self.take(1)?[0])
    }
    fn u16(&mut self) -> Result<u16, DecodeError> {
        let b = self.take(2)?;
        Ok(u16::from_le_bytes([b[0], b[1]]))
    }
    fn u32(&mut self) -> Result<u32, DecodeError> {
        let b = self.take(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }
    fn u64(&mut self) -> Result<u64, DecodeError> {
        let b = self.take(8)?;
        let mut a = [0u8; 8];
        a.copy_from_slice(b);
        Ok(u64::from_le_bytes(a))
    }
    fn i64(&mut self) -> Result<i64, DecodeError> {
        Ok(self.u64()? as i64)
    }
    fn reg(&mut self) -> Result<Reg, DecodeError> {
        Ok(Reg(self.u32()?))
    }
    fn at_end(&self) -> bool {
        self.pos == self.buf.len()
    }

    /// Input bytes not yet consumed.
    fn remaining(&self) -> usize {
        self.buf.len() - self.pos
    }
}

// ---- Encoding --------------------------------------------------------------------------

/// Encodes a module to a deterministic byte buffer.
///
/// For every representable module this produces the same bytes as before (the format is unchanged);
/// it is **fallible only** for a model whose counts/lengths cannot fit the format's `u32` fields,
/// which yields a controlled [`EncodeError`]. On failure the partially filled buffer is dropped and
/// **never returned** — no partially serialized artifact escapes.
///
/// # Errors
/// Returns [`EncodeError::FieldTooLarge`] if the constant-pool count, the function-table count, a
/// function name's byte length, a string constant's byte length, or a function's code length
/// exceeds [`MAX_FORMAT_FIELD`]. Register / constant / function / native / offset operands and
/// `arity` / `argc` / `num_registers` are already held at the format's width in the model, so they
/// need no narrowing conversion and cannot overflow here.
pub fn encode(module: &BytecodeModule) -> Result<Vec<u8>, EncodeError> {
    let mut w = Writer::default();
    w.out.extend_from_slice(&MAGIC);
    w.u16(module.format_version);
    // Constant pool.
    w.u32(field_u32(
        module.consts.entries().len(),
        "constant-pool count",
    )?);
    for c in module.consts.entries() {
        enc_const(&mut w, c)?;
    }
    // Type-definition section (v3). Placed after the constant pool and
    // before the function table so signatures referencing composites resolve in one forward pass.
    w.u32(field_u32(module.type_defs.len(), "type-definition count")?);
    for t in &module.type_defs {
        enc_type_def(&mut w, t)?;
    }
    // Closed type table (format v5): canonical closed instances and function types, topologically ordered.
    // Placed after the type-definition section and before the function table (functions reference them).
    w.u32(field_u32(module.closed.len(), "closed-table count")?);
    for e in &module.closed {
        enc_closed_entry(&mut w, e)?;
    }
    // Imports (format v13): placed after the closed type table and before the function table.
    enc_imports(&mut w, &module.imports)?;
    // Functions.
    w.u32(field_u32(module.functions.len(), "function-table count")?);
    for f in &module.functions {
        enc_function(&mut w, f)?;
    }
    Ok(w.out)
}

/// Encode the imports section (format v13): the native imports (`u32` index, name, `u16` contract version), then the
/// catalog-type imports, each list preceded by its `u32` count. A catalog-type import is a kind byte (`0` handle type,
/// `1` opaque value type), the `u16` id, the name and the `u16` contract version; handle types come first.
fn enc_imports(w: &mut Writer, imports: &crate::Imports) -> Result<(), EncodeError> {
    w.u32(field_u32(imports.natives.len(), "native-import count")?);
    for i in &imports.natives {
        w.u32(i.index);
        w.bytes(i.id.name.as_bytes(), "import-name length")?;
        w.u16(i.id.version);
    }
    w.u32(field_u32(
        imports
            .handle_types
            .len()
            .saturating_add(imports.value_types.len()),
        "catalog-type import count",
    )?);
    for i in &imports.handle_types {
        w.u8(TYPE_IMPORT_HANDLE);
        w.u16(i.handle);
        w.bytes(i.id.name.as_bytes(), "import-name length")?;
        w.u16(i.id.version);
    }
    for i in &imports.value_types {
        w.u8(TYPE_IMPORT_VALUE);
        w.u16(i.ty);
        w.bytes(i.id.name.as_bytes(), "import-name length")?;
        w.u16(i.id.version);
    }
    Ok(())
}

/// The kind byte of a handle-type import (format v13).
const TYPE_IMPORT_HANDLE: u8 = 0;
/// The kind byte of an opaque value-type import (format v13).
const TYPE_IMPORT_VALUE: u8 = 1;

/// Encode a `CapabilityBits` byte (format v4). The in-memory value already satisfies the reserved-bit
/// invariant (constructed only by the decoder, which validates it, or the compiler).
fn enc_cap_bits(w: &mut Writer, c: CapabilityBits) {
    w.u8(c.0);
}

/// Encode an open [`TypeExpr`] (format v4): a primitive byte, `Param` + `u16 k`, or `App` + `u32 base` +
/// `u16 n_args` + the args. Bounded in the model by construction; the decoder enforces L4/L5.
fn enc_type_expr(w: &mut Writer, t: &TypeExpr) -> Result<(), EncodeError> {
    match t {
        TypeExpr::Prim(p) => enc_prim(w, *p),
        TypeExpr::Param(k) => {
            w.u8(te::PARAM);
            w.u16(*k);
        }
        TypeExpr::App { base, args } => {
            w.u8(te::APP);
            w.u32(*base);
            w.u16(field_u16(args.len(), "type-application argument count")?);
            for a in args {
                enc_type_expr(w, a)?;
            }
        }
        TypeExpr::Func { params, ret } => {
            w.u8(te::FUNC);
            w.u16(field_u16(params.len(), "function-type parameter count")?);
            for p in params {
                enc_type_expr(w, p)?;
            }
            enc_type_expr(w, ret)?;
        }
        TypeExpr::Coll { ctor, args } => {
            if args.len() != ctor.arity() {
                return Err(EncodeError::FieldTooLarge {
                    what: "collection type argument count",
                    value: args.len() as u64,
                    max: ctor.arity() as u64,
                });
            }
            w.u8(te::COLL_FIRST + ctor.index());
            for a in args {
                enc_type_expr(w, a)?;
            }
        }
    }
    Ok(())
}

/// Encode a primitive leaf: its tag byte, followed by the `u16` handle-type id for a handle (v6).
fn enc_prim(w: &mut Writer, p: PrimTy) {
    w.u8(p.to_byte());
    if let PrimTy::Handle(id) | PrimTy::Opaque(id) = p {
        w.u16(id);
    }
}

/// Encode one closed argument: a primitive byte, or the reference tag plus a `u32` index.
fn enc_closed_arg(w: &mut Writer, a: &ClosedArg) {
    match a {
        ClosedArg::Prim(p) => enc_prim(w, *p),
        ClosedArg::Ref(idx) => {
            w.u8(ia::CLOSED_REF);
            w.u32(*idx);
        }
    }
}

/// Encode one closed-table entry (format v5): the kind byte, then an instance (`u32 base`, `u16 n_args`,
/// the args) or a function type (`u16 n_params`, the params, the return).
fn enc_closed_entry(w: &mut Writer, e: &ClosedEntry) -> Result<(), EncodeError> {
    match e {
        ClosedEntry::Instance(i) => {
            w.u8(ck::INSTANCE);
            w.u32(i.base);
            w.u16(field_u16(i.args.len(), "instance argument count")?);
            for a in &i.args {
                enc_closed_arg(w, a);
            }
        }
        ClosedEntry::Func(f) => {
            w.u8(ck::FUNC_TYPE);
            w.u16(field_u16(f.params.len(), "function-type parameter count")?);
            for a in &f.params {
                enc_closed_arg(w, a);
            }
            enc_closed_arg(w, &f.ret);
        }
        ClosedEntry::Coll(c) => {
            if c.args.len() != c.ctor.arity() {
                return Err(EncodeError::FieldTooLarge {
                    what: "collection type argument count",
                    value: c.args.len() as u64,
                    max: c.ctor.arity() as u64,
                });
            }
            w.u8(ck::COLL);
            w.u8(c.ctor.index());
            for a in &c.args {
                enc_closed_arg(w, a);
            }
        }
    }
    Ok(())
}

/// Encode a [`TypeRef`] operand (format v4).
fn enc_type_ref(w: &mut Writer, t: TypeRef) {
    match t {
        TypeRef::Instance(i) => {
            w.u8(tr::INSTANCE);
            w.u32(i);
        }
        TypeRef::Open(e) => {
            w.u8(tr::OPEN);
            w.u32(e);
        }
    }
}

/// Encode one generic-capable type definition (format v4): `kind` byte (`0` record / `1` enum / `2` intrinsic enum /
/// `3` record with private fields), name, `u16 n_params`, the `n_params` capability bytes, then the record fields /
/// enum variants with open `TypeExpr` slots. A record with no private field is kind `0`, with exactly the kind-`0`
/// layout; one with a private field is kind `3`, whose fields each carry a flags byte after their type (bit 0:
/// private). The kind is chosen from the flags actually written, so the encoding is canonical.
fn enc_type_def(w: &mut Writer, t: &TypeDef) -> Result<(), EncodeError> {
    match t {
        TypeDef::Record {
            name,
            params,
            fields,
            visibility,
        } => {
            let flagged = (0..fields.len()).any(|k| visibility.is_private(k));
            w.u8(if flagged {
                RECORD_KIND_WITH_FIELD_FLAGS
            } else {
                0
            });
            w.bytes(name.as_bytes(), "type-definition name length")?;
            w.u16(field_u16(params.len(), "type-parameter count")?);
            for c in params {
                enc_cap_bits(w, *c);
            }
            w.u16(field_u16(fields.len(), "record field count")?);
            for (k, (fname, fty)) in fields.iter().enumerate() {
                w.bytes(fname.as_bytes(), "record field-name length")?;
                enc_type_expr(w, fty)?;
                if flagged {
                    w.u8(if visibility.is_private(k) {
                        FIELD_FLAG_PRIVATE
                    } else {
                        0
                    });
                }
            }
        }
        TypeDef::Enum {
            name,
            params,
            variants,
            intrinsic,
        } => {
            // Kind `1` is an ordinary enum (unchanged layout); kind `2` is an intrinsic prelude enum, followed by its
            // marker byte, then the same layout.
            match intrinsic {
                None => w.u8(1),
                Some(i) => {
                    w.u8(2);
                    w.u8(i.to_byte());
                }
            }
            w.bytes(name.as_bytes(), "type-definition name length")?;
            w.u16(field_u16(params.len(), "type-parameter count")?);
            for c in params {
                enc_cap_bits(w, *c);
            }
            w.u16(field_u16(variants.len(), "enum variant count")?);
            for v in variants {
                w.bytes(v.name.as_bytes(), "enum variant-name length")?;
                w.u16(field_u16(v.payloads.len(), "enum payload count")?);
                for p in &v.payloads {
                    enc_type_expr(w, p)?;
                }
            }
        }
    }
    Ok(())
}

fn enc_const(w: &mut Writer, c: &Const) -> Result<(), EncodeError> {
    match c {
        Const::Int(v) => {
            w.u8(ctag::INT);
            w.i64(*v);
        }
        Const::Float(bits) => {
            w.u8(ctag::FLOAT);
            w.u64(bits.0);
        }
        Const::Str(s) => {
            w.u8(ctag::STR);
            w.bytes(s.as_bytes(), "string-constant length")?;
        }
        Const::Bool(b) => {
            w.u8(ctag::BOOL);
            w.u8(u8::from(*b));
        }
        Const::Unit => w.u8(ctag::UNIT),
    }
    Ok(())
}

fn enc_function(w: &mut Writer, f: &FunctionChunk) -> Result<(), EncodeError> {
    w.bytes(f.name.as_bytes(), "function-name length")?;
    w.u16(f.arity);
    w.u32(f.num_registers);
    w.u8(match f.kind {
        FunctionKind::Plain => fk::PLAIN,
        FunctionKind::ClosureBody => fk::CLOSURE_BODY,
    });
    // v4 signature block: generic-parameter bounds, open-`TypeExpr` signature (params + ret),
    // the function-owned open-`TypeExpr` table, then the code.
    w.u16(field_u16(
        f.generic_params.len(),
        "generic-parameter count",
    )?);
    for c in &f.generic_params {
        enc_cap_bits(w, *c);
    }
    // params_ty: exactly `arity` entries (verifier enforces equality).
    for p in &f.params_ty {
        enc_type_expr(w, p)?;
    }
    enc_type_expr(w, &f.ret_ty)?;
    w.u16(field_u16(f.captures.len(), "capture-slot count")?);
    for c in &f.captures {
        w.u8(match c.kind {
            CaptureKind::Value => fk::SLOT_VALUE,
            CaptureKind::Cell => fk::SLOT_CELL,
        });
        enc_type_expr(w, &c.ty)?;
    }
    w.u32(field_u32(
        f.type_exprs.len(),
        "open-type-expr table length",
    )?);
    for t in &f.type_exprs {
        enc_type_expr(w, t)?;
    }
    w.u32(field_u32(f.code.len(), "code length")?);
    for i in &f.code {
        enc_instr(w, i)?;
    }
    Ok(())
}

fn enc_instr(w: &mut Writer, i: &Instr) -> Result<(), EncodeError> {
    // Variants carrying non-`Copy` operands (register/arm/targ vectors) are encoded by reference first.
    match i {
        Instr::NewRecord {
            dst,
            ty,
            field_regs,
        } => {
            w.u8(op::NEW_RECORD);
            w.reg(*dst);
            enc_type_ref(w, *ty);
            w.u16(field_u16(
                field_regs.len(),
                "record-constructor field count",
            )?);
            for r in field_regs {
                w.reg(*r);
            }
            return Ok(());
        }
        Instr::NewEnum {
            dst,
            ty,
            variant,
            arg_regs,
        } => {
            w.u8(op::NEW_ENUM);
            w.reg(*dst);
            enc_type_ref(w, *ty);
            w.u16(*variant);
            w.u16(field_u16(
                arg_regs.len(),
                "enum-constructor argument count",
            )?);
            for r in arg_regs {
                w.reg(*r);
            }
            return Ok(());
        }
        // v4: `Call` carries a `targs` vector (non-`Copy`), so it is encoded by reference here.
        Instr::Call {
            func,
            base,
            argc,
            dst,
            targs,
        } => {
            w.u8(op::CALL);
            w.u32(func.0);
            w.reg(*base);
            w.u16(*argc);
            w.reg(*dst);
            w.u16(field_u16(targs.len(), "call type-argument count")?);
            for t in targs {
                enc_type_expr(w, t)?;
            }
            return Ok(());
        }
        Instr::MakeFunc { dst, func, targs } => {
            w.u8(op::MAKE_FUNC);
            w.reg(*dst);
            w.u32(func.0);
            w.u16(field_u16(targs.len(), "make-func type-argument count")?);
            for t in targs {
                enc_type_expr(w, t)?;
            }
            return Ok(());
        }
        Instr::CleanupPushClosure { func, targs, caps } => {
            w.u8(op::CLEANUP_PUSH_CLOSURE);
            w.u32(func.0);
            w.u16(field_u16(
                targs.len(),
                "cleanup closure type-argument count",
            )?);
            for t in targs {
                enc_type_expr(w, t)?;
            }
            w.u16(field_u16(caps.len(), "cleanup closure capture count")?);
            for r in caps {
                w.reg(*r);
            }
            return Ok(());
        }
        Instr::MakeClosure {
            dst,
            func,
            targs,
            caps,
        } => {
            w.u8(op::MAKE_CLOSURE);
            w.reg(*dst);
            w.u32(func.0);
            w.u16(field_u16(targs.len(), "make-closure type-argument count")?);
            for t in targs {
                enc_type_expr(w, t)?;
            }
            w.u16(field_u16(caps.len(), "make-closure capture count")?);
            for r in caps {
                w.reg(*r);
            }
            return Ok(());
        }
        Instr::MatchDispatch {
            scrutinee,
            arms,
            default,
        } => {
            w.u8(op::MATCH_DISPATCH);
            w.reg(*scrutinee);
            w.u16(field_u16(arms.len(), "match arm count")?);
            for (tag, target) in arms {
                w.u16(*tag);
                w.u32(target.0);
            }
            w.u32(default.0);
            return Ok(());
        }
        _ => {}
    }
    match *i {
        Instr::LoadConst { dst, k } => {
            w.u8(op::LOAD_CONST);
            w.reg(dst);
            w.u32(k.0);
        }
        Instr::Move { dst, src } => {
            w.u8(op::MOVE);
            w.reg(dst);
            w.reg(src);
        }
        Instr::IntArith { op, dst, a, b } => enc_arith(w, op::INT_ARITH, op, dst, a, b),
        Instr::FloatArith { op, dst, a, b } => enc_arith(w, op::FLOAT_ARITH, op, dst, a, b),
        Instr::IntBits { op: bop, dst, a, b } => {
            w.u8(op::INT_BITS);
            w.u8(bop.to_byte());
            w.reg(dst);
            w.reg(a);
            w.reg(b);
        }
        Instr::NegInt { dst, a } => {
            w.u8(op::NEG_INT);
            w.reg(dst);
            w.reg(a);
        }
        Instr::NegFloat { dst, a } => {
            w.u8(op::NEG_FLOAT);
            w.reg(dst);
            w.reg(a);
        }
        Instr::Not { dst, a } => {
            w.u8(op::NOT);
            w.reg(dst);
            w.reg(a);
        }
        Instr::IntCmp { op, dst, a, b } => enc_cmp(w, op::INT_CMP, op, dst, a, b),
        Instr::FloatCmp { op, dst, a, b } => enc_cmp(w, op::FLOAT_CMP, op, dst, a, b),
        Instr::BoolEq { ne, dst, a, b } => enc_eq(w, op::BOOL_EQ, ne, dst, a, b),
        Instr::StrEq { ne, dst, a, b } => enc_eq(w, op::STR_EQ, ne, dst, a, b),
        Instr::CompositeEq { ne, dst, a, b } => enc_eq(w, op::COMPOSITE_EQ, ne, dst, a, b),
        Instr::Jump { target } => {
            w.u8(op::JUMP);
            w.u32(target.0);
        }
        Instr::JumpIfFalse { cond, target } => {
            w.u8(op::JUMP_IF_FALSE);
            w.reg(cond);
            w.u32(target.0);
        }
        Instr::ValueEq { ne, dst, a, b } => enc_eq(w, op::VALUE_EQ, ne, dst, a, b),
        Instr::ValueCmp { op, dst, a, b } => enc_cmp(w, op::VALUE_CMP, op, dst, a, b),
        Instr::CallNative {
            native,
            base,
            argc,
            dst,
        } => {
            w.u8(op::CALL_NATIVE);
            w.u32(native.0);
            w.reg(base);
            w.u16(argc);
            w.reg(dst);
        }
        Instr::Return { src } => {
            w.u8(op::RETURN);
            match src {
                Some(r) => {
                    w.u8(1);
                    w.reg(r);
                }
                None => w.u8(0),
            }
        }
        Instr::GetField {
            dst,
            src,
            field_idx,
        } => {
            w.u8(op::GET_FIELD);
            w.reg(dst);
            w.reg(src);
            w.u16(field_idx);
        }
        Instr::SetField {
            target,
            field_idx,
            value,
        } => {
            w.u8(op::SET_FIELD);
            w.reg(target);
            w.u16(field_idx);
            w.reg(value);
        }
        Instr::GetTag { dst, src } => {
            w.u8(op::GET_TAG);
            w.reg(dst);
            w.reg(src);
        }
        Instr::GetPayload {
            dst,
            src,
            variant,
            slot,
        } => {
            w.u8(op::GET_PAYLOAD);
            w.reg(dst);
            w.reg(src);
            w.u16(variant);
            w.u16(slot);
        }
        Instr::CallIndirect { base, argc, callee } => {
            w.u8(op::CALL_INDIRECT);
            w.reg(base);
            w.u16(argc);
            w.reg(callee);
        }
        Instr::GetCapture { dst, idx } => {
            w.u8(op::GET_CAPTURE);
            w.reg(dst);
            w.u16(idx);
        }
        Instr::CellNew { dst, src, ty } => {
            w.u8(op::CELL_NEW);
            w.reg(dst);
            w.reg(src);
            enc_type_ref(w, ty);
        }
        Instr::CellGet { dst, cell } => {
            w.u8(op::CELL_GET);
            w.reg(dst);
            w.reg(cell);
        }
        Instr::CellSet { cell, src } => {
            w.u8(op::CELL_SET);
            w.reg(cell);
            w.reg(src);
        }
        Instr::LoadSelf { dst } => {
            w.u8(op::LOAD_SELF);
            w.reg(dst);
        }
        Instr::UpvalOpen { dst, src, ty } => {
            w.u8(op::UPVAL_OPEN);
            w.reg(dst);
            w.reg(src);
            enc_type_ref(w, ty);
        }
        Instr::UpvalClose { reg } => {
            w.u8(op::UPVAL_CLOSE);
            w.reg(reg);
        }
        Instr::GetUpval { dst, idx } => {
            w.u8(op::GET_UPVAL);
            w.reg(dst);
            w.u16(idx);
        }
        Instr::SetUpval { idx, src } => {
            w.u8(op::SET_UPVAL);
            w.u16(idx);
            w.reg(src);
        }
        Instr::CollKey {
            op: kop,
            dst,
            coll,
            key,
        } => {
            w.u8(op::COLL_KEY);
            w.u8(kop.to_byte());
            w.reg(dst);
            w.reg(coll);
            w.reg(key);
        }
        Instr::CleanupPushDispose { handle, ty } => {
            w.u8(op::CLEANUP_PUSH_DISPOSE);
            w.reg(handle);
            w.u16(ty);
        }
        Instr::CleanupRun { dst, ctx } => {
            w.u8(op::CLEANUP_RUN);
            w.reg(dst);
            match ctx {
                None => w.u8(0),
                Some(c) => {
                    w.u8(1);
                    w.reg(c);
                }
            }
        }
        Instr::ErrAppend {
            dst,
            primary,
            secondary,
        } => {
            w.u8(op::ERR_APPEND);
            w.reg(dst);
            w.reg(primary);
            w.reg(secondary);
        }
        Instr::CollNew { dst, ty, reserve } => {
            w.u8(op::COLL_NEW);
            w.reg(dst);
            enc_type_ref(w, ty);
            w.u32(reserve);
        }
        Instr::CollExtend { coll, base, count } => {
            w.u8(op::COLL_EXTEND);
            w.reg(coll);
            w.reg(base);
            w.u16(count);
        }
        Instr::IndexGet { dst, coll, key } => {
            w.u8(op::INDEX_GET);
            w.reg(dst);
            w.reg(coll);
            w.reg(key);
        }
        Instr::IndexSet { coll, key, src } => {
            w.u8(op::INDEX_SET);
            w.reg(coll);
            w.reg(key);
            w.reg(src);
        }
        Instr::Len { dst, coll } => {
            w.u8(op::LEN);
            w.reg(dst);
            w.reg(coll);
        }
        Instr::IterInit { state, coll, mode } => {
            w.u8(op::ITER_INIT);
            w.reg(state);
            w.reg(coll);
            w.u8(mode.to_byte());
        }
        Instr::IterNext {
            state,
            dst,
            dst2,
            exit,
        } => {
            w.u8(op::ITER_NEXT);
            w.reg(state);
            w.reg(dst);
            match dst2 {
                None => w.u8(0),
                Some(d) => {
                    w.u8(1);
                    w.reg(d);
                }
            }
            w.u32(exit.0);
        }
        Instr::MapMatch {
            op: mop,
            map,
            key,
            dst,
            val,
            none,
        } => {
            w.u8(op::MAP_MATCH);
            w.u8(mop.to_byte());
            w.reg(map);
            w.reg(key);
            match dst {
                None => w.u8(0),
                Some(d) => {
                    w.u8(1);
                    w.reg(d);
                }
            }
            w.u8(val.to_byte());
            w.u32(none.0);
        }
        Instr::MapSetInt { map, key, src, val } => {
            w.u8(op::MAP_SET_INT);
            w.reg(map);
            w.reg(key);
            w.reg(src);
            w.u8(val.to_byte());
        }
        Instr::MakeWeak { dst, src } => {
            w.u8(op::MAKE_WEAK);
            w.reg(dst);
            w.reg(src);
        }
        Instr::Upgrade { dst, src, ty } => {
            w.u8(op::UPGRADE);
            w.reg(dst);
            w.reg(src);
            enc_type_ref(w, ty);
        }
        Instr::CallNativeT {
            native,
            base,
            argc,
            dst,
            ret,
        } => {
            w.u8(op::CALL_NATIVE_T);
            w.u32(native.0);
            w.reg(base);
            w.u16(argc);
            w.reg(dst);
            enc_type_ref(w, ret);
        }
        // Handled by reference at the top of the function (non-Copy operands).
        Instr::CleanupPushClosure { .. }
        | Instr::NewRecord { .. }
        | Instr::NewEnum { .. }
        | Instr::MatchDispatch { .. }
        | Instr::MakeFunc { .. }
        | Instr::MakeClosure { .. }
        | Instr::Call { .. } => {
            unreachable!("vec-carrying instrs are encoded by reference above")
        }
    }
    Ok(())
}

fn enc_arith(w: &mut Writer, opcode: u8, op: NumBinOp, dst: Reg, a: Reg, b: Reg) {
    w.u8(opcode);
    w.u8(num_binop_tag(op));
    w.reg(dst);
    w.reg(a);
    w.reg(b);
}

fn enc_cmp(w: &mut Writer, opcode: u8, op: CmpOp, dst: Reg, a: Reg, b: Reg) {
    w.u8(opcode);
    w.u8(cmp_tag(op));
    w.reg(dst);
    w.reg(a);
    w.reg(b);
}

/// Decodes a strict boolean flag: exactly `0` or `1`. Any other byte is a controlled `BadTag`
/// (fail-closed), used where the format requires a canonical flag (e.g. `CompositeEq`'s `ne`).
fn dec_bool(v: u8, what: &'static str) -> Result<bool, DecodeError> {
    match v {
        0 => Ok(false),
        1 => Ok(true),
        value => Err(DecodeError::BadTag { what, value }),
    }
}

fn enc_eq(w: &mut Writer, opcode: u8, ne: bool, dst: Reg, a: Reg, b: Reg) {
    w.u8(opcode);
    w.u8(u8::from(ne));
    w.reg(dst);
    w.reg(a);
    w.reg(b);
}

// ---- Decoding --------------------------------------------------------------------------

/// Decodes a module from untrusted bytes. Never panics; every malformed input yields a
/// [`DecodeError`]. Performs structural decoding plus a well-formedness check of same-module
/// reference indices (constant indices, jump targets, Pura-function indices). Deeper semantic
/// checks (register initialization, control flow, arity, native registry) are the verifier
/// (step 7) and are not done here.
///
/// # Errors
/// Returns a [`DecodeError`] for bad magic, an unsupported version, truncation, an unknown
/// opcode/tag, invalid UTF-8, an out-of-range index, or trailing bytes.
pub fn decode(bytes: &[u8]) -> Result<BytecodeModule, DecodeError> {
    decode_with_limits(bytes, &DecodeLimits::default())
}

/// Like [`decode`], but with explicit [`DecodeLimits`] enforced **during** decoding. Every
/// count/length is checked against its limit **before** the proportional allocation; a violation is a
/// controlled [`DecodeError::LimitExceeded`], never an oversized allocation.
///
/// # Errors
/// Any [`DecodeError`], including `LimitExceeded` when a load limit is reached.
pub fn decode_with_limits(
    bytes: &[u8],
    limits: &DecodeLimits,
) -> Result<BytecodeModule, DecodeError> {
    // The configuration is validated before any input is processed (the decoder recurses once per
    // application level, up to the configured L4).
    if limits.max_instantiation_depth > MAX_SUPPORTED_INSTANTIATION_DEPTH {
        return Err(DecodeError::UnsupportedLimit {
            what: "max_instantiation_depth",
            configured: u64::from(limits.max_instantiation_depth),
            supported_max: u64::from(MAX_SUPPORTED_INSTANTIATION_DEPTH),
        });
    }
    if limits.max_type_params_per_decl > MAX_SUPPORTED_TYPE_PARAMS_PER_DECL {
        return Err(DecodeError::UnsupportedLimit {
            what: "max_type_params_per_decl",
            configured: u64::from(limits.max_type_params_per_decl),
            supported_max: u64::from(MAX_SUPPORTED_TYPE_PARAMS_PER_DECL),
        });
    }
    // The generic aggregate limits share the verifier's supported ceilings (one validation rule per limit, whichever
    // consumer is configured).
    for (what, configured, supported_max) in [
        (
            "max_distinct_instantiations",
            u64::from(limits.max_distinct_instantiations),
            u64::from(crate::MAX_SUPPORTED_DISTINCT_INSTANTIATIONS),
        ),
        (
            "max_type_expr_nodes",
            limits.max_type_expr_nodes,
            crate::MAX_SUPPORTED_TYPE_EXPR_NODES,
        ),
        (
            "max_generic_metadata_bytes",
            limits.max_generic_metadata_bytes,
            crate::MAX_SUPPORTED_GENERIC_METADATA_BYTES,
        ),
    ] {
        if configured > supported_max {
            return Err(DecodeError::UnsupportedLimit {
                what,
                configured,
                supported_max,
            });
        }
    }
    if limits.max_captures_per_closure > MAX_SUPPORTED_CAPTURES_PER_CLOSURE {
        return Err(DecodeError::UnsupportedLimit {
            what: "max_captures_per_closure",
            configured: u64::from(limits.max_captures_per_closure),
            supported_max: u64::from(MAX_SUPPORTED_CAPTURES_PER_CLOSURE),
        });
    }
    if limits.max_function_type_params > MAX_SUPPORTED_FUNCTION_TYPE_PARAMS {
        return Err(DecodeError::UnsupportedLimit {
            what: "max_function_type_params",
            configured: u64::from(limits.max_function_type_params),
            supported_max: u64::from(MAX_SUPPORTED_FUNCTION_TYPE_PARAMS),
        });
    }
    if bytes.len() > limits.max_input_len {
        return Err(DecodeError::LimitExceeded {
            what: "input length",
        });
    }
    let mut r = Reader::new(bytes);
    let magic = r.take(4)?;
    if magic != MAGIC {
        return Err(DecodeError::BadMagic);
    }
    let format_version = r.u16()?;
    if format_version != BYTECODE_FORMAT_VERSION {
        return Err(DecodeError::UnsupportedVersion {
            found: format_version,
            expected: BYTECODE_FORMAT_VERSION,
        });
    }

    let mut total_str: u64 = 0;

    let n_consts = r.u32()?;
    if n_consts > limits.max_constants {
        return Err(DecodeError::LimitExceeded {
            what: "constant count",
        });
    }
    let mut consts = Vec::new();
    for _ in 0..n_consts {
        consts.push(dec_const(&mut r, limits, &mut total_str)?);
    }
    let consts = ConstPool::from_entries(consts);

    // Aggregate generic-section accounting (L5 nodes, L10 metadata bytes), shared across the module.
    let mut acct = GenAcct::new(limits);

    // Type-definition section (v4). Read before the instance table and function table.
    let n_type_defs = r.u32()?;
    if n_type_defs > limits.max_type_defs {
        return Err(DecodeError::LimitExceeded {
            what: "type-definition count",
        });
    }
    let mut type_defs = Vec::new();
    for _ in 0..n_type_defs {
        type_defs.push(dec_type_def(&mut r, limits, &mut total_str, &mut acct)?);
    }

    // Closed type table (format v5): canonical instances and function types, topologically ordered. Each
    // entry's references must point strictly earlier (occurs-check, enforced in `dec_closed_entry`); the
    // whole table must be duplicate-free (structural canonical identity).
    //
    // L3 counts applications of generic definitions only: neither the trivial entry `App(d, [])` of a
    // non-generic definition `d` nor a function-type entry consumes it. Every other instance entry counts,
    // including malformed ones (an unknown base, or arguments on a non-generic base), which the verifier
    // rejects anyway. Every entry's header charges at least three L10 metadata bytes when it is read (an
    // instance header 7, a function-type header 3), before anything is stored, so the declared count is bounded by
    // the remaining L10 budget / 3 **before any entry is read**: a count that cannot fit is rejected outright. No
    // capacity is reserved from the declared count; the table grows only with the bytes present. (A serialized
    // instance entry is not charged to L5, the v4 rule; a function-type entry is: `1 + p`.)
    let n_closed = r.u32()?;
    if u64::from(n_closed)
        > limits
            .max_generic_metadata_bytes
            .saturating_sub(acct.meta_bytes)
            / MIN_CLOSED_ENTRY_META
    {
        return Err(DecodeError::MetadataBudget);
    }
    let mut closed: Vec<ClosedEntry> = Vec::new();
    let mut seen: std::collections::HashSet<ClosedEntry> = std::collections::HashSet::new();
    let mut n_generic: u32 = 0;
    // L4 for the table itself: an entry's depth is one more than its deepest referenced entry (references
    // point strictly earlier, so their depths are known); the same rule the verifier applies. A function
    // type adds one nesting level, like an application.
    let mut depths: Vec<u32> = Vec::new();
    for idx in 0..n_closed {
        let e = dec_closed_entry(&mut r, &mut acct, idx)?;
        let depth = e
            .args()
            .filter_map(|a| match a {
                ClosedArg::Ref(j) => depths.get(*j as usize).copied(),
                ClosedArg::Prim(_) => None,
            })
            .max()
            .unwrap_or(0)
            .saturating_add(1);
        if depth > limits.max_instantiation_depth {
            return Err(DecodeError::InstantiationTooDeep);
        }
        depths.push(depth);
        if let ClosedEntry::Instance(inst) = &e {
            let trivial = inst.args.is_empty()
                && type_defs
                    .get(inst.base as usize)
                    .is_some_and(|d| d.n_params() == 0);
            if !trivial {
                if n_generic >= limits.max_distinct_instantiations {
                    return Err(DecodeError::InstantiationBudget);
                }
                n_generic += 1;
            }
        }
        // Structural canonical identity: because every reference points to a strictly-earlier
        // (already-canonical) entry, structural equality of the entry IS canonical equality. A repeat is
        // a non-canonical (duplicate) table ⇒ fail-closed.
        if !seen.insert(e.clone()) {
            return Err(DecodeError::DuplicateClosedType);
        }
        closed.push(e);
    }

    let imports = dec_imports(&mut r, limits, &mut total_str)?;

    let n_funcs = r.u32()?;
    if n_funcs > limits.max_functions {
        return Err(DecodeError::LimitExceeded {
            what: "function count",
        });
    }
    let mut functions = Vec::new();
    // Aggregate decoded-instruction admission: the running total across all functions is checked
    // against the supported module-wide cap before each function's code is allocated, so the post-decode verifier is
    // not the only protection against decoder allocation.
    let mut total_code: u64 = 0;
    for _ in 0..n_funcs {
        functions.push(dec_function(
            &mut r,
            limits,
            &mut total_str,
            &mut acct,
            &mut total_code,
        )?);
    }

    if !r.at_end() {
        return Err(DecodeError::TrailingBytes);
    }

    let module = BytecodeModule {
        format_version,
        consts,
        type_defs,
        closed,
        imports,
        functions,
    };
    check_well_formed(&module)?;
    Ok(module)
}

/// Decode one composite type definition (format v3). Rejects an unknown `kind` byte and an unknown
/// (reserved/composite) `TypeTag` byte — the latter until composite field types land in a later step.
/// Counts are checked against the limits **before** the entry loops; the vectors grow with real input
/// bytes (BC-04), so a declared count cannot force an allocation larger than the input.
/// Aggregate decode-time accounting for the v4 generic sections. Charges the **L5** `TypeExpr`-node
/// budget and the **L10** generic-metadata-byte budget, each **before** the structure they guard is
/// built (checked, never wrapping). Shared across the whole module so the budgets are *aggregate*
/// across sections: one hostile section cannot be hidden behind many small ones.
struct GenAcct<'a> {
    limits: &'a DecodeLimits,
    te_nodes: u64,
    meta_bytes: u64,
}

impl<'a> GenAcct<'a> {
    fn new(limits: &'a DecodeLimits) -> Self {
        GenAcct {
            limits,
            te_nodes: 0,
            meta_bytes: 0,
        }
    }

    /// Charge one `TypeExpr` node plus its `wire_bytes` of generic metadata (L5 + L10), before building.
    fn te_node(&mut self, wire_bytes: u64) -> Result<(), DecodeError> {
        self.te_nodes = self
            .te_nodes
            .checked_add(1)
            .ok_or(DecodeError::TypeExprBudget)?;
        if self.te_nodes > self.limits.max_type_expr_nodes {
            return Err(DecodeError::TypeExprBudget);
        }
        self.meta(wire_bytes)
    }

    /// Charge `wire_bytes` of generic metadata (L10), before the allocation it guards.
    fn meta(&mut self, wire_bytes: u64) -> Result<(), DecodeError> {
        self.meta_bytes = self
            .meta_bytes
            .checked_add(wire_bytes)
            .ok_or(DecodeError::MetadataBudget)?;
        if self.meta_bytes > self.limits.max_generic_metadata_bytes {
            return Err(DecodeError::MetadataBudget);
        }
        Ok(())
    }
}

/// Decode a `CapabilityBits` byte (format v4), rejecting any set reserved high-nibble bit (fail-closed).
fn dec_cap_bits(r: &mut Reader) -> Result<CapabilityBits, DecodeError> {
    let b = r.u8()?;
    if b & CapabilityBits::RESERVED_MASK != 0 {
        return Err(DecodeError::MalformedCapabilityBits { value: b });
    }
    Ok(CapabilityBits(b))
}

/// Decode a `u16` type-parameter count, enforcing **L1** (`max_type_params_per_decl`) **before** the
/// bound loop. Returns the count; the caller grows the bounds vector with real input bytes (no
/// pre-allocation from an attacker-controlled count — BC-04).
fn dec_n_params(
    r: &mut Reader,
    limits: &DecodeLimits,
    what: &'static str,
) -> Result<u16, DecodeError> {
    let n = r.u16()?;
    if n > limits.max_type_params_per_decl {
        return Err(DecodeError::TooManyTypeParams { what });
    }
    Ok(n)
}

/// Decode the `n` capability bounds following a parameter count. Grows with real bytes (BC-04).
fn dec_cap_bounds(r: &mut Reader, n: u16) -> Result<Vec<CapabilityBits>, DecodeError> {
    let mut v = Vec::new();
    for _ in 0..n {
        v.push(dec_cap_bits(r)?);
    }
    Ok(v)
}

/// Decode an open [`TypeExpr`] (format v4). Enforces **L4** `App`-nesting depth **before** descending and
/// charges **L5/L10** per node **before** building it. Recursion is bounded by the configured L4 (default
/// 32, at most `MAX_SUPPORTED_INSTANTIATION_DEPTH`), so it stays within the supported host stack. `0x05` and tags `≥ 0x08` are rejected (the v3 inline-composite tag is not a
/// v4 `TypeExpr`). The arg vector grows with real bytes (no pre-allocation — BC-04).
/// Whether a (decoded, depth-bounded) type expression mentions a type parameter. Iterative.
fn mentions_param(te: &TypeExpr) -> bool {
    let mut stack: Vec<&TypeExpr> = vec![te];
    while let Some(t) = stack.pop() {
        match t {
            TypeExpr::Prim(_) => {}
            TypeExpr::Param(_) => return true,
            TypeExpr::App { args, .. } | TypeExpr::Coll { args, .. } => stack.extend(args.iter()),
            TypeExpr::Func { params, ret } => {
                stack.extend(params.iter());
                stack.push(ret);
            }
        }
    }
    false
}

fn dec_type_expr(r: &mut Reader, acct: &mut GenAcct, depth: u32) -> Result<TypeExpr, DecodeError> {
    let tag = r.u8()?;
    if let Some(p) = PrimTy::from_byte(tag) {
        acct.te_node(1)?;
        return Ok(TypeExpr::Prim(p));
    }
    if tag == HANDLE_TAG {
        acct.te_node(3)?; // tag + u16 handle-type id
        return Ok(TypeExpr::Prim(PrimTy::Handle(r.u16()?)));
    }
    if tag == OPAQUE_TAG {
        acct.te_node(3)?; // tag + u16 value-type id
        return Ok(TypeExpr::Prim(PrimTy::Opaque(r.u16()?)));
    }
    match tag {
        te::PARAM => {
            acct.te_node(3)?; // tag + u16
            Ok(TypeExpr::Param(r.u16()?))
        }
        te::APP => {
            acct.te_node(7)?; // tag + u32 base + u16 n_args
                              // L4: this App sits at `depth`; reject before descending into its arguments.
            if depth >= acct.limits.max_instantiation_depth {
                return Err(DecodeError::InstantiationTooDeep);
            }
            let base = r.u32()?;
            let n_args = r.u16()?;
            let mut args = Vec::new();
            for _ in 0..n_args {
                args.push(dec_type_expr(r, acct, depth + 1)?);
            }
            Ok(TypeExpr::App { base, args })
        }
        te::FUNC => {
            acct.te_node(3)?; // tag + u16 n_params
                              // L4: a function type adds one nesting level (shared with `App`); reject before
                              // descending. L15: the parameter count is checked before any child is read.
            if depth >= acct.limits.max_instantiation_depth {
                return Err(DecodeError::InstantiationTooDeep);
            }
            let n_params = r.u16()?;
            if n_params > acct.limits.max_function_type_params {
                return Err(DecodeError::TooManyFunctionTypeParams);
            }
            let mut params = Vec::new();
            for _ in 0..n_params {
                params.push(dec_type_expr(r, acct, depth + 1)?);
            }
            let ret = dec_type_expr(r, acct, depth + 1)?;
            Ok(TypeExpr::Func {
                params,
                ret: Box::new(ret),
            })
        }
        te::COLL_FIRST..=te::COLL_LAST => dec_coll_type_expr(r, acct, depth, tag),
        other => Err(DecodeError::UnknownTypeExprTag { value: other }),
    }
}

/// Decodes a collection type expression (format v8; `tag` already read): the tag implies the argument count, which is
/// never read. Kept out of line so the recursive decoder's frame does not grow with this arm (the decoder's stack
/// use at the supported maximum depth is part of its contract).
#[inline(never)]
fn dec_coll_type_expr(
    r: &mut Reader,
    acct: &mut GenAcct,
    depth: u32,
    tag: u8,
) -> Result<TypeExpr, DecodeError> {
    acct.te_node(1)?;
    // L4: one nesting level, shared with `App`; reject before descending.
    if depth >= acct.limits.max_instantiation_depth {
        return Err(DecodeError::InstantiationTooDeep);
    }
    let ctor = CollCtor::from_index(tag - te::COLL_FIRST)
        .ok_or(DecodeError::UnknownTypeExprTag { value: tag })?;
    let mut args = Vec::with_capacity(ctor.arity());
    for _ in 0..ctor.arity() {
        args.push(dec_type_expr(r, acct, depth + 1)?);
    }
    Ok(TypeExpr::Coll { ctor, args })
}

/// Decode one closed argument of the entry at serialized index `self_idx`: a primitive, or a reference to a
/// **strictly-earlier** entry (`idx < self_idx`) — the acyclic / occurs-check and topological-order
/// guarantee. Charges its exact wire bytes (L10: primitive 1, reference 5) and, for a primitive, one L5
/// node, as it is read and before it is stored.
fn dec_closed_arg(
    r: &mut Reader,
    acct: &mut GenAcct,
    self_idx: u32,
    charges_nodes: bool,
) -> Result<ClosedArg, DecodeError> {
    let tag = r.u8()?;
    if let Some(p) = PrimTy::from_byte(tag) {
        // A primitive argument of a function type is one L5 node; of an instance, metadata only (the v4 rule).
        if charges_nodes {
            acct.te_node(1)?;
        } else {
            acct.meta(1)?;
        }
        Ok(ClosedArg::Prim(p))
    } else if tag == HANDLE_TAG {
        // A handle leaf: tag + u16 handle-type id (charged like a primitive, with its exact wire bytes).
        if charges_nodes {
            acct.te_node(3)?;
        } else {
            acct.meta(3)?;
        }
        Ok(ClosedArg::Prim(PrimTy::Handle(r.u16()?)))
    } else if tag == OPAQUE_TAG {
        // An opaque value leaf: tag + u16 value-type id (charged like a handle leaf).
        if charges_nodes {
            acct.te_node(3)?;
        } else {
            acct.meta(3)?;
        }
        Ok(ClosedArg::Prim(PrimTy::Opaque(r.u16()?)))
    } else if tag == ia::CLOSED_REF {
        acct.meta(5)?; // tag + u32; a reference names an entry already charged (no L5 node)
        let idx = r.u32()?;
        if idx >= self_idx {
            // Forward or self reference ⇒ not topologically ordered / cyclic (occurs-check).
            return Err(DecodeError::ClosedCycle);
        }
        Ok(ClosedArg::Ref(idx))
    } else if tag == te::PARAM {
        // A type parameter cannot appear in a closed entry; every other unknown tag is a malformed argument.
        Err(DecodeError::OpenClosedType)
    } else {
        Err(DecodeError::MalformedClosedArg { value: tag })
    }
}

/// The wire tag of a handle leaf (v6), followed by its `u16` handle-type id.
const HANDLE_TAG: u8 = 0x0B;

/// The wire tag of an opaque value leaf (format v13), followed by its `u16` value-type id.
const OPAQUE_TAG: u8 = 0x10;

/// The smallest encoded instruction (opcode byte + at least one operand byte: `Return` without a value is 2 bytes); used
/// to bound a function's code reservation by the input actually present.
const MIN_INSTR_BYTES: usize = 2;

#[cfg(test)]
thread_local! {
    /// Test seam: the next function-code reservation behaves as a host allocation failure.
    static FAIL_CODE_RESERVE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// The smallest L10 charge of a closed-table entry's header (a function type's kind byte + `u16 n_params`); the
/// declared table count is pre-bounded by the remaining L10 budget divided by it.
pub(crate) const MIN_CLOSED_ENTRY_META: u64 = 3;

/// Decode one closed-table entry at serialized index `self_idx` (format v5). The header (kind byte plus the
/// instance's `u32 base` + `u16 n_args`, or the function type's `u16 n_params`) charges its exact wire
/// bytes **before** the argument vector is allocated; each argument is charged as read (`dec_closed_arg`).
/// Exact sizes (L10): instance `7 + Σ args`, function type `3 + Σ params + ret`. L5: a function type charges
/// `1 + p` (`p` = primitive parameters and return); a serialized instance charges no L5 node — the v4 rule — and
/// stays bounded by L3 (applications of generic definitions) and L10. A function type's parameter count is checked
/// against L15 first.
fn dec_closed_entry(
    r: &mut Reader,
    acct: &mut GenAcct,
    self_idx: u32,
) -> Result<ClosedEntry, DecodeError> {
    let kind = r.u8()?;
    match kind {
        ck::INSTANCE => {
            acct.meta(7)?; // kind + u32 base + u16 n_args
            let base = r.u32()?;
            let n_args = r.u16()?;
            let mut args = Vec::new();
            for _ in 0..n_args {
                args.push(dec_closed_arg(r, acct, self_idx, false)?);
            }
            Ok(ClosedEntry::Instance(InstanceEntry { base, args }))
        }
        ck::FUNC_TYPE => {
            acct.te_node(3)?; // kind + u16 n_params
            let n_params = r.u16()?;
            if n_params > acct.limits.max_function_type_params {
                return Err(DecodeError::TooManyFunctionTypeParams);
            }
            let mut params = Vec::new();
            for _ in 0..n_params {
                params.push(dec_closed_arg(r, acct, self_idx, true)?);
            }
            let ret = dec_closed_arg(r, acct, self_idx, true)?;
            Ok(ClosedEntry::Func(FuncTypeEntry { params, ret }))
        }
        ck::COLL => {
            acct.te_node(2)?; // kind + ctor byte
            let b = r.u8()?;
            let ctor = CollCtor::from_index(b).ok_or(DecodeError::BadTag {
                what: "collection constructor",
                value: b,
            })?;
            let mut args = Vec::new();
            for _ in 0..ctor.arity() {
                args.push(dec_closed_arg(r, acct, self_idx, true)?);
            }
            Ok(ClosedEntry::Coll(CollEntry { ctor, args }))
        }
        other => Err(DecodeError::UnknownClosedKind { value: other }),
    }
}

/// The type-definition kind of a record whose fields carry a flags byte (format v13): written only when at least one
/// field is private.
const RECORD_KIND_WITH_FIELD_FLAGS: u8 = 3;

/// Record field flags byte (format v13), bit 0: the field is private to the declaring module. Every other bit is
/// reserved and rejected by the decoder.
const FIELD_FLAG_PRIVATE: u8 = 0x01;

/// Decode a [`TypeRef`] operand (format v4). Unknown tag ⇒ fail-closed.
fn dec_type_ref(r: &mut Reader) -> Result<TypeRef, DecodeError> {
    let tag = r.u8()?;
    match tag {
        tr::INSTANCE => Ok(TypeRef::Instance(r.u32()?)),
        tr::OPEN => Ok(TypeRef::Open(r.u32()?)),
        other => Err(DecodeError::UnknownTypeRefTag { value: other }),
    }
}

fn dec_type_def(
    r: &mut Reader,
    limits: &DecodeLimits,
    total: &mut u64,
    acct: &mut GenAcct,
) -> Result<TypeDef, DecodeError> {
    let kind = r.u8()?;
    match kind {
        0 | RECORD_KIND_WITH_FIELD_FLAGS => {
            let flagged = kind == RECORD_KIND_WITH_FIELD_FLAGS;
            let name = dec_string_limited(r, limits, total)?;
            let n_params = dec_n_params(r, limits, "record definition")?;
            let params = dec_cap_bounds(r, n_params)?;
            let n_fields = r.u16()?;
            if n_fields > limits.max_record_fields {
                return Err(DecodeError::LimitExceeded {
                    what: "record field count",
                });
            }
            let mut fields = Vec::new();
            let mut private = Vec::new();
            for _ in 0..n_fields {
                let fname = dec_string_limited(r, limits, total)?;
                let fty = dec_type_expr(r, acct, 0)?;
                fields.push((fname, fty));
                if flagged {
                    let b = r.u8()?;
                    if b & !FIELD_FLAG_PRIVATE != 0 {
                        return Err(DecodeError::BadTag {
                            what: "record field flags",
                            value: b,
                        });
                    }
                    private.push(b & FIELD_FLAG_PRIVATE != 0);
                }
            }
            // Kind `3` is only for a record with a private field (the canonical encoding of every other record is
            // kind `0`).
            if flagged && !private.contains(&true) {
                return Err(DecodeError::BadTag {
                    what: "record field flags (kind 3 without a private field)",
                    value: 0,
                });
            }
            Ok(TypeDef::Record {
                name,
                params,
                fields,
                visibility: FieldVisibility::from_private_flags(private),
            })
        }
        1 | 2 => {
            let intrinsic = if kind == 2 {
                let b = r.u8()?;
                Some(Intrinsic::from_byte(b).ok_or(DecodeError::BadTag {
                    what: "intrinsic marker",
                    value: b,
                })?)
            } else {
                None
            };
            let name = dec_string_limited(r, limits, total)?;
            let n_params = dec_n_params(r, limits, "enum definition")?;
            let params = dec_cap_bounds(r, n_params)?;
            let n_variants = r.u16()?;
            if n_variants > limits.max_enum_variants {
                return Err(DecodeError::LimitExceeded {
                    what: "enum variant count",
                });
            }
            let mut variants = Vec::new();
            for _ in 0..n_variants {
                let vname = dec_string_limited(r, limits, total)?;
                let n_payloads = r.u16()?;
                if n_payloads > limits.max_variant_payloads {
                    return Err(DecodeError::LimitExceeded {
                        what: "enum payload count",
                    });
                }
                let mut payloads = Vec::new();
                for _ in 0..n_payloads {
                    payloads.push(dec_type_expr(r, acct, 0)?);
                }
                variants.push(EnumVariant {
                    name: vname,
                    payloads,
                });
            }
            Ok(TypeDef::Enum {
                name,
                params,
                variants,
                intrinsic,
            })
        }
        other => Err(DecodeError::BadTypeDefKind { kind: other }),
    }
}

/// Decodes the imports section (format v13). Each count is checked against its supported ceiling before any entry is
/// read, and every list grows only with the bytes present (no capacity is reserved from a declared count). A name is
/// limited to [`MAX_IMPORT_NAME_BYTES`](crate::MAX_IMPORT_NAME_BYTES) and charged to the aggregate string budget before
/// its bytes are taken. Order and identity are the verifier's (it binds the imports to the host registry).
fn dec_imports(
    r: &mut Reader,
    limits: &DecodeLimits,
    total: &mut u64,
) -> Result<crate::Imports, DecodeError> {
    let mut imports = crate::Imports::default();
    let n = r.u32()?;
    if n > crate::MAX_NATIVE_IMPORTS {
        return Err(DecodeError::LimitExceeded {
            what: "native-import count",
        });
    }
    for _ in 0..n {
        let index = r.u32()?;
        let name = dec_import_name(r, limits, total)?;
        let version = r.u16()?;
        imports.natives.push(crate::NativeImport {
            index,
            id: crate::ContractId { name, version },
        });
    }
    let n = r.u32()?;
    if n > crate::MAX_TYPE_IMPORTS {
        return Err(DecodeError::LimitExceeded {
            what: "catalog-type import count",
        });
    }
    for _ in 0..n {
        let kind = r.u8()?;
        let id = r.u16()?;
        let name = dec_import_name(r, limits, total)?;
        let version = r.u16()?;
        let cid = crate::ContractId { name, version };
        match kind {
            // Handle types precede value types, so the decoded lists re-encode to the same bytes.
            TYPE_IMPORT_HANDLE if imports.value_types.is_empty() => {
                imports.handle_types.push(crate::HandleImport {
                    handle: id,
                    id: cid,
                });
            }
            TYPE_IMPORT_VALUE => imports
                .value_types
                .push(crate::ValueTypeImport { ty: id, id: cid }),
            _ => return Err(DecodeError::MalformedImport { kind }),
        }
    }
    Ok(imports)
}

/// Reads an import name: at most [`MAX_IMPORT_NAME_BYTES`](crate::MAX_IMPORT_NAME_BYTES), checked with the string
/// limits before the bytes are taken.
fn dec_import_name(
    r: &mut Reader,
    limits: &DecodeLimits,
    total: &mut u64,
) -> Result<String, DecodeError> {
    let len = r.u32()?;
    if len > crate::MAX_IMPORT_NAME_BYTES || len > limits.max_string_len {
        return Err(DecodeError::LimitExceeded {
            what: "import-name length",
        });
    }
    *total = total.saturating_add(u64::from(len));
    if *total > limits.max_total_string_bytes {
        return Err(DecodeError::LimitExceeded {
            what: "total string bytes",
        });
    }
    let b = r.take(len as usize)?;
    std::str::from_utf8(b)
        .map(ToString::to_string)
        .map_err(|_| DecodeError::BadUtf8)
}

/// Reads a length-prefixed UTF-8 string, enforcing the per-string and aggregate string-byte limits
/// **before** taking the bytes.
fn dec_string_limited(
    r: &mut Reader,
    limits: &DecodeLimits,
    total: &mut u64,
) -> Result<String, DecodeError> {
    let len = r.u32()?;
    if len > limits.max_string_len {
        return Err(DecodeError::LimitExceeded {
            what: "string length",
        });
    }
    *total = total.saturating_add(u64::from(len));
    if *total > limits.max_total_string_bytes {
        return Err(DecodeError::LimitExceeded {
            what: "total string bytes",
        });
    }
    let b = r.take(len as usize)?;
    std::str::from_utf8(b)
        .map(ToString::to_string)
        .map_err(|_| DecodeError::BadUtf8)
}

fn dec_const(r: &mut Reader, limits: &DecodeLimits, total: &mut u64) -> Result<Const, DecodeError> {
    let tag = r.u8()?;
    match tag {
        ctag::INT => Ok(Const::Int(r.i64()?)),
        ctag::FLOAT => Ok(Const::Float(FloatBits(r.u64()?))),
        ctag::STR => Ok(Const::Str(dec_string_limited(r, limits, total)?)),
        ctag::BOOL => Ok(Const::Bool(r.u8()? != 0)),
        ctag::UNIT => Ok(Const::Unit),
        v => Err(DecodeError::BadTag {
            what: "Const",
            value: v,
        }),
    }
}

fn dec_function(
    r: &mut Reader,
    limits: &DecodeLimits,
    total: &mut u64,
    acct: &mut GenAcct,
    total_code: &mut u64,
) -> Result<FunctionChunk, DecodeError> {
    let name = dec_string_limited(r, limits, total)?;
    let arity = r.u16()?;
    // The signature's parameter count is `arity` (v4: `params_ty` holds exactly `arity` entries). It is
    // checked against `max_params` before the parameter-type loop.
    if arity > limits.max_params {
        return Err(DecodeError::LimitExceeded {
            what: "parameter count",
        });
    }
    let num_registers = r.u32()?;
    let kind = match r.u8()? {
        fk::PLAIN => FunctionKind::Plain,
        fk::CLOSURE_BODY => FunctionKind::ClosureBody,
        _ => return Err(DecodeError::MalformedFunctionKind),
    };
    // v4 signature block: generic-parameter bounds (L1), then the open-`TypeExpr` signature.
    let n_generic = dec_n_params(r, limits, "function")?;
    let generic_params = dec_cap_bounds(r, n_generic)?;
    // `params_ty` holds exactly `arity` open `TypeExpr`s (no separate count). BC-04: each is read from
    // real input bytes, so the vector cannot exceed the input; L5/L10 are charged per node by `acct`.
    let mut params_ty = Vec::new();
    for _ in 0..arity {
        params_ty.push(dec_type_expr(r, acct, 0)?);
    }
    let ret_ty = dec_type_expr(r, acct, 0)?;
    // Capture slots (format v5): the count is bounded by L14 before any slot is read, and a plain function
    // must declare none (the valid kind/count combinations).
    let n_captures = r.u16()?;
    if n_captures > limits.max_captures_per_closure {
        return Err(DecodeError::TooManyCaptures);
    }
    if kind == FunctionKind::Plain && n_captures != 0 {
        return Err(DecodeError::MalformedFunctionKind);
    }
    let mut captures = Vec::new();
    for _ in 0..n_captures {
        let slot_kind = match r.u8()? {
            fk::SLOT_VALUE => CaptureKind::Value,
            fk::SLOT_CELL => CaptureKind::Cell,
            other => return Err(DecodeError::MalformedCaptureSlot { value: other }),
        };
        let ty = dec_type_expr(r, acct, 0)?;
        captures.push(CaptureSlot {
            kind: slot_kind,
            ty,
        });
    }
    // Function-owned open-`TypeExpr` table. The count is a u32; L5 bounds the aggregate node
    // count, so a hostile count trips the L5 budget rather than forcing a large allocation (BC-04 growth).
    let n_type_exprs = r.u32()?;
    // A function without type parameters has no type environment: its table may hold only closed types (used by
    // `CellNew`). Every entry is decoded and charged like any other (L5/L10, before it is stored), used or not; an
    // entry mentioning a type parameter is rejected as soon as it is read.
    let mut type_exprs = Vec::new();
    for _ in 0..n_type_exprs {
        let te = dec_type_expr(r, acct, 0)?;
        if generic_params.is_empty() && mentions_param(&te) {
            return Err(DecodeError::OpenTableInNonGeneric);
        }
        type_exprs.push(te);
    }
    let n_code = r.u32()?;
    if n_code > limits.max_code_len {
        return Err(DecodeError::LimitExceeded {
            what: "code length",
        });
    }
    // Checked aggregate admission before allocation (decode-stage refusal of a module over the supported total).
    let running = total_code
        .checked_add(u64::from(n_code))
        .filter(|t| *t <= crate::verify::MAX_SUPPORTED_TOTAL_INSTRUCTIONS)
        .ok_or(DecodeError::LimitExceeded {
            what: "total instructions",
        })?;
    *total_code = running;
    let n_code = n_code as usize;
    // Fallible reservation proportional to the input actually present: every encoded instruction takes at least
    // `MIN_INSTR_BYTES`, so at most `remaining / MIN_INSTR_BYTES` can follow — a tiny input declaring a huge length
    // never reserves storage out of proportion to it. (Requested capacity only; the allocator may provide more.)
    let mut code = Vec::new();
    #[cfg(test)]
    if FAIL_CODE_RESERVE.with(|f| f.replace(false)) {
        return Err(DecodeError::StorageUnavailable {
            what: "code storage",
        });
    }
    code.try_reserve_exact(n_code.min(r.remaining() / MIN_INSTR_BYTES))
        .map_err(|_| DecodeError::StorageUnavailable {
            what: "code storage",
        })?;
    for _ in 0..n_code {
        code.push(dec_instr(r, acct)?);
    }
    Ok(FunctionChunk {
        name,
        arity,
        num_registers,
        kind,
        generic_params,
        params_ty,
        ret_ty,
        type_exprs,
        captures,
        code,
    })
}

fn dec_instr(r: &mut Reader, acct: &mut GenAcct) -> Result<Instr, DecodeError> {
    let opcode = r.u8()?;
    let instr = match opcode {
        op::LOAD_CONST => Instr::LoadConst {
            dst: r.reg()?,
            k: crate::ConstIdx(r.u32()?),
        },
        op::MOVE => Instr::Move {
            dst: r.reg()?,
            src: r.reg()?,
        },
        op::INT_ARITH => {
            let op = num_binop_from(r.u8()?)?;
            Instr::IntArith {
                op,
                dst: r.reg()?,
                a: r.reg()?,
                b: r.reg()?,
            }
        }
        op::FLOAT_ARITH => {
            let op = num_binop_from(r.u8()?)?;
            Instr::FloatArith {
                op,
                dst: r.reg()?,
                a: r.reg()?,
                b: r.reg()?,
            }
        }
        op::INT_BITS => {
            let b = r.u8()?;
            let op = IntBitsOp::from_byte(b).ok_or(DecodeError::BadTag {
                what: "integer bit operation",
                value: b,
            })?;
            Instr::IntBits {
                op,
                dst: r.reg()?,
                a: r.reg()?,
                b: r.reg()?,
            }
        }
        op::NEG_INT => Instr::NegInt {
            dst: r.reg()?,
            a: r.reg()?,
        },
        op::NEG_FLOAT => Instr::NegFloat {
            dst: r.reg()?,
            a: r.reg()?,
        },
        op::NOT => Instr::Not {
            dst: r.reg()?,
            a: r.reg()?,
        },
        op::INT_CMP => {
            let op = cmp_from(r.u8()?)?;
            Instr::IntCmp {
                op,
                dst: r.reg()?,
                a: r.reg()?,
                b: r.reg()?,
            }
        }
        op::FLOAT_CMP => {
            let op = cmp_from(r.u8()?)?;
            Instr::FloatCmp {
                op,
                dst: r.reg()?,
                a: r.reg()?,
                b: r.reg()?,
            }
        }
        op::BOOL_EQ => Instr::BoolEq {
            ne: r.u8()? != 0,
            dst: r.reg()?,
            a: r.reg()?,
            b: r.reg()?,
        },
        op::STR_EQ => Instr::StrEq {
            ne: r.u8()? != 0,
            dst: r.reg()?,
            a: r.reg()?,
            b: r.reg()?,
        },
        // CompositeEq validates its `ne` flag strictly (0 or 1 only) — a stricter contract than the
        // primitive eq ops, part of the malformed-bytecode coverage.
        op::COMPOSITE_EQ => Instr::CompositeEq {
            ne: dec_bool(r.u8()?, "composite-eq ne flag")?,
            dst: r.reg()?,
            a: r.reg()?,
            b: r.reg()?,
        },
        op::VALUE_EQ => Instr::ValueEq {
            ne: dec_bool(r.u8()?, "value-eq ne flag")?,
            dst: r.reg()?,
            a: r.reg()?,
            b: r.reg()?,
        },
        op::VALUE_CMP => {
            let op = cmp_from(r.u8()?)?;
            Instr::ValueCmp {
                op,
                dst: r.reg()?,
                a: r.reg()?,
                b: r.reg()?,
            }
        }
        op::JUMP => Instr::Jump {
            target: crate::CodeOffset(r.u32()?),
        },
        op::JUMP_IF_FALSE => Instr::JumpIfFalse {
            cond: r.reg()?,
            target: crate::CodeOffset(r.u32()?),
        },
        op::CALL => {
            let func = FuncIdx(r.u32()?);
            let base = r.reg()?;
            let argc = r.u16()?;
            let dst = r.reg()?;
            let n_targs = r.u16()?;
            let mut targs = Vec::new();
            for _ in 0..n_targs {
                targs.push(dec_type_expr(r, acct, 0)?);
            }
            Instr::Call {
                func,
                base,
                argc,
                dst,
                targs,
            }
        }
        op::CALL_NATIVE => Instr::CallNative {
            native: NativeIdx(r.u32()?),
            base: r.reg()?,
            argc: r.u16()?,
            dst: r.reg()?,
        },
        op::RETURN => {
            let has = r.u8()?;
            let src = if has != 0 { Some(r.reg()?) } else { None };
            Instr::Return { src }
        }
        op::NEW_RECORD => {
            let dst = r.reg()?;
            let ty = dec_type_ref(r)?;
            let n = r.u16()?;
            // BC-04: grow with real input bytes; the u16 count self-bounds the allocation.
            let mut field_regs = Vec::new();
            for _ in 0..n {
                field_regs.push(r.reg()?);
            }
            Instr::NewRecord {
                dst,
                ty,
                field_regs,
            }
        }
        op::GET_FIELD => Instr::GetField {
            dst: r.reg()?,
            src: r.reg()?,
            field_idx: r.u16()?,
        },
        op::SET_FIELD => Instr::SetField {
            target: r.reg()?,
            field_idx: r.u16()?,
            value: r.reg()?,
        },
        op::NEW_ENUM => {
            let dst = r.reg()?;
            let ty = dec_type_ref(r)?;
            let variant = r.u16()?;
            let n = r.u16()?;
            let mut arg_regs = Vec::new();
            for _ in 0..n {
                arg_regs.push(r.reg()?);
            }
            Instr::NewEnum {
                dst,
                ty,
                variant,
                arg_regs,
            }
        }
        op::GET_TAG => Instr::GetTag {
            dst: r.reg()?,
            src: r.reg()?,
        },
        op::GET_PAYLOAD => Instr::GetPayload {
            dst: r.reg()?,
            src: r.reg()?,
            variant: r.u16()?,
            slot: r.u16()?,
        },
        op::MATCH_DISPATCH => {
            let scrutinee = r.reg()?;
            let n = r.u16()?;
            let mut arms = Vec::new();
            for _ in 0..n {
                let tag = r.u16()?;
                let target = crate::CodeOffset(r.u32()?);
                arms.push((tag, target));
            }
            let default = crate::CodeOffset(r.u32()?);
            Instr::MatchDispatch {
                scrutinee,
                arms,
                default,
            }
        }
        op::MAKE_FUNC => {
            let dst = r.reg()?;
            let func = FuncIdx(r.u32()?);
            let n_targs = r.u16()?;
            let mut targs = Vec::new();
            for _ in 0..n_targs {
                targs.push(dec_type_expr(r, acct, 0)?);
            }
            Instr::MakeFunc { dst, func, targs }
        }
        op::MAKE_CLOSURE => {
            let dst = r.reg()?;
            let func = FuncIdx(r.u32()?);
            let n_targs = r.u16()?;
            let mut targs = Vec::new();
            for _ in 0..n_targs {
                targs.push(dec_type_expr(r, acct, 0)?);
            }
            let n_caps = r.u16()?;
            // Grows with real input bytes; the u16 count self-bounds the allocation.
            let mut caps = Vec::new();
            for _ in 0..n_caps {
                caps.push(r.reg()?);
            }
            Instr::MakeClosure {
                dst,
                func,
                targs,
                caps,
            }
        }
        op::CALL_INDIRECT => Instr::CallIndirect {
            base: r.reg()?,
            argc: r.u16()?,
            callee: r.reg()?,
        },
        op::GET_CAPTURE => Instr::GetCapture {
            dst: r.reg()?,
            idx: r.u16()?,
        },
        op::CELL_NEW => Instr::CellNew {
            dst: r.reg()?,
            src: r.reg()?,
            ty: dec_type_ref(r)?,
        },
        op::CELL_GET => Instr::CellGet {
            dst: r.reg()?,
            cell: r.reg()?,
        },
        op::CELL_SET => Instr::CellSet {
            cell: r.reg()?,
            src: r.reg()?,
        },
        op::LOAD_SELF => Instr::LoadSelf { dst: r.reg()? },
        op::UPVAL_OPEN => Instr::UpvalOpen {
            dst: r.reg()?,
            src: r.reg()?,
            ty: dec_type_ref(r)?,
        },
        op::UPVAL_CLOSE => Instr::UpvalClose { reg: r.reg()? },
        op::GET_UPVAL => Instr::GetUpval {
            dst: r.reg()?,
            idx: r.u16()?,
        },
        op::SET_UPVAL => Instr::SetUpval {
            idx: r.u16()?,
            src: r.reg()?,
        },
        op::COLL_KEY => {
            let b = r.u8()?;
            let op = crate::KeyOp::from_byte(b).ok_or(DecodeError::BadTag {
                what: "collection key operation",
                value: b,
            })?;
            Instr::CollKey {
                op,
                dst: r.reg()?,
                coll: r.reg()?,
                key: r.reg()?,
            }
        }
        op::CLEANUP_PUSH_CLOSURE => {
            let func = FuncIdx(r.u32()?);
            let n_targs = r.u16()?;
            let mut targs = Vec::new();
            for _ in 0..n_targs {
                targs.push(dec_type_expr(r, acct, 0)?);
            }
            let n_caps = r.u16()?;
            // Grows with real input bytes; the u16 count self-bounds the allocation.
            let mut caps = Vec::new();
            for _ in 0..n_caps {
                caps.push(r.reg()?);
            }
            Instr::CleanupPushClosure { func, targs, caps }
        }
        op::CLEANUP_PUSH_DISPOSE => Instr::CleanupPushDispose {
            handle: r.reg()?,
            ty: r.u16()?,
        },
        op::CLEANUP_RUN => {
            let dst = r.reg()?;
            let ctx = if dec_bool(r.u8()?, "cleanup-run context flag")? {
                Some(r.reg()?)
            } else {
                None
            };
            Instr::CleanupRun { dst, ctx }
        }
        op::ERR_APPEND => Instr::ErrAppend {
            dst: r.reg()?,
            primary: r.reg()?,
            secondary: r.reg()?,
        },
        op::COLL_NEW => Instr::CollNew {
            dst: r.reg()?,
            ty: dec_type_ref(r)?,
            reserve: r.u32()?,
        },
        op::COLL_EXTEND => Instr::CollExtend {
            coll: r.reg()?,
            base: r.reg()?,
            count: r.u16()?,
        },
        op::INDEX_GET => Instr::IndexGet {
            dst: r.reg()?,
            coll: r.reg()?,
            key: r.reg()?,
        },
        op::INDEX_SET => Instr::IndexSet {
            coll: r.reg()?,
            key: r.reg()?,
            src: r.reg()?,
        },
        op::LEN => Instr::Len {
            dst: r.reg()?,
            coll: r.reg()?,
        },
        op::ITER_INIT => {
            let state = r.reg()?;
            let coll = r.reg()?;
            let b = r.u8()?;
            let mode = IterMode::from_byte(b).ok_or(DecodeError::BadTag {
                what: "iteration mode",
                value: b,
            })?;
            Instr::IterInit { state, coll, mode }
        }
        op::ITER_NEXT => {
            let state = r.reg()?;
            let dst = r.reg()?;
            let dst2 = if dec_bool(r.u8()?, "iteration second-destination flag")? {
                Some(r.reg()?)
            } else {
                None
            };
            Instr::IterNext {
                state,
                dst,
                dst2,
                exit: crate::CodeOffset(r.u32()?),
            }
        }
        op::MAP_MATCH => {
            let b = r.u8()?;
            let op = crate::MapMatchOp::from_byte(b).ok_or(DecodeError::BadTag {
                what: "map match operation",
                value: b,
            })?;
            let map = r.reg()?;
            let key = r.reg()?;
            let dst = if dec_bool(r.u8()?, "map match destination flag")? {
                Some(r.reg()?)
            } else {
                None
            };
            let vb = r.u8()?;
            let val = PrimTy::from_byte(vb)
                .filter(|t| crate::map_match_val_ok(*t))
                .ok_or(DecodeError::BadTag {
                    what: "map match value type",
                    value: vb,
                })?;
            Instr::MapMatch {
                op,
                map,
                key,
                dst,
                val,
                none: crate::CodeOffset(r.u32()?),
            }
        }
        op::MAP_SET_INT => {
            let map = r.reg()?;
            let key = r.reg()?;
            let src = r.reg()?;
            let vb = r.u8()?;
            let val = PrimTy::from_byte(vb)
                .filter(|t| crate::map_match_val_ok(*t))
                .ok_or(DecodeError::BadTag {
                    what: "map index write value type",
                    value: vb,
                })?;
            Instr::MapSetInt { map, key, src, val }
        }
        op::MAKE_WEAK => Instr::MakeWeak {
            dst: r.reg()?,
            src: r.reg()?,
        },
        op::UPGRADE => Instr::Upgrade {
            dst: r.reg()?,
            src: r.reg()?,
            ty: dec_type_ref(r)?,
        },
        op::CALL_NATIVE_T => Instr::CallNativeT {
            native: NativeIdx(r.u32()?),
            base: r.reg()?,
            argc: r.u16()?,
            dst: r.reg()?,
            ret: dec_type_ref(r)?,
        },
        other => return Err(DecodeError::BadOpcode(other)),
    };
    Ok(instr)
}

/// Checks same-module reference indices: every `ConstIdx` points into the pool, every jump target
/// points into its own function's code, and every `Call` names an existing function. (Register
/// bounds, arity, control-flow validity, and the native registry belong to the verifier, step 7.)
fn check_well_formed(m: &BytecodeModule) -> Result<(), DecodeError> {
    let n_consts = m.consts.len();
    let n_funcs = m.functions.len();
    let n_type_defs = m.type_defs.len();
    let n_closed = m.closed.len();

    // Closed-table structural resolution: every instance base is a real typedef. (Arity exactness
    // `args.len() == typedefs[base].n_params`, canonical closure, and acyclicity-vs-growth are the
    // verifier's job; references `< self` are already enforced at decode.)
    for e in &m.closed {
        if let ClosedEntry::Instance(i) = e {
            if (i.base as usize) >= n_type_defs {
                return Err(DecodeError::IndexOutOfRange {
                    what: "instance base",
                });
            }
        }
    }

    for f in &m.functions {
        let code_len = f.code.len();
        let n_type_exprs = f.type_exprs.len();
        for i in &f.code {
            match i {
                Instr::MatchDispatch { arms, default, .. } => {
                    if !crate::offset_in_range(*default, code_len) {
                        return Err(DecodeError::IndexOutOfRange {
                            what: "match default target",
                        });
                    }
                    for (_, target) in arms {
                        if !crate::offset_in_range(*target, code_len) {
                            return Err(DecodeError::IndexOutOfRange {
                                what: "match arm target",
                            });
                        }
                    }
                }
                Instr::LoadConst { k, .. } if !crate::const_in_range(*k, n_consts) => {
                    return Err(DecodeError::IndexOutOfRange { what: "constant" });
                }
                Instr::Jump { target } if !crate::offset_in_range(*target, code_len) => {
                    return Err(DecodeError::IndexOutOfRange {
                        what: "jump target",
                    });
                }
                Instr::JumpIfFalse { target, .. } if !crate::offset_in_range(*target, code_len) => {
                    return Err(DecodeError::IndexOutOfRange {
                        what: "jump target",
                    });
                }
                Instr::MapMatch { none, .. } if !crate::offset_in_range(*none, code_len) => {
                    return Err(DecodeError::IndexOutOfRange {
                        what: "map match target",
                    });
                }
                Instr::Call { func, .. }
                | Instr::MakeFunc { func, .. }
                | Instr::MakeClosure { func, .. }
                    if !crate::func_in_range(*func, n_funcs) =>
                {
                    return Err(DecodeError::IndexOutOfRange { what: "function" });
                }
                // v4 construction `TypeRef` resolution: `Instance(i)` must index the module instance
                // table; `Open(e)` must index THIS function's open table and only appear in a generic
                // function (it has no `tenv` otherwise). The resolved base's kind/arity/typing are the
                // verifier's job.
                Instr::NewRecord { ty, .. }
                | Instr::NewEnum { ty, .. }
                | Instr::CellNew { ty, .. }
                | Instr::UpvalOpen { ty, .. } => match ty {
                    TypeRef::Instance(i) if (*i as usize) >= n_closed => {
                        return Err(DecodeError::IndexOutOfRange { what: "instance" });
                    }
                    // A non-generic function may name its closed table only as a cell's element type.
                    TypeRef::Open(_)
                        if !f.is_generic()
                            && !matches!(i, Instr::CellNew { .. } | Instr::UpvalOpen { .. }) =>
                    {
                        return Err(DecodeError::OpenInNonGeneric);
                    }
                    TypeRef::Open(e) if (*e as usize) >= n_type_exprs => {
                        return Err(DecodeError::IndexOutOfRange {
                            what: "open type expr",
                        });
                    }
                    _ => {}
                },
                _ => {}
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CodeOffset, ConstIdx};

    /// A module exercising every instruction and every constant kind (incl. -0.0 and NaN).
    fn sample_module() -> BytecodeModule {
        let mut m = BytecodeModule::new();
        let ki = m.consts.intern(Const::Int(42));
        let kf = m.consts.intern(Const::Float(FloatBits::from_f64(-0.0)));
        let knan = m.consts.intern(Const::Float(FloatBits::from_f64(f64::NAN)));
        let ks = m.consts.intern(Const::Str("áé".to_string()));
        let kb = m.consts.intern(Const::Bool(true));
        let ku = m.consts.intern(Const::Unit);

        let mut f = FunctionChunk::new("f", 2);
        f.num_registers = 6;
        f.code = vec![
            Instr::LoadConst { dst: Reg(2), k: ki },
            Instr::LoadConst { dst: Reg(3), k: kf },
            Instr::LoadConst {
                dst: Reg(4),
                k: knan,
            },
            Instr::LoadConst { dst: Reg(5), k: ks },
            Instr::LoadConst { dst: Reg(5), k: kb },
            Instr::LoadConst { dst: Reg(5), k: ku },
            Instr::Move {
                dst: Reg(2),
                src: Reg(0),
            },
            Instr::IntArith {
                op: NumBinOp::Add,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            Instr::FloatArith {
                op: NumBinOp::Div,
                dst: Reg(3),
                a: Reg(3),
                b: Reg(3),
            },
            Instr::IntBits {
                op: IntBitsOp::Shr,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            Instr::NegInt {
                dst: Reg(2),
                a: Reg(2),
            },
            Instr::NegFloat {
                dst: Reg(3),
                a: Reg(3),
            },
            Instr::Not {
                dst: Reg(5),
                a: Reg(5),
            },
            Instr::IntCmp {
                op: CmpOp::Lt,
                dst: Reg(5),
                a: Reg(0),
                b: Reg(1),
            },
            Instr::FloatCmp {
                op: CmpOp::Ge,
                dst: Reg(5),
                a: Reg(3),
                b: Reg(3),
            },
            Instr::BoolEq {
                ne: false,
                dst: Reg(5),
                a: Reg(5),
                b: Reg(5),
            },
            Instr::StrEq {
                ne: true,
                dst: Reg(5),
                a: Reg(5),
                b: Reg(5),
            },
            Instr::JumpIfFalse {
                cond: Reg(5),
                target: CodeOffset(18),
            },
            Instr::Jump {
                target: CodeOffset(18),
            },
            Instr::Call {
                func: FuncIdx(0),
                base: Reg(0),
                argc: 2,
                dst: Reg(0),
                targs: Vec::new(),
            },
            Instr::CallNative {
                native: NativeIdx(0),
                base: Reg(0),
                argc: 1,
                dst: Reg(0),
            },
            Instr::Return { src: Some(Reg(2)) },
        ];
        m.functions.push(f);
        m.functions.push({
            let mut g = FunctionChunk::new("main", 0);
            g.num_registers = 1;
            g.code = vec![Instr::Return { src: None }];
            g
        });
        m
    }

    /// Encodes a module known to be representable (every test module is). Keeps the call sites
    /// terse; the fallible path is covered directly via `field_u32` and `EncodeError`.
    fn enc(m: &BytecodeModule) -> Vec<u8> {
        encode(m).expect("test module is representable")
    }

    // Full structural identity of two modules (v4): format, constants, the type-definition section, the
    // module instance table, and every function including its v4 signature (generic params, open-TypeExpr
    // signature, open-TypeExpr table) and code. Strengthened from the v3 helper to also compare type_defs
    // and instances, so a round-trip assertion is a genuine identity check over the whole v4 module.
    fn modules_eq(a: &BytecodeModule, b: &BytecodeModule) -> bool {
        a.format_version == b.format_version
            && a.consts.entries() == b.consts.entries()
            && a.type_defs == b.type_defs
            && a.closed == b.closed
            && a.functions.len() == b.functions.len()
            && a.functions.iter().zip(&b.functions).all(|(x, y)| {
                x.name == y.name
                    && x.arity == y.arity
                    && x.num_registers == y.num_registers
                    && x.kind == y.kind
                    && x.generic_params == y.generic_params
                    && x.params_ty == y.params_ty
                    && x.ret_ty == y.ret_ty
                    && x.captures == y.captures
                    && x.type_exprs == y.type_exprs
                    && x.code == y.code
            })
    }

    #[test]
    fn round_trip_all_instructions_and_constants() {
        let m = sample_module();
        let bytes = enc(&m);
        let back = decode(&bytes).expect("decodes");
        assert!(modules_eq(&m, &back), "round-trip must be identity");
    }

    /// Format 13: every `IntBits` sub-operation round-trips with its operands, and its layout is opcode 55, the
    /// sub-operation byte and the three registers.
    #[test]
    fn int_bits_round_trips_every_operation() {
        for op in IntBitsOp::ALL {
            let mut m = BytecodeModule::new();
            let mut f = FunctionChunk::new("f", 0);
            f.num_registers = 3;
            f.ret_ty = TypeExpr::Prim(PrimTy::Int);
            f.code = vec![
                Instr::IntBits {
                    op,
                    dst: Reg(2),
                    a: Reg(0),
                    b: Reg(1),
                },
                Instr::Return { src: Some(Reg(2)) },
            ];
            m.functions.push(f);
            let bytes = enc(&m);
            let back = decode(&bytes).expect("decodes");
            assert!(
                modules_eq(&m, &back),
                "IntBits round-trip identity ({op:?})"
            );
            assert_eq!(op::INT_BITS, 55);
        }
    }

    /// Format 13: a sub-operation byte outside `0..=5` is a controlled `BadTag`, and a truncated instruction is a
    /// controlled end of input.
    #[test]
    fn int_bits_rejects_an_unknown_operation_and_truncation() {
        let mut m = BytecodeModule::new();
        let mut f = FunctionChunk::new("f", 0);
        f.num_registers = 3;
        f.ret_ty = TypeExpr::Prim(PrimTy::Int);
        f.code = vec![Instr::IntBits {
            op: IntBitsOp::UShr,
            dst: Reg(2),
            a: Reg(0),
            b: Reg(1),
        }];
        m.functions.push(f);
        let bytes = enc(&m);
        let positions: Vec<usize> = bytes
            .iter()
            .enumerate()
            .filter(|(_, &x)| x == op::INT_BITS)
            .map(|(i, _)| i)
            .collect();
        assert_eq!(
            positions.len(),
            1,
            "the opcode byte is unique in this module"
        );
        let pos = positions[0];
        assert_eq!(bytes[pos + 1], IntBitsOp::UShr.to_byte());
        for bad in [6u8, 7, 0x80, 0xFF] {
            let mut b = bytes.clone();
            b[pos + 1] = bad;
            assert!(
                matches!(
                    decode(&b),
                    Err(DecodeError::BadTag {
                        what: "integer bit operation",
                        ..
                    })
                ),
                "sub-operation byte {bad}"
            );
        }
        assert!(decode(&bytes[..pos + 2]).is_err());
    }

    #[test]
    fn composite_eq_round_trips_both_flags() {
        for ne in [false, true] {
            let mut m = BytecodeModule::new();
            let mut f = FunctionChunk::new("f", 0);
            f.num_registers = 3;
            f.ret_ty = TypeExpr::Prim(PrimTy::Bool);
            f.code = vec![
                Instr::CompositeEq {
                    ne,
                    dst: Reg(2),
                    a: Reg(0),
                    b: Reg(1),
                },
                Instr::Return { src: Some(Reg(2)) },
            ];
            m.functions.push(f);
            let back = decode(&enc(&m)).expect("decodes");
            assert!(
                modules_eq(&m, &back),
                "CompositeEq round-trip identity (ne={ne})"
            );
        }
    }

    #[test]
    fn composite_eq_rejects_non_canonical_ne_flag() {
        // The `ne` flag must be exactly 0 or 1 (malformed-bytecode coverage): any other byte is a
        // controlled BadTag, never a lenient "nonzero = true".
        let mut m = BytecodeModule::new();
        let mut f = FunctionChunk::new("f", 0);
        f.num_registers = 3;
        f.ret_ty = TypeExpr::Prim(PrimTy::Bool);
        f.code = vec![Instr::CompositeEq {
            ne: false,
            dst: Reg(2),
            a: Reg(0),
            b: Reg(1),
        }];
        m.functions.push(f);
        let mut bytes = enc(&m);
        // In this minimal module the only byte equal to the opcode value is the opcode itself; the next
        // byte is its `ne` flag. Set it to a non-canonical 2.
        let pos = bytes
            .iter()
            .position(|&x| x == op::COMPOSITE_EQ)
            .expect("opcode present");
        bytes[pos + 1] = 2;
        assert!(matches!(decode(&bytes), Err(DecodeError::BadTag { .. })));
    }

    #[test]
    fn composite_eq_truncated_encoding_is_eof_not_panic() {
        // Truncated instruction bytes: dropping operand bytes after the opcode yields a controlled
        // UnexpectedEof, never a panic.
        let mut m = BytecodeModule::new();
        let mut f = FunctionChunk::new("f", 0);
        f.num_registers = 3;
        f.ret_ty = TypeExpr::Prim(PrimTy::Bool);
        f.code = vec![Instr::CompositeEq {
            ne: false,
            dst: Reg(2),
            a: Reg(0),
            b: Reg(1),
        }];
        m.functions.push(f);
        let bytes = enc(&m);
        let truncated = &bytes[..bytes.len() - 2]; // cut mid-instruction operand bytes
        assert_eq!(decode(truncated).unwrap_err(), DecodeError::UnexpectedEof);
    }

    #[test]
    fn encoding_starts_with_magic_and_version() {
        let bytes = enc(&sample_module());
        assert_eq!(&bytes[0..4], &MAGIC);
        assert_eq!(
            u16::from_le_bytes([bytes[4], bytes[5]]),
            BYTECODE_FORMAT_VERSION
        );
    }

    #[test]
    fn encoding_is_deterministic() {
        let m = sample_module();
        assert_eq!(enc(&m), enc(&m));
    }

    #[test]
    fn negative_zero_and_nan_survive_round_trip() {
        let mut m = BytecodeModule::new();
        m.consts.intern(Const::Float(FloatBits::from_f64(0.0)));
        m.consts.intern(Const::Float(FloatBits::from_f64(-0.0)));
        m.consts.intern(Const::Float(FloatBits(f64::NAN.to_bits())));
        let back = decode(&enc(&m)).unwrap();
        assert_eq!(m.consts.entries(), back.consts.entries());
        // +0.0 and -0.0 stayed distinct (bit-for-bit).
        assert_ne!(back.consts.entries()[0], back.consts.entries()[1]);
    }

    // ---- negative / malformed inputs: controlled errors, never panic -----------------

    #[test]
    fn empty_input_is_eof_not_panic() {
        assert_eq!(decode(&[]).unwrap_err(), DecodeError::UnexpectedEof);
    }

    #[test]
    fn bad_magic_is_rejected() {
        let mut bytes = enc(&sample_module());
        bytes[0] ^= 0xFF;
        assert_eq!(decode(&bytes).unwrap_err(), DecodeError::BadMagic);
    }

    #[test]
    fn unsupported_version_is_rejected() {
        let mut bytes = enc(&sample_module());
        bytes[4] = 0xFE;
        bytes[5] = 0xCA;
        assert!(matches!(
            decode(&bytes),
            Err(DecodeError::UnsupportedVersion { .. })
        ));
    }

    #[test]
    fn historical_v1_format_is_rejected_by_the_alpha_pipeline() {
        // ADR-0025: the historical Milestone-0 format is version 1. The Alpha pipeline runs a single
        // runtime and does not accept v1 (no dual-format support). A module whose version word is the
        // real historical `1` is rejected with the exact (found: 1, expected: 2) codes — this pins the
        // v1-rejection contract independently of the generic unknown-version test above. (The historical
        // v1 *byte layout* itself is preserved as documentation in ADR-0025.)
        let mut bytes = enc(&sample_module());
        bytes[4] = 0x01; // format version low byte = 1 (v1)
        bytes[5] = 0x00;
        assert_eq!(
            decode(&bytes).unwrap_err(),
            DecodeError::UnsupportedVersion {
                found: 1,
                expected: BYTECODE_FORMAT_VERSION,
            }
        );
    }

    #[test]
    fn truncation_is_eof() {
        let bytes = enc(&sample_module());
        for cut in 0..bytes.len() {
            // Any truncated prefix must fail cleanly (no panic), not decode.
            let _ = decode(&bytes[..cut]);
        }
        // A prefix that is clearly incomplete is an EOF.
        assert!(decode(&bytes[..bytes.len() - 1]).is_err());
    }

    #[test]
    fn trailing_bytes_are_rejected() {
        let mut bytes = enc(&sample_module());
        bytes.push(0);
        assert_eq!(decode(&bytes).unwrap_err(), DecodeError::TrailingBytes);
    }

    #[test]
    fn unknown_opcode_is_rejected() {
        // Build a one-function module whose single instruction opcode is invalid.
        let mut m = BytecodeModule::new();
        let mut f = FunctionChunk::new("x", 0);
        f.num_registers = 1;
        f.code = vec![Instr::Return { src: None }];
        m.functions.push(f);
        let mut bytes = enc(&m);
        // The last instruction's opcode byte is `RETURN`'s; corrupt it to an unknown opcode.
        // Find the RETURN opcode (15) near the end and flip it to 200.
        let pos = bytes.iter().rposition(|&b| b == op::RETURN).unwrap();
        bytes[pos] = 200;
        assert!(matches!(decode(&bytes), Err(DecodeError::BadOpcode(200))));
    }

    #[test]
    fn bad_utf8_string_is_rejected() {
        // Hand-build: MAGIC + version + 1 const (STR with invalid UTF-8) + 0 functions.
        let mut w = Writer::default();
        w.out.extend_from_slice(&MAGIC);
        w.u16(BYTECODE_FORMAT_VERSION);
        w.u32(1); // one constant
        w.u8(ctag::STR);
        w.bytes(&[0xFF, 0xFE], "test").unwrap(); // invalid UTF-8
        w.u32(0); // zero functions
        assert_eq!(decode(&w.out).unwrap_err(), DecodeError::BadUtf8);
    }

    #[test]
    fn out_of_range_constant_index_is_rejected() {
        let mut m = BytecodeModule::new();
        m.consts.intern(Const::Int(1)); // pool size 1 → only index 0 valid
        let mut f = FunctionChunk::new("x", 0);
        f.num_registers = 1;
        f.code = vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(5),
            },
            Instr::Return { src: None },
        ];
        m.functions.push(f);
        assert_eq!(
            decode(&enc(&m)).unwrap_err(),
            DecodeError::IndexOutOfRange { what: "constant" }
        );
    }

    #[test]
    fn out_of_range_jump_target_is_rejected() {
        let mut m = BytecodeModule::new();
        let mut f = FunctionChunk::new("x", 0);
        f.num_registers = 1;
        f.code = vec![Instr::Jump {
            target: CodeOffset(99),
        }];
        m.functions.push(f);
        assert_eq!(
            decode(&enc(&m)).unwrap_err(),
            DecodeError::IndexOutOfRange {
                what: "jump target"
            }
        );
    }

    #[test]
    fn out_of_range_function_index_is_rejected() {
        let mut m = BytecodeModule::new();
        let mut f = FunctionChunk::new("x", 0);
        f.num_registers = 1;
        f.code = vec![
            Instr::Call {
                func: FuncIdx(7),
                base: Reg(0),
                argc: 0,
                dst: Reg(0),
                targs: Vec::new(),
            },
            Instr::Return { src: None },
        ];
        m.functions.push(f);
        assert_eq!(
            decode(&enc(&m)).unwrap_err(),
            DecodeError::IndexOutOfRange { what: "function" }
        );
    }

    // ---- encoder representability (pure validation, no giant allocation) ----------

    #[test]
    fn field_u32_accepts_representable_values() {
        // Zero, an ordinary value, and the exact maximum are accepted and returned unchanged.
        assert_eq!(field_u32(0, "x"), Ok(0));
        assert_eq!(field_u32(42, "x"), Ok(42));
        assert_eq!(field_u32(u32::MAX as usize, "x"), Ok(u32::MAX));
    }

    #[test]
    fn field_u32_rejects_non_representable_values() {
        // The first non-representable value (max + 1) and an extreme value both yield a controlled
        // error — never truncation/wrapping/panic. `usize` is 64-bit on the supported targets, so
        // these values are expressible; the check is pure over the number, with no allocation.
        let first_bad = u32::MAX as usize + 1;
        assert_eq!(
            field_u32(first_bad, "constant-pool count"),
            Err(EncodeError::FieldTooLarge {
                what: "constant-pool count",
                value: first_bad as u64,
                max: MAX_FORMAT_FIELD,
            })
        );
        assert!(matches!(
            field_u32(usize::MAX, "code length"),
            Err(EncodeError::FieldTooLarge { .. })
        ));
    }

    #[test]
    fn encode_is_ok_for_representable_module_and_error_displays() {
        // A normal module encodes successfully (the fallible signature does not disturb valid
        // modules); the error type renders a human-readable message.
        assert!(encode(&sample_module()).is_ok());
        let e = EncodeError::FieldTooLarge {
            what: "code length",
            value: u64::from(u32::MAX) + 1,
            max: MAX_FORMAT_FIELD,
        };
        assert!(e.to_string().contains("not representable"));
    }

    // ---- independent binary-format fixtures (bytes authored by hand) -------------
    //
    // These expected byte vectors are written by hand from the format spec (format version 2;
    // ADR-0025), *not* produced by the encoder under test. Each fixture is checked **both** ways: the
    // encoder must emit exactly these bytes, and the decoder must accept exactly these bytes and
    // rebuild the model. This pins magic, version, endianness, const tags, opcode identity, operand
    // order and width, length/count fields, the per-function signature block (v2), and the
    // Float/Bool/Unit/UTF-8 representations. (Historical v1 bytes are documented in ADR-0025.)

    #[test]
    fn fixture_empty_module_exact_bytes() {
        // v13 header and section layout, hand-derived from the format (NOT the encoder):
        // MAGIC + version(13) + n_consts(0) + n_typedefs(0) + n_closed(0) + imports(0, 0) + n_funcs(0).
        let expected: &[u8] = &[
            0x50, 0x55, 0x52, 0x62, // "PURb"
            0x0D, 0x00, // format version = 13 (u16 LE; v12 plus the imports section)
            0x00, 0x00, 0x00, 0x00, // n_consts = 0
            0x00, 0x00, 0x00, 0x00, // n_typedefs = 0
            0x00, 0x00, 0x00, 0x00, // n_closed = 0 (v5 closed type table)
            0x00, 0x00, 0x00, 0x00, // n_native_imports = 0 (v13)
            0x00, 0x00, 0x00, 0x00, // n_handle_imports = 0 (v13)
            0x00, 0x00, 0x00, 0x00, // n_funcs = 0
        ];
        let m = BytecodeModule::new();
        assert_eq!(
            enc(&m),
            expected,
            "encoder must match the hand-written bytes"
        );
        let back = decode(expected).expect("hand-written bytes decode");
        assert!(back.consts.entries().is_empty() && back.functions.is_empty());
        assert_eq!(back.format_version, BYTECODE_FORMAT_VERSION);
    }

    #[test]
    fn fixture_full_module_exact_bytes() {
        // Model: consts [Int(1), Float(-0.0), Str("Oi"), Bool(true), Unit]; one function "f",
        // arity 1, num_registers 3, code [LoadConst r1,k0; Jump ->1; Return Some(r1)].
        // v5 bytes, hand-derived from the v5 format (NOT the encoder): version 5, the closed type table
        // count (0), and the v5 function layout (kind byte = 0 plain after num_registers; n_generic_params=0;
        // params_ty = one Prim(Int) TypeExpr, no count prefix; ret_ty = Prim(Int); n_captures=0 (u16);
        // n_type_exprs=0).
        let expected: &[u8] = &[
            // header
            0x50, 0x55, 0x52, 0x62, // MAGIC
            0x0D,
            0x00, // version 13 (v8 layout; v9's open-upvalue forms; the collection key operation, opcode 52, the
            // map match instruction, opcode 53, the typed map index write, opcode 54, and the v13 imports section)
            // constant pool: count = 5
            0x05, 0x00, 0x00, 0x00, // const0 Int(1): tag 0 + i64 LE
            0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            // const1 Float(-0.0): tag 1 + u64 LE of 0x8000_0000_0000_0000
            0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80,
            // const2 Str("Oi"): tag 2 + len(2) + 'O','i'
            0x02, 0x02, 0x00, 0x00, 0x00, 0x4F, 0x69, // const3 Bool(true): tag 3 + 1
            0x03, 0x01, // const4 Unit: tag 4
            0x04, // type-definition section: count = 0
            0x00, 0x00, 0x00, 0x00, // n_typedefs = 0
            0x00, 0x00, 0x00, 0x00, // n_closed = 0 (v5 closed type table)
            0x00, 0x00, 0x00, 0x00, // n_native_imports = 0 (v13)
            0x00, 0x00, 0x00, 0x00, // n_handle_imports = 0 (v13)
            // function table: count = 1
            0x01, 0x00, 0x00, 0x00, // fn name "f": len(1) + 'f'
            0x01, 0x00, 0x00, 0x00, 0x66, // arity = 1 (u16 LE)
            0x01, 0x00, // num_registers = 3 (u32 LE)
            0x03, 0x00, 0x00, 0x00, // kind = 0 (plain)
            0x00, // v5 signature:
            0x00, 0x00, // n_generic_params = 0 (u16)
            0x02, // params_ty[0] = TypeExpr::Prim(Int) (tag 0x02), arity=1 so no count prefix
            0x02, // ret_ty = TypeExpr::Prim(Int) (tag 0x02)
            0x00, 0x00, // n_captures = 0 (u16)
            0x00, 0x00, 0x00, 0x00, // n_type_exprs = 0 (u32)
            0x03, 0x00, 0x00, 0x00, // code length = 3
            // instr0 LoadConst: op 0 + dst reg 1 + k 0
            0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            // instr1 Jump: op 11 + target 1
            0x0B, 0x01, 0x00, 0x00, 0x00,
            // instr2 Return Some(r1): op 15 + has(1) + reg 1
            0x0F, 0x01, 0x01, 0x00, 0x00, 0x00,
        ];

        // Build the exact model the bytes describe.
        let mut m = BytecodeModule::new();
        let k0 = m.consts.intern(Const::Int(1));
        m.consts.intern(Const::Float(FloatBits::from_f64(-0.0)));
        m.consts.intern(Const::Str("Oi".to_string()));
        m.consts.intern(Const::Bool(true));
        m.consts.intern(Const::Unit);
        let mut f = FunctionChunk::new("f", 1);
        f.num_registers = 3;
        f.params_ty = vec![TypeExpr::Prim(PrimTy::Int)];
        f.ret_ty = TypeExpr::Prim(PrimTy::Int);
        f.code = vec![
            Instr::LoadConst { dst: Reg(1), k: k0 },
            Instr::Jump {
                target: CodeOffset(1),
            },
            Instr::Return { src: Some(Reg(1)) },
        ];
        m.functions.push(f);

        // Encoder emits exactly the hand-written bytes.
        assert_eq!(enc(&m), expected, "encoder output must equal the fixture");
        // Decoder accepts exactly the hand-written bytes and rebuilds the model.
        let back = decode(expected).expect("fixture decodes");
        assert!(
            modules_eq(&m, &back),
            "fixture must decode to the same model"
        );
    }

    // ---- extreme counts fail fast (bounded by input, no OOM / no hang) ------

    #[test]
    fn huge_declared_constant_count_is_rejected_not_oom() {
        // Header declares u32::MAX constants → the default load limit rejects it before any
        // proportional allocation; without a limit it would EOF at the first missing byte.
        let mut w = Writer::default();
        w.out.extend_from_slice(&MAGIC);
        w.u16(BYTECODE_FORMAT_VERSION);
        w.u32(u32::MAX); // n_consts
        assert_eq!(
            decode(&w.out).unwrap_err(),
            DecodeError::LimitExceeded {
                what: "constant count"
            }
        );
    }

    #[test]
    fn huge_declared_function_count_is_rejected_not_oom() {
        let mut w = Writer::default();
        w.out.extend_from_slice(&MAGIC);
        w.u16(BYTECODE_FORMAT_VERSION);
        w.u32(0); // n_consts
        w.u32(0); // n_typedefs
        w.u32(0); // n_closed (v5)
        w.u32(0); // native imports (v13)
        w.u32(0); // handle imports (v13)
        w.u32(u32::MAX); // n_funcs
        assert_eq!(
            decode(&w.out).unwrap_err(),
            DecodeError::LimitExceeded {
                what: "function count"
            }
        );
    }

    /// One function header (plain, arity 0, `Unit` return, no captures/type exprs) declaring `n_code` instructions,
    /// followed by `present` `Return { src: None }` instructions.
    fn func_header(w: &mut Writer, n_code: u32, present: u32) {
        w.bytes(b"f", "test").unwrap();
        w.u16(0); // arity
        w.u32(1); // num_registers
        w.u8(0); // kind = plain
        w.u16(0); // n_generic_params
        w.u8(0); // ret_ty = Unit
        w.u16(0); // n_captures
        w.u32(0); // n_type_exprs
        w.u32(n_code);
        let one = {
            let mut m = BytecodeModule::new();
            let mut f = crate::FunctionChunk::new("f", 0);
            f.num_registers = 1;
            f.code = vec![Instr::Return { src: None }];
            m.functions.push(f);
            let b = encode(&m).unwrap();
            b[b.len() - 2..].to_vec()
        };
        for _ in 0..present {
            w.out.extend_from_slice(&one);
        }
    }

    fn module_header(n_funcs: u32) -> Writer {
        let mut w = Writer::default();
        w.out.extend_from_slice(&MAGIC);
        w.u16(BYTECODE_FORMAT_VERSION);
        w.u32(0); // n_consts
        w.u32(0); // n_typedefs
        w.u32(0); // n_closed
        w.u32(0); // native imports (v13)
        w.u32(0); // handle imports (v13)
        w.u32(n_funcs);
        w
    }

    /// Decoder containment: the module-wide decoded-instruction total is admitted against the
    /// supported cap (2^22) before each function's code is allocated. Exactly at the cap the declaration is admitted
    /// (the truncated input then fails at the first missing instruction — `UnexpectedEof`, proving admission passed);
    /// one more is refused at decode stage before any instruction is read or allocated, including across functions.
    #[test]
    fn aggregate_decoded_instructions_are_admitted_before_allocation() {
        let cap = u32::try_from(crate::verify::MAX_SUPPORTED_TOTAL_INSTRUCTIONS).unwrap();
        let wide = DecodeLimits {
            max_code_len: u32::MAX,
            ..DecodeLimits::default()
        };
        let total = DecodeError::LimitExceeded {
            what: "total instructions",
        };
        // Single function: cap admitted, cap + 1 refused.
        let mut w = module_header(1);
        func_header(&mut w, cap, 0);
        assert_eq!(
            decode_with_limits(&w.out, &wide).unwrap_err(),
            DecodeError::UnexpectedEof
        );
        let mut w = module_header(1);
        func_header(&mut w, cap + 1, 0);
        assert_eq!(decode_with_limits(&w.out, &wide).unwrap_err(), total);
        let mut w = module_header(1);
        func_header(&mut w, u32::MAX, 0);
        assert_eq!(decode_with_limits(&w.out, &wide).unwrap_err(), total);
        // Crossing functions: 3 decoded instructions, then a function declaring cap - 3 (admitted) / cap - 2 (refused).
        let mut w = module_header(2);
        func_header(&mut w, 3, 3);
        func_header(&mut w, cap - 3, 0);
        assert_eq!(
            decode_with_limits(&w.out, &wide).unwrap_err(),
            DecodeError::UnexpectedEof
        );
        let mut w = module_header(2);
        func_header(&mut w, 3, 3);
        func_header(&mut w, cap - 2, 0);
        assert_eq!(decode_with_limits(&w.out, &wide).unwrap_err(), total);
        // Precedence (accepted change): the total-cap refusal comes before a later malformed byte in the same input.
        let mut w = module_header(2);
        func_header(&mut w, 3, 3);
        func_header(&mut w, cap - 2, 0);
        w.out.extend_from_slice(&[0xff; 8]);
        assert_eq!(decode_with_limits(&w.out, &wide).unwrap_err(), total);
        // Default limits: the per-function cap (2^20) still applies first.
        let mut w = module_header(1);
        func_header(&mut w, cap, 0);
        assert_eq!(
            decode(&w.out).unwrap_err(),
            DecodeError::LimitExceeded {
                what: "code length"
            }
        );
        // A short input declaring a long function reserves only what the remaining input can hold — a
        // header declaring 2^20 instructions followed by 6 bytes of code decodes the 3 present instructions and then
        // fails at end of input, having reserved capacity for at most 3 instructions.
        let mut w = module_header(1);
        func_header(&mut w, 1 << 20, 3);
        assert_eq!(decode(&w.out).unwrap_err(), DecodeError::UnexpectedEof);
        let mut r = Reader {
            buf: &[0u8; 7],
            pos: 1,
        };
        assert_eq!(
            ((1u32 << 20) as usize).min(r.remaining() / MIN_INSTR_BYTES),
            3
        );
        r.pos = 7;
        assert_eq!(r.remaining(), 0);
        // A host allocation failure of the code reservation is `StorageUnavailable` (not a limit), reported before
        // any instruction is read; the next decode is unaffected.
        let mut w = module_header(1);
        func_header(&mut w, 2, 2);
        FAIL_CODE_RESERVE.with(|f| f.set(true));
        assert_eq!(
            decode(&w.out).unwrap_err(),
            DecodeError::StorageUnavailable {
                what: "code storage"
            }
        );
        assert_eq!(decode(&w.out).unwrap().functions[0].code.len(), 2);
        // A complete small module still decodes.
        let mut w = module_header(1);
        func_header(&mut w, 2, 2);
        assert_eq!(decode(&w.out).unwrap().functions[0].code.len(), 2);
    }

    #[test]
    fn huge_declared_code_length_is_rejected_not_oom() {
        let mut w = Writer::default();
        w.out.extend_from_slice(&MAGIC);
        w.u16(BYTECODE_FORMAT_VERSION);
        w.u32(0); // n_consts
        w.u32(0); // n_typedefs
        w.u32(0); // n_closed (v5)
        w.u32(0); // native imports (v13)
        w.u32(0); // handle imports (v13)
        w.u32(1); // n_funcs
        w.bytes(b"f", "test").unwrap(); // name
        w.u16(0); // arity
        w.u32(0); // num_registers
        w.u8(0); // kind = plain (v5)
        w.u16(0); // v4 signature: n_generic_params = 0
        w.u8(0); // ret_ty = TypeExpr::Prim(Unit) (arity 0 ⇒ no params_ty entries)
        w.u16(0); // n_captures = 0 (v5)
        w.u32(0); // n_type_exprs = 0
        w.u32(u32::MAX); // code length
        assert_eq!(
            decode(&w.out).unwrap_err(),
            DecodeError::LimitExceeded {
                what: "code length"
            }
        );
    }

    #[test]
    fn huge_declared_param_count_is_rejected_not_oom() {
        // v4: a function header declaring a huge `arity` but providing no `params_ty` bytes must fail by
        // EOF — never by pre-allocating a signature vector proportional to the declared count (BC-04). In
        // v4 the parameter-type count equals `arity`, and the entries are read as real input bytes.
        let mut w = Writer::default();
        w.out.extend_from_slice(&MAGIC);
        w.u16(BYTECODE_FORMAT_VERSION);
        w.u32(0); // n_consts
        w.u32(0); // n_typedefs
        w.u32(0); // n_closed (v5)
        w.u32(0); // native imports (v13)
        w.u32(0); // handle imports (v13)
        w.u32(1); // n_funcs
        w.bytes(b"f", "test").unwrap(); // name
        w.u16(u16::MAX); // arity: enormous
        w.u32(0); // num_registers
        w.u8(0); // kind = plain (v5)
        w.u16(0); // n_generic_params = 0 — params_ty must then hold `arity` entries, but no bytes follow
        assert_eq!(decode(&w.out).unwrap_err(), DecodeError::UnexpectedEof);
    }

    #[test]
    fn param_count_over_limit_is_rejected() {
        // v4 L1: a function declaring more generic type parameters than `max_type_params_per_decl` is a
        // controlled load limit (`TooManyTypeParams`), independent of whether the bound bytes are present.
        let mut w = Writer::default();
        w.out.extend_from_slice(&MAGIC);
        w.u16(BYTECODE_FORMAT_VERSION);
        w.u32(0); // n_consts
        w.u32(0); // n_typedefs
        w.u32(0); // n_closed (v5)
        w.u32(0); // native imports (v13)
        w.u32(0); // handle imports (v13)
        w.u32(1); // n_funcs
        w.bytes(b"f", "test").unwrap(); // name
        w.u16(0); // arity
        w.u32(0); // num_registers
        w.u8(0); // kind = plain (v5)
        w.u16(4); // n_generic_params = 4
        let limits = DecodeLimits {
            max_type_params_per_decl: 2,
            ..DecodeLimits::default()
        };
        assert_eq!(
            decode_with_limits(&w.out, &limits).unwrap_err(),
            DecodeError::TooManyTypeParams { what: "function" }
        );
    }

    #[test]
    fn v4_type_def_section_roundtrips() {
        // A module carrying a record and an enum type-def round-trips through encode→decode (format v4).
        // Non-generic defs have no type parameters; a composite-typed field is a closed `App(base, [])`.
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "Point".to_string(),
            params: vec![],
            fields: vec![
                ("x".to_string(), TypeExpr::Prim(PrimTy::Int)),
                ("y".to_string(), TypeExpr::Prim(PrimTy::Int)),
            ],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        });
        // A record with a composite-typed field: Line { from: Point } ⇒ closed App(Point=0, []).
        m.type_defs.push(TypeDef::Record {
            name: "Line".to_string(),
            params: vec![],
            fields: vec![(
                "from".to_string(),
                TypeExpr::App {
                    base: 0,
                    args: vec![],
                },
            )],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        });
        m.type_defs.push(TypeDef::Enum {
            name: "Status".to_string(),
            params: vec![],
            variants: vec![
                EnumVariant {
                    name: "Off".to_string(),
                    payloads: vec![],
                },
                EnumVariant {
                    name: "On".to_string(),
                    payloads: vec![
                        TypeExpr::Prim(PrimTy::Bool),
                        TypeExpr::Prim(PrimTy::Str),
                        TypeExpr::App {
                            base: 0,
                            args: vec![],
                        },
                    ],
                },
            ],
            intrinsic: None,
        });
        let bytes = enc(&m);
        let back = decode(&bytes).expect("module with type-defs decodes");
        assert_eq!(back.format_version, 13);
        assert_eq!(back.type_defs, m.type_defs);
    }

    #[test]
    fn composite_opcodes_roundtrip() {
        // A module with a record def and an enum def, plus a function using all 7 composite opcodes,
        // round-trips through encode→decode (the code vector is preserved exactly).
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "P".to_string(),
            params: vec![],
            fields: vec![("x".to_string(), TypeExpr::Prim(PrimTy::Int))],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        });
        m.type_defs.push(TypeDef::Enum {
            name: "E".to_string(),
            params: vec![],
            variants: vec![
                EnumVariant {
                    name: "A".to_string(),
                    payloads: vec![],
                },
                EnumVariant {
                    name: "B".to_string(),
                    payloads: vec![TypeExpr::Prim(PrimTy::Int)],
                },
            ],
            intrinsic: None,
        });
        // v4 instance table: one canonical App(base, []) per composite def; instance id == typedef idx.
        m.closed.push(crate::ClosedEntry::from(InstanceEntry {
            base: 0,
            args: vec![],
        }));
        m.closed.push(crate::ClosedEntry::from(InstanceEntry {
            base: 1,
            args: vec![],
        }));
        let mut f = FunctionChunk::new("f", 0);
        f.num_registers = 4;
        f.code = vec![
            Instr::NewRecord {
                dst: Reg(0),
                ty: TypeRef::Instance(0),
                field_regs: vec![Reg(1), Reg(2)],
            },
            Instr::GetField {
                dst: Reg(1),
                src: Reg(0),
                field_idx: 0,
            },
            Instr::SetField {
                target: Reg(0),
                field_idx: 0,
                value: Reg(1),
            },
            Instr::NewEnum {
                dst: Reg(2),
                ty: TypeRef::Instance(1),
                variant: 1,
                arg_regs: vec![Reg(1)],
            },
            Instr::GetTag {
                dst: Reg(3),
                src: Reg(2),
            },
            Instr::GetPayload {
                dst: Reg(1),
                src: Reg(2),
                variant: 1,
                slot: 0,
            },
            Instr::MatchDispatch {
                scrutinee: Reg(2),
                arms: vec![(0, CodeOffset(7)), (1, CodeOffset(7))],
                default: CodeOffset(7),
            },
            Instr::Return { src: None },
        ];
        m.functions.push(f);
        let bytes = enc(&m);
        let back = decode(&bytes).expect("composite-op module decodes");
        assert_eq!(back.functions[0].code, m.functions[0].code);
        assert_eq!(back.type_defs, m.type_defs);
    }

    #[test]
    fn v1_to_v12_are_rejected_only_v13_accepted() {
        // The active pipeline accepts only v13: v1 through v12 headers are UnsupportedVersion (no dual runtime; an
        // older module is recompiled). v6 in particular is never reinterpreted (copied argument windows); v8 is not
        // either (its captured `var`s are heap cells, v9's are open upvalues). Each later format adds opcodes or
        // sections, so v9 (without opcode 52), v10 (without opcode 53), v11 (without opcode 54) and v12 (without the
        // imports section, so its natives have no identity) are rejected as well, and 14 stays unknown.
        for bad in [0u16, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, u16::MAX] {
            let mut w = Writer::default();
            w.out.extend_from_slice(&MAGIC);
            w.u16(bad);
            w.u32(0); // n_consts
            w.u32(0); // (would-be) next section
            w.u32(0);
            assert_eq!(
                decode(&w.out).unwrap_err(),
                DecodeError::UnsupportedVersion {
                    found: bad,
                    expected: 13,
                },
                "version {bad} must be rejected"
            );
        }
    }

    #[test]
    fn bad_type_def_kind_is_rejected() {
        // A type-def kind byte other than 0 (record) or 1 (enum) is a controlled decode error.
        let mut w = Writer::default();
        w.out.extend_from_slice(&MAGIC);
        w.u16(BYTECODE_FORMAT_VERSION);
        w.u32(0); // n_consts
        w.u32(1); // n_typedefs = 1
        w.u8(9); // invalid kind
        assert_eq!(
            decode(&w.out).unwrap_err(),
            DecodeError::BadTypeDefKind { kind: 9 }
        );
    }

    #[test]
    fn unknown_type_def_kinds_after_the_record_with_flags_are_rejected() {
        // Kinds 0..=3 are defined (3: a record whose fields carry flags, format v13); 4 and above are unknown.
        for kind in [4u8, 5, 0x7F, 0x80, 0xFF] {
            let mut w = Writer::default();
            w.out.extend_from_slice(&MAGIC);
            w.u16(BYTECODE_FORMAT_VERSION);
            w.u32(0); // n_consts
            w.u32(1); // n_typedefs = 1
            w.u8(kind);
            assert_eq!(
                decode(&w.out).unwrap_err(),
                DecodeError::BadTypeDefKind { kind }
            );
        }
    }

    /// A module whose only type definition is `R { a: Int, b: Int }` with the given visibility.
    fn record_ab_module(visibility: FieldVisibility) -> BytecodeModule {
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "R".to_string(),
            params: vec![],
            fields: vec![
                ("a".to_string(), TypeExpr::Prim(PrimTy::Int)),
                ("b".to_string(), TypeExpr::Prim(PrimTy::Int)),
            ],
            visibility,
        });
        m
    }

    /// The bytes of [`record_ab_module`] with its type definition written by hand: `kind`, then, when `flags` is
    /// given, one flags byte after each field's type. Built from the encoder's all-public bytes by replacing exactly
    /// the type-definition bytes, so everything else is the encoder's.
    fn record_ab_bytes(kind: u8, flags: Option<[u8; 2]>) -> Vec<u8> {
        let base = enc(&record_ab_module(FieldVisibility::ALL_PUBLIC));
        let mut td0 = Writer::default();
        enc_type_def(
            &mut td0,
            &record_ab_module(FieldVisibility::ALL_PUBLIC).type_defs[0],
        )
        .unwrap();
        let at = base
            .windows(td0.out.len())
            .position(|w| w == td0.out.as_slice())
            .expect("the type definition occurs in the module");
        let mut td = Writer::default();
        td.u8(kind);
        td.bytes(b"R", "name").unwrap();
        td.u16(0); // no type parameters
        td.u16(2); // two fields
        for (k, f) in ["a", "b"].iter().enumerate() {
            td.bytes(f.as_bytes(), "field name").unwrap();
            enc_type_expr(&mut td, &TypeExpr::Prim(PrimTy::Int)).unwrap();
            if let Some(fl) = flags {
                td.u8(fl[k]);
            }
        }
        let mut out = base[..at].to_vec();
        out.extend_from_slice(&td.out);
        out.extend_from_slice(&base[at + td0.out.len()..]);
        out
    }

    #[test]
    fn record_field_privacy_encoding_is_canonical() {
        // A record without a private field is kind 0 with no flag bytes (the bytes every earlier record had); one with
        // a private field is kind 3 with one flags byte per field. The hand-written layouts equal the encoder's.
        let public = enc(&record_ab_module(FieldVisibility::ALL_PUBLIC));
        assert_eq!(record_ab_bytes(0, None), public);
        assert_eq!(
            enc(&record_ab_module(FieldVisibility::from_private_flags([
                false, false
            ]))),
            public
        );
        let b_private = FieldVisibility::from_private_flags([false, true]);
        let bytes = enc(&record_ab_module(b_private.clone()));
        assert_eq!(bytes, record_ab_bytes(3, Some([0, 1])));
        assert_eq!(bytes.len(), public.len() + 2);
        let back = decode(&bytes).expect("a record with a private field decodes");
        assert_eq!(back.type_defs, record_ab_module(b_private).type_defs);
        for (flags, private) in [([1u8, 0], [true, false]), ([1, 1], [true, true])] {
            let back = decode(&record_ab_bytes(3, Some(flags))).expect("decodes");
            let TypeDef::Record { visibility, .. } = &back.type_defs[0] else {
                panic!("a record");
            };
            assert_eq!(*visibility, FieldVisibility::from_private_flags(private));
            assert_eq!(enc(&back), record_ab_bytes(3, Some(flags)));
        }
    }

    #[test]
    fn record_field_flags_reject_reserved_bits_and_non_canonical_kind() {
        for flags in [[2u8, 0], [0, 2], [3, 0], [0x80, 1], [1, 0xFE], [0xFF, 0xFF]] {
            let bad = flags.iter().copied().find(|b| b & !1 != 0).unwrap();
            assert_eq!(
                decode(&record_ab_bytes(3, Some(flags))).unwrap_err(),
                DecodeError::BadTag {
                    what: "record field flags",
                    value: bad,
                },
                "{flags:?}"
            );
        }
        // Kind 3 with no private field is not the canonical encoding of any record.
        assert_eq!(
            decode(&record_ab_bytes(3, Some([0, 0]))).unwrap_err(),
            DecodeError::BadTag {
                what: "record field flags (kind 3 without a private field)",
                value: 0,
            }
        );
        // An input that ends where a flags byte is due is a truncation, for the first and for the last field.
        for cut_at_field in [0usize, 1] {
            let mut w = Writer::default();
            w.out.extend_from_slice(&MAGIC);
            w.u16(BYTECODE_FORMAT_VERSION);
            w.u32(0); // n_consts
            w.u32(1); // n_typedefs = 1
            w.u8(3);
            w.bytes(b"R", "name").unwrap();
            w.u16(0);
            w.u16(2);
            for (k, f) in ["a", "b"].iter().enumerate() {
                w.bytes(f.as_bytes(), "field name").unwrap();
                enc_type_expr(&mut w, &TypeExpr::Prim(PrimTy::Int)).unwrap();
                if k == cut_at_field {
                    break;
                }
                w.u8(1);
            }
            assert_eq!(decode(&w.out).unwrap_err(), DecodeError::UnexpectedEof);
        }
    }

    #[test]
    fn huge_declared_type_def_count_is_rejected_not_oom() {
        // A declared type-def count beyond the limit is a controlled LimitExceeded, never an OOM.
        let mut w = Writer::default();
        w.out.extend_from_slice(&MAGIC);
        w.u16(BYTECODE_FORMAT_VERSION);
        w.u32(0); // n_consts
        w.u32(u32::MAX); // n_typedefs: enormous
        assert_eq!(
            decode(&w.out).unwrap_err(),
            DecodeError::LimitExceeded {
                what: "type-definition count"
            }
        );
    }

    #[test]
    fn inconsistent_string_length_is_eof() {
        // A STR constant whose declared length overruns the remaining bytes.
        let mut w = Writer::default();
        w.out.extend_from_slice(&MAGIC);
        w.u16(BYTECODE_FORMAT_VERSION);
        w.u32(1); // one constant
        w.u8(ctag::STR);
        w.u32(1000); // claims 1000 bytes
        w.out.extend_from_slice(b"hi"); // but only 2 are present
        assert_eq!(decode(&w.out).unwrap_err(), DecodeError::UnexpectedEof);
    }

    // ---- deterministic single-byte mutations never panic -------------------------

    #[test]
    fn single_byte_mutations_never_panic() {
        // Exhaustive, deterministic: replace each byte of a valid artifact with a spread of
        // values and require decoding to return Ok or Err — never panic / UB / hang.
        let valid = enc(&sample_module());
        for pos in 0..valid.len() {
            for &v in &[0x00_u8, 0x01, 0x7F, 0x80, 0xFE, 0xFF] {
                let mut bytes = valid.clone();
                if bytes[pos] == v {
                    continue;
                }
                bytes[pos] = v;
                // Must not panic. The result (Ok or Err) is irrelevant here.
                let _ = decode(&bytes);
            }
        }
        // The untouched artifact still decodes.
        assert!(decode(&valid).is_ok());
    }

    #[test]
    fn decode_limits_reject_before_allocation() {
        let bytes = enc(&sample_module());
        // Input-length limit.
        let tiny_input = DecodeLimits {
            max_input_len: 4,
            ..DecodeLimits::default()
        };
        assert_eq!(
            decode_with_limits(&bytes, &tiny_input).unwrap_err(),
            DecodeError::LimitExceeded {
                what: "input length"
            }
        );
        // Constant-count limit (the sample module has several constants).
        let no_consts = DecodeLimits {
            max_constants: 0,
            ..DecodeLimits::default()
        };
        assert_eq!(
            decode_with_limits(&bytes, &no_consts).unwrap_err(),
            DecodeError::LimitExceeded {
                what: "constant count"
            }
        );
        // Per-string limit (the sample has a string constant "áé" = 4 bytes).
        let short_str = DecodeLimits {
            max_string_len: 1,
            ..DecodeLimits::default()
        };
        assert_eq!(
            decode_with_limits(&bytes, &short_str).unwrap_err(),
            DecodeError::LimitExceeded {
                what: "string length"
            }
        );
        // The default limits accept the module unchanged (round-trip identity preserved).
        assert!(modules_eq(&sample_module(), &decode(&bytes).unwrap()));
    }

    #[test]
    fn decode_limits_reject_function_and_code_counts() {
        let bytes = enc(&sample_module());
        let no_funcs = DecodeLimits {
            max_functions: 0,
            ..DecodeLimits::default()
        };
        assert_eq!(
            decode_with_limits(&bytes, &no_funcs).unwrap_err(),
            DecodeError::LimitExceeded {
                what: "function count"
            }
        );
        let short_code = DecodeLimits {
            max_code_len: 1,
            ..DecodeLimits::default()
        };
        assert_eq!(
            decode_with_limits(&bytes, &short_code).unwrap_err(),
            DecodeError::LimitExceeded {
                what: "code length"
            }
        );
    }

    #[test]
    fn count_limits_are_exact() {
        // Each counted quantity is accepted at exactly its value and rejected one below it: the input length, the
        // constant count, the function count, the longest function's code length, and the type-definition count.
        let mut m = sample_module();
        for i in 0..3 {
            m.type_defs.push(TypeDef::Record {
                name: format!("R{i}"),
                params: vec![],
                fields: vec![],
                visibility: crate::FieldVisibility::ALL_PUBLIC,
            });
        }
        let n_defs = m.type_defs.len() as u64;
        let bytes = enc(&m);
        let n_consts = m.consts.entries().len() as u32;
        let n_funcs = m.functions.len() as u32;
        let code = m.functions.iter().map(|f| f.code.len()).max().unwrap() as u32;
        assert!(n_consts > 1 && n_funcs > 0 && code > 1);
        type Set = fn(&mut DecodeLimits, u64);
        let cases: [(Set, u64, &str); 5] = [
            (
                |l, v| l.max_input_len = v as usize,
                bytes.len() as u64,
                "input length",
            ),
            (
                |l, v| l.max_constants = v as u32,
                u64::from(n_consts),
                "constant count",
            ),
            (
                |l, v| l.max_functions = v as u32,
                u64::from(n_funcs),
                "function count",
            ),
            (
                |l, v| l.max_code_len = v as u32,
                u64::from(code),
                "code length",
            ),
            (
                |l, v| l.max_type_defs = v as u32,
                n_defs,
                "type-definition count",
            ),
        ];
        for (set, exact, what) in cases {
            let mut at = DecodeLimits::default();
            set(&mut at, exact);
            assert!(decode_with_limits(&bytes, &at).is_ok(), "{what} at {exact}");
            let mut under = DecodeLimits::default();
            set(&mut under, exact - 1);
            assert_eq!(
                decode_with_limits(&bytes, &under).unwrap_err(),
                DecodeError::LimitExceeded { what },
                "{what} at {}",
                exact - 1
            );
        }
    }

    #[test]
    fn appended_and_removed_bytes_are_controlled() {
        let valid = enc(&sample_module());
        // Extra trailing bytes → TrailingBytes (clean rejection).
        let mut extra = valid.clone();
        extra.extend_from_slice(&[0u8; 7]);
        assert_eq!(decode(&extra).unwrap_err(), DecodeError::TrailingBytes);
        // Every truncated prefix is a clean error, never a panic.
        for cut in 0..valid.len() {
            assert!(decode(&valid[..cut]).is_err());
        }
    }

    // ---- v4 generic decode-time validation: exact boundaries and malformed encodings --------------

    use crate::{
        CapabilityBits, ClosedArg, FuncIdx, InstanceEntry, PrimTy, Reg, TypeDef, TypeExpr,
    };

    fn int_te() -> TypeExpr {
        TypeExpr::Prim(PrimTy::Int)
    }
    fn box_of(t: TypeExpr) -> TypeExpr {
        TypeExpr::App {
            base: 0,
            args: vec![t],
        }
    }

    /// `Box<T: Equatable>{v: T}`; instance `Box<Int>`; `f(x: Box<Int>) -> Unit { g::<Int>(..); return }`;
    /// `g<T>(y: T) -> T` with open table `[Box<T>]`. Hand count of the decode-side generic accounting (v5):
    /// - L5 (one per serialized `TypeExpr` node, plus `1 + p` per closed entry with `p` primitive arguments):
    ///   Box slot `T` 1; f `Box<Int>` 2 + `Unit` 1; g `T` 1 + `T` 1; g table `Box<T>` 2; the call's type
    ///   argument `Int` 1 → 9 for type expressions; the closed entry `Box<Int>` 1 + 1 = 2 — **11**.
    /// - L10 (exact wire bytes: Prim 1 / Param 3 / App 7; closed instance 7 + 1 per primitive argument): Box
    ///   slot 3; f 7+1 and 1; g 3 and 3; g table 7+3; call targ 1 → 29 for type expressions; `Box<Int>` 7+1 = 8
    ///   — **37** (one byte more than in v4: the closed-entry kind byte).
    fn generic_module(instances: Vec<InstanceEntry>, bound: CapabilityBits) -> BytecodeModule {
        let mut m = BytecodeModule::new();
        m.type_defs = vec![TypeDef::Record {
            name: "Box".into(),
            params: vec![bound],
            fields: vec![("v".into(), TypeExpr::Param(0))],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        }];
        m.closed = (instances)
            .into_iter()
            .map(crate::ClosedEntry::from)
            .collect::<Vec<_>>();
        let mut f = FunctionChunk::new("f", 1);
        f.params_ty = vec![box_of(int_te())];
        f.num_registers = 2;
        f.code = vec![
            Instr::Call {
                func: FuncIdx(1),
                base: Reg(0),
                argc: 1,
                dst: Reg(1),
                targs: vec![int_te()],
            },
            Instr::Return { src: None },
        ];
        let mut g = FunctionChunk::new("g", 1);
        g.generic_params = vec![CapabilityBits::empty()];
        g.params_ty = vec![TypeExpr::Param(0)];
        g.ret_ty = TypeExpr::Param(0);
        g.type_exprs = vec![box_of(TypeExpr::Param(0))];
        g.num_registers = 1;
        g.code = vec![Instr::Return { src: Some(Reg(0)) }];
        m.functions = vec![f, g];
        m
    }

    fn box_int() -> InstanceEntry {
        InstanceEntry {
            base: 0,
            args: vec![ClosedArg::Prim(PrimTy::Int)],
        }
    }

    fn decode_with(
        bytes: &[u8],
        f: impl FnOnce(&mut DecodeLimits),
    ) -> Result<BytecodeModule, DecodeError> {
        let mut l = DecodeLimits::default();
        f(&mut l);
        decode_with_limits(bytes, &l)
    }

    #[test]
    fn decode_generic_budgets_at_exact_boundaries() {
        let bytes = encode(&generic_module(vec![box_int()], CapabilityBits::EQUATABLE)).unwrap();
        assert!(decode(&bytes).is_ok());
        // L5 = 9 type-expression nodes: the serialized instance entry `Box<Int>` charges no L5 node (the inherited
        // rule; it is bounded by L3 and L10).
        assert!(decode_with(&bytes, |l| l.max_type_expr_nodes = 9).is_ok());
        assert_eq!(
            decode_with(&bytes, |l| l.max_type_expr_nodes = 8).unwrap_err(),
            DecodeError::TypeExprBudget
        );
        // L10 = 37 generic metadata bytes.
        assert!(decode_with(&bytes, |l| l.max_generic_metadata_bytes = 37).is_ok());
        assert_eq!(
            decode_with(&bytes, |l| l.max_generic_metadata_bytes = 36).unwrap_err(),
            DecodeError::MetadataBudget
        );
        // L3 = 1 serialized instance.
        assert!(decode_with(&bytes, |l| l.max_distinct_instantiations = 1).is_ok());
        assert_eq!(
            decode_with(&bytes, |l| l.max_distinct_instantiations = 0).unwrap_err(),
            DecodeError::InstantiationBudget
        );
        // L1 = 1 type parameter per declaration (the record definition is decoded first).
        assert!(decode_with(&bytes, |l| l.max_type_params_per_decl = 1).is_ok());
        assert_eq!(
            decode_with(&bytes, |l| l.max_type_params_per_decl = 0).unwrap_err(),
            DecodeError::TooManyTypeParams {
                what: "record definition"
            }
        );
    }

    #[test]
    fn decode_application_depth_at_exact_boundary() {
        // A parameter of type Box<Box<Box<Int>>>: applications at depths 0, 1, 2 — max depth 3 is accepted,
        // 2 is exceeded (an application at depth d is rejected when d >= max_instantiation_depth).
        let mut m = generic_module(vec![box_int()], CapabilityBits::empty());
        m.functions[0].params_ty = vec![box_of(box_of(box_of(int_te())))];
        let bytes = encode(&m).unwrap();
        assert!(decode_with(&bytes, |l| l.max_instantiation_depth = 3).is_ok());
        assert_eq!(
            decode_with(&bytes, |l| l.max_instantiation_depth = 2).unwrap_err(),
            DecodeError::InstantiationTooDeep
        );
    }

    #[test]
    fn decode_rejects_non_canonical_instance_tables() {
        let dup = encode(&generic_module(
            vec![box_int(), box_int()],
            CapabilityBits::empty(),
        ))
        .unwrap();
        assert_eq!(decode(&dup).unwrap_err(), DecodeError::DuplicateClosedType);
        let self_ref = InstanceEntry {
            base: 0,
            args: vec![ClosedArg::Ref(0)],
        };
        let cyc = encode(&generic_module(vec![self_ref], CapabilityBits::empty())).unwrap();
        assert_eq!(decode(&cyc).unwrap_err(), DecodeError::ClosedCycle);
    }

    /// The single byte offset at which two encodings of the same length differ.
    fn single_diff(a: &[u8], b: &[u8]) -> usize {
        assert_eq!(a.len(), b.len());
        let diffs: Vec<usize> = (0..a.len()).filter(|&i| a[i] != b[i]).collect();
        assert_eq!(
            diffs.len(),
            1,
            "expected exactly one differing byte: {diffs:?}"
        );
        diffs[0]
    }

    #[test]
    fn decode_rejects_malformed_generic_tags() {
        // Instance argument tag: locate it by encoding Box<Int> vs Box<Bool>.
        let a = encode(&generic_module(vec![box_int()], CapabilityBits::empty())).unwrap();
        let mut bool_inst = box_int();
        bool_inst.args = vec![ClosedArg::Prim(PrimTy::Bool)];
        let b = encode(&generic_module(vec![bool_inst], CapabilityBits::empty())).unwrap();
        let at = single_diff(&a, &b);
        let mut open = a.clone();
        open[at] = 0x06; // a `Param` tag inside a closed instance
        assert_eq!(decode(&open).unwrap_err(), DecodeError::OpenClosedType);
        let mut bad = a.clone();
        bad[at] = 0x09;
        assert_eq!(
            decode(&bad).unwrap_err(),
            DecodeError::MalformedClosedArg { value: 0x09 }
        );
        // Capability bound byte: locate it by encoding Equatable vs Hashable bounds.
        let e = encode(&generic_module(vec![box_int()], CapabilityBits::EQUATABLE)).unwrap();
        let h = encode(&generic_module(vec![box_int()], CapabilityBits::HASHABLE)).unwrap();
        let at = single_diff(&e, &h);
        let mut reserved = e.clone();
        reserved[at] = 0x10; // a reserved high-nibble bit
        assert_eq!(
            decode(&reserved).unwrap_err(),
            DecodeError::MalformedCapabilityBits { value: 0x10 }
        );
        // Construction TypeRef tag: locate it by encoding Instance(0) vs Open(0) in the generic function.
        let with_ref = |ty: TypeRef| {
            let mut m = generic_module(vec![box_int()], CapabilityBits::empty());
            m.functions[1].num_registers = 2;
            m.functions[1].code = vec![
                Instr::NewRecord {
                    dst: Reg(1),
                    ty,
                    field_regs: vec![Reg(0)],
                },
                Instr::Return { src: Some(Reg(0)) },
            ];
            encode(&m).unwrap()
        };
        let i = with_ref(TypeRef::Instance(0));
        let o = with_ref(TypeRef::Open(0));
        let at = single_diff(&i, &o);
        let mut unknown = i.clone();
        unknown[at] = 0x02;
        assert_eq!(
            decode(&unknown).unwrap_err(),
            DecodeError::UnknownTypeRefTag { value: 0x02 }
        );
    }

    #[test]
    fn decode_rejects_open_construction_in_a_non_generic_function() {
        // No open table on the non-generic function (that is its own, earlier error): the construction alone.
        let mut m = generic_module(vec![box_int()], CapabilityBits::empty());
        m.functions[0].code = vec![
            Instr::NewRecord {
                dst: Reg(1),
                ty: TypeRef::Open(0),
                field_regs: vec![Reg(0)],
            },
            Instr::Return { src: None },
        ];
        let bytes = encode(&m).unwrap();
        assert_eq!(decode(&bytes).unwrap_err(), DecodeError::OpenInNonGeneric);
    }

    #[test]
    fn a_non_generic_function_type_table_holds_only_closed_entries() {
        // A function without type parameters may carry a closed type table (used by `CellNew`). The empty table of
        // the non-generic `f` and the one-entry table of the generic `g` decode unchanged.
        let m = generic_module(vec![box_int()], CapabilityBits::empty());
        let base = encode(&m).unwrap();
        let back = decode(&base).unwrap();
        assert!(back.functions[0].type_exprs.is_empty());
        assert_eq!(
            back.functions[1].type_exprs,
            vec![box_of(TypeExpr::Param(0))]
        );
        // A closed entry on `f` — here one no instruction names — decodes (it is validated and charged like any).
        let mut one = m.clone();
        one.functions[0].type_exprs = vec![int_te()];
        let bytes = encode(&one).unwrap();
        assert_eq!(
            decode(&bytes).unwrap().functions[0].type_exprs,
            vec![int_te()]
        );
        // An entry mentioning a type parameter on `f` is rejected as soon as it is read.
        for open in [TypeExpr::Param(0), box_of(TypeExpr::Param(0))] {
            let mut bad = m.clone();
            bad.functions[0].type_exprs = vec![int_te(), open];
            assert_eq!(
                decode(&encode(&bad).unwrap()).unwrap_err(),
                DecodeError::OpenTableInNonGeneric
            );
        }
        // A hostile count with no entries behind it allocates nothing up front: the table grows only with the
        // entries actually read, each charged before it is stored, so the bytes that follow are read as entries
        // until one is malformed — a controlled decode error. The first byte that differs from the empty-table
        // encoding is the low byte of `f`'s little-endian table count.
        let at = (0..base.len()).find(|&i| base[i] != bytes[i]).unwrap();
        assert_eq!(&base[at..at + 4], &[0, 0, 0, 0]);
        let mut hostile = base.clone();
        hostile[at..at + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(matches!(
            decode(&hostile).unwrap_err(),
            DecodeError::UnknownTypeExprTag { .. }
        ));
    }

    #[test]
    fn max_params_bounds_the_signature_arity_exactly() {
        // A function with three parameters: `max_params` = 3 decodes, 2 is the controlled load limit,
        // raised before any parameter type is read.
        let mut m = BytecodeModule::new();
        let mut f = FunctionChunk::new("f", 3);
        f.params_ty = vec![int_te(), int_te(), int_te()];
        f.num_registers = 3;
        f.code = vec![Instr::Return { src: None }];
        m.functions.push(f);
        let bytes = encode(&m).unwrap();
        let ok = decode_with(&bytes, |l| l.max_params = 3).unwrap();
        assert_eq!(encode(&ok).unwrap(), bytes);
        assert_eq!(
            decode_with(&bytes, |l| l.max_params = 2).unwrap_err(),
            DecodeError::LimitExceeded {
                what: "parameter count"
            }
        );
        // The check precedes the parameter types: the same header with no parameter bytes at all is
        // still the limit error, not end of input.
        let mut w = Writer::default();
        w.out.extend_from_slice(&MAGIC);
        w.u16(BYTECODE_FORMAT_VERSION);
        w.u32(0); // n_consts
        w.u32(0); // n_typedefs
        w.u32(0); // n_closed (v5)
        w.u32(0); // native imports (v13)
        w.u32(0); // handle imports (v13)
        w.u32(1); // n_funcs
        w.bytes(b"f", "test").unwrap(); // name
        w.u16(3); // arity
        assert_eq!(
            decode_with(&w.out, |l| l.max_params = 2).unwrap_err(),
            DecodeError::LimitExceeded {
                what: "parameter count"
            }
        );
    }

    #[test]
    fn total_string_bytes_is_an_exact_aggregate_budget() {
        // Every name and string constant is charged to `max_total_string_bytes`. Hand-counted: the
        // record name "Rec" (3) + field names "ab" (2) and "c" (1) + the enum name "E" (1) + variant
        // "Vv" (2) + the string constant "hello" (5) + the function name "main" (4) = 18 bytes, none
        // longer than 5, so the aggregate (not the per-string limit) decides.
        let mut m = BytecodeModule::new();
        m.type_defs = vec![
            TypeDef::Record {
                name: "Rec".into(),
                params: vec![],
                fields: vec![("ab".into(), int_te()), ("c".into(), int_te())],
                visibility: crate::FieldVisibility::ALL_PUBLIC,
            },
            TypeDef::Enum {
                name: "E".into(),
                params: vec![],
                variants: vec![EnumVariant {
                    name: "Vv".into(),
                    payloads: vec![],
                }],
                intrinsic: None,
            },
        ];
        m.closed = (vec![
            InstanceEntry {
                base: 0,
                args: vec![],
            },
            InstanceEntry {
                base: 1,
                args: vec![],
            },
        ])
        .into_iter()
        .map(crate::ClosedEntry::from)
        .collect::<Vec<_>>();
        m.consts.intern(Const::Str("hello".into()));
        let mut f = FunctionChunk::new("main", 0);
        f.code = vec![Instr::Return { src: None }];
        m.functions.push(f);
        let bytes = encode(&m).unwrap();
        let ok = decode_with(&bytes, |l| {
            l.max_total_string_bytes = 18;
            l.max_string_len = 5;
        })
        .unwrap();
        assert_eq!(encode(&ok).unwrap(), bytes);
        assert_eq!(
            decode_with(&bytes, |l| {
                l.max_total_string_bytes = 17;
                l.max_string_len = 5;
            })
            .unwrap_err(),
            DecodeError::LimitExceeded {
                what: "total string bytes"
            }
        );
        assert_eq!(
            decode_with(&bytes, |l| l.max_string_len = 4).unwrap_err(),
            DecodeError::LimitExceeded {
                what: "string length"
            }
        );
    }

    #[test]
    fn composite_shape_limits_are_exact() {
        // A record with 2 fields and an enum with 2 variants, the second carrying 2 payloads: each
        // configured limit decodes at the exact count and is the controlled error one below it.
        let mut m = BytecodeModule::new();
        m.type_defs = vec![
            TypeDef::Record {
                name: "R".into(),
                params: vec![],
                fields: vec![("a".into(), int_te()), ("b".into(), int_te())],
                visibility: crate::FieldVisibility::ALL_PUBLIC,
            },
            TypeDef::Enum {
                name: "E".into(),
                params: vec![],
                variants: vec![
                    EnumVariant {
                        name: "A".into(),
                        payloads: vec![],
                    },
                    EnumVariant {
                        name: "B".into(),
                        payloads: vec![int_te(), int_te()],
                    },
                ],
                intrinsic: None,
            },
        ];
        m.closed = (vec![
            InstanceEntry {
                base: 0,
                args: vec![],
            },
            InstanceEntry {
                base: 1,
                args: vec![],
            },
        ])
        .into_iter()
        .map(crate::ClosedEntry::from)
        .collect::<Vec<_>>();
        let mut f = FunctionChunk::new("main", 0);
        f.code = vec![Instr::Return { src: None }];
        m.functions.push(f);
        let bytes = encode(&m).unwrap();
        type SetLimit = fn(&mut DecodeLimits, u16);
        let cases: [(SetLimit, &str); 3] = [
            (|l, n| l.max_record_fields = n, "record field count"),
            (|l, n| l.max_enum_variants = n, "enum variant count"),
            (|l, n| l.max_variant_payloads = n, "enum payload count"),
        ];
        for (set, what) in cases {
            let ok = decode_with(&bytes, |l| set(l, 2)).unwrap();
            assert_eq!(encode(&ok).unwrap(), bytes, "{what}");
            assert_eq!(
                decode_with(&bytes, |l| set(l, 1)).unwrap_err(),
                DecodeError::LimitExceeded { what },
                "{what}"
            );
        }
    }

    /// One non-generic record `R` (definition 0) and one generic `Box<T>` (definition 1), with the given
    /// instance table and a trivial `main`.
    fn l3_mixed_module(instances: Vec<InstanceEntry>) -> BytecodeModule {
        let mut m = BytecodeModule::new();
        m.type_defs = vec![
            TypeDef::Record {
                name: "R".into(),
                params: vec![],
                fields: vec![],
                visibility: crate::FieldVisibility::ALL_PUBLIC,
            },
            TypeDef::Record {
                name: "Box".into(),
                params: vec![CapabilityBits::empty()],
                fields: vec![("v".into(), TypeExpr::Param(0))],
                visibility: crate::FieldVisibility::ALL_PUBLIC,
            },
        ];
        m.closed = (instances)
            .into_iter()
            .map(crate::ClosedEntry::from)
            .collect::<Vec<_>>();
        let mut f = FunctionChunk::new("main", 0);
        f.code = vec![Instr::Return { src: None }];
        m.functions.push(f);
        m
    }

    fn trivial(base: u32) -> InstanceEntry {
        InstanceEntry { base, args: vec![] }
    }

    #[test]
    fn l3_counts_applications_of_generic_definitions_only() {
        // `App(R, [])` is the trivial entry of a non-generic definition; `Box<R>` and `Box<Int>` apply the
        // generic `Box`. With L3 = 2 the table of three entries decodes (two counted); L3 = 1 rejects it.
        let table = vec![
            trivial(0),
            InstanceEntry {
                base: 1,
                args: vec![ClosedArg::Ref(0)],
            },
            InstanceEntry {
                base: 1,
                args: vec![ClosedArg::Prim(PrimTy::Int)],
            },
        ];
        let bytes = encode(&l3_mixed_module(table)).unwrap();
        let ok = decode_with(&bytes, |l| l.max_distinct_instantiations = 2).unwrap();
        assert_eq!(encode(&ok).unwrap(), bytes);
        assert_eq!(
            decode_with(&bytes, |l| l.max_distinct_instantiations = 1).unwrap_err(),
            DecodeError::InstantiationBudget
        );
        // Only trivial entries: L3 = 0 still decodes.
        let only_trivial = encode(&l3_mixed_module(vec![trivial(0)])).unwrap();
        assert!(decode_with(&only_trivial, |l| l.max_distinct_instantiations = 0).is_ok());
    }

    #[test]
    fn l3_counts_malformed_entries_fail_closed() {
        // Arguments on a non-generic base, an argument-less generic base and an out-of-range base are not
        // trivial entries: each consumes L3 at decode. With L3 = 1 the first two decode (the verifier
        // rejects their arity) and the third fails the decoder's own base-range check.
        let cases = [
            (
                InstanceEntry {
                    base: 0,
                    args: vec![ClosedArg::Prim(PrimTy::Int)],
                },
                None,
            ),
            (trivial(1), None),
            (
                trivial(7),
                Some(DecodeError::IndexOutOfRange {
                    what: "instance base",
                }),
            ),
        ];
        for (e, at_one) in cases {
            let bytes = encode(&l3_mixed_module(vec![e.clone()])).unwrap();
            assert_eq!(
                decode_with(&bytes, |l| l.max_distinct_instantiations = 0).unwrap_err(),
                DecodeError::InstantiationBudget,
                "{e:?}"
            );
            assert_eq!(
                decode_with(&bytes, |l| l.max_distinct_instantiations = 1).err(),
                at_one,
                "{e:?}"
            );
        }
    }

    #[test]
    fn instance_table_header_is_bounded_before_any_entry_is_read() {
        // v5: every closed entry's header charges at least 3 L10 bytes, so the declared closed-table count is
        // checked against the **remaining** L10 budget / 3 before any entry is read. The definitions before the
        // table charge 3 bytes (the `Box` slot `T`, a `Param`). With L10 = 3 + 3·2 = 9, a declared count of 2
        // passes the header (then the missing bytes are end of input), 3 is the budget error. L5 does not bound
        // the count (serialized instances charge no L5 node). (L3 still counts applications of generic
        // definitions entry by entry; see the L3 tests.)
        let a = encode(&l3_mixed_module(vec![])).unwrap();
        let b = encode(&l3_mixed_module(vec![trivial(0)])).unwrap();
        let at = a.iter().zip(&b).position(|(x, y)| x != y).unwrap();
        assert_eq!(&a[at..at + 4], &0u32.to_le_bytes());
        let header_only = |n: u32| {
            let mut v = a[..at].to_vec();
            v.extend_from_slice(&n.to_le_bytes());
            v
        };
        // The 3 bytes charged before the table: 2 is a budget error before the table, 3 reaches it.
        assert_eq!(
            decode_with(&header_only(0), |l| l.max_generic_metadata_bytes = 2).unwrap_err(),
            DecodeError::MetadataBudget
        );
        assert_eq!(
            decode_with(&header_only(0), |l| l.max_generic_metadata_bytes = 3).unwrap_err(),
            DecodeError::UnexpectedEof
        );
        assert_eq!(
            decode_with(&header_only(2), |l| l.max_generic_metadata_bytes = 9).unwrap_err(),
            DecodeError::UnexpectedEof
        );
        assert_eq!(
            decode_with(&header_only(3), |l| l.max_generic_metadata_bytes = 9).unwrap_err(),
            DecodeError::MetadataBudget
        );
        assert_eq!(
            decode_with(&header_only(3), |l| l.max_type_expr_nodes = 1).unwrap_err(),
            DecodeError::UnexpectedEof,
            "L5 does not bound the declared count"
        );
        // A budget above the supported ceiling is a configuration error before any input is read; at the ceiling,
        // the largest declared count is charged (without overflow) before any entry is read, and does not fit.
        assert!(matches!(
            decode_with(&header_only(u32::MAX), |l| l.max_generic_metadata_bytes =
                u64::MAX)
            .unwrap_err(),
            DecodeError::UnsupportedLimit {
                what: "max_generic_metadata_bytes",
                ..
            }
        ));
        assert_eq!(
            decode_with(&header_only(u32::MAX), |l| l.max_generic_metadata_bytes =
                crate::MAX_SUPPORTED_GENERIC_METADATA_BYTES)
            .unwrap_err(),
            DecodeError::MetadataBudget,
            "the remaining-budget bound does not overflow"
        );
        assert_eq!(
            decode(&header_only(u32::MAX)).unwrap_err(),
            DecodeError::MetadataBudget,
            "a huge declared count is rejected before any entry is read"
        );
    }

    #[test]
    fn unsupported_depth_configuration_is_rejected_before_any_input() {
        // The supported maximum configured L4 is accepted; one above it, and u32::MAX, are rejected as a
        // configuration error before the input is looked at (empty input would otherwise be end of
        // input), never clamped.
        let max = crate::MAX_SUPPORTED_INSTANTIATION_DEPTH;
        let bytes = encode(&generic_module(vec![box_int()], CapabilityBits::EQUATABLE)).unwrap();
        assert!(decode_with(&bytes, |l| l.max_instantiation_depth = max).is_ok());
        assert_eq!(
            decode_with(&[], |l| l.max_instantiation_depth = max).unwrap_err(),
            DecodeError::UnexpectedEof
        );
        for configured in [max + 1, u32::MAX] {
            for input in [&bytes[..], &[][..]] {
                assert_eq!(
                    decode_with(input, |l| l.max_instantiation_depth = configured).unwrap_err(),
                    DecodeError::UnsupportedLimit {
                        what: "max_instantiation_depth",
                        configured: u64::from(configured),
                        supported_max: u64::from(max),
                    }
                );
            }
        }
        assert_eq!(DecodeLimits::default().max_instantiation_depth, 32);
    }

    #[test]
    fn supported_depth_ceiling_is_the_ratified_value() {
        // The boundary tests derive from the constant; this pins the ratified value itself.
        assert_eq!(crate::MAX_SUPPORTED_INSTANTIATION_DEPTH, 256);
    }

    #[test]
    fn instance_table_depth_is_bounded_at_decode_exactly() {
        // A serialized chain `Box<Int>`, `Box<Box<Int>>`, … built through instance references: the entry
        // at position i has depth i + 1. With the default L4 (32), 32 entries decode and 33 are
        // InstantiationTooDeep; with a configured L4 of 5, 5 entries decode and 6 do not.
        let chain = |n: u32| {
            let mut m = BytecodeModule::new();
            m.type_defs = vec![TypeDef::Record {
                name: "Box".into(),
                params: vec![CapabilityBits::empty()],
                fields: vec![("v".into(), TypeExpr::Param(0))],
                visibility: crate::FieldVisibility::ALL_PUBLIC,
            }];
            m.closed = ((0..n)
                .map(|i| InstanceEntry {
                    base: 0,
                    args: vec![if i == 0 {
                        ClosedArg::Prim(PrimTy::Int)
                    } else {
                        ClosedArg::Ref(i - 1)
                    }],
                })
                .collect::<Vec<InstanceEntry>>())
            .into_iter()
            .map(crate::ClosedEntry::from)
            .collect::<Vec<_>>();
            let mut f = FunctionChunk::new("main", 0);
            f.code = vec![Instr::Return { src: None }];
            m.functions.push(f);
            encode(&m).unwrap()
        };
        assert!(decode(&chain(32)).is_ok());
        assert_eq!(
            decode(&chain(33)).unwrap_err(),
            DecodeError::InstantiationTooDeep
        );
        assert!(decode_with(&chain(5), |l| l.max_instantiation_depth = 5).is_ok());
        assert_eq!(
            decode_with(&chain(6), |l| l.max_instantiation_depth = 5).unwrap_err(),
            DecodeError::InstantiationTooDeep
        );
    }
}
