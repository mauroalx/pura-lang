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
    BytecodeModule, CmpOp, Const, ConstPool, EnumVariant, FloatBits, FuncIdx, FunctionChunk, Instr,
    NativeIdx, NumBinOp, Reg, TypeDef, TypeTag, BYTECODE_FORMAT_VERSION, MAGIC,
};

// ---- Errors ----------------------------------------------------------------------------

/// The largest value any count or length field can hold in the binary format: a `u32`. This is a
/// **format representability limit** (the first of four distinct limit layers — see
/// `docs/internals/bytecode-encoding.md`), not a decoder/verifier/VM admission limit.
pub const MAX_FORMAT_FIELD: u64 = u32::MAX as u64;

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
    /// An unknown instruction opcode byte.
    BadOpcode(u8),
    /// An out-of-range tag for a small enum (named by `what`).
    BadTag { what: &'static str, value: u8 },
    /// A composite type-definition `kind` byte was neither `0` (record) nor `1` (enum).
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
    /// Maximum instructions per function.
    pub max_code_len: u32,
    /// Maximum length of a single string (name or string constant).
    pub max_string_len: u32,
    /// Maximum aggregate string bytes across the whole module.
    pub max_total_string_bytes: u64,
    /// Maximum parameter count per function signature (v2). Bounded by the `arity` width (`u16`) and
    /// checked before the parameter-tag loop. The tag vector is **not** pre-allocated to this count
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
}

impl Default for DecodeLimits {
    fn default() -> Self {
        // Provisional values evaluated from the CTO's proposal (homologation preparation); generous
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
            DecodeError::BadOpcode(op) => write!(f, "unknown opcode {op}"),
            DecodeError::BadTag { what, value } => write!(f, "invalid {what} tag {value}"),
            DecodeError::BadTypeDefKind { kind } => {
                write!(f, "invalid type-definition kind byte {kind}")
            }
            DecodeError::BadUtf8 => write!(f, "invalid UTF-8 in a string constant"),
            DecodeError::IndexOutOfRange { what } => write!(f, "{what} index out of range"),
            DecodeError::TrailingBytes => write!(f, "trailing bytes after the module"),
            DecodeError::LimitExceeded { what } => write!(f, "decoder load limit exceeded: {what}"),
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
/// **Representability (VP9).** The format caps each count and length at [`MAX_FORMAT_FIELD`]. The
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
    // Type-definition section (v3; BYTECODE_V3_CONTRACT.md §3). Placed after the constant pool and
    // before the function table so signatures referencing composites resolve in one forward pass.
    w.u32(field_u32(module.type_defs.len(), "type-definition count")?);
    for t in &module.type_defs {
        enc_type_def(&mut w, t)?;
    }
    // Functions.
    w.u32(field_u32(module.functions.len(), "function-table count")?);
    for f in &module.functions {
        enc_function(&mut w, f)?;
    }
    Ok(w.out)
}

/// Encode a serialized [`TypeTag`] (v3 §4): the discriminant byte, plus a trailing `u32` type-def
/// index for the composite tag (`0x05`). Primitive tags are a single byte.
fn enc_type_tag(w: &mut Writer, t: TypeTag) {
    w.u8(t.to_byte());
    if let TypeTag::Composite(idx) = t {
        w.u32(idx);
    }
}

/// Encode one composite type definition (v3 §3). `kind` byte: `0` record, `1` enum.
fn enc_type_def(w: &mut Writer, t: &TypeDef) -> Result<(), EncodeError> {
    match t {
        TypeDef::Record { name, fields } => {
            w.u8(0);
            w.bytes(name.as_bytes(), "type-definition name length")?;
            w.u16(field_u16(fields.len(), "record field count")?);
            for (fname, fty) in fields {
                w.bytes(fname.as_bytes(), "record field-name length")?;
                enc_type_tag(w, *fty);
            }
        }
        TypeDef::Enum { name, variants } => {
            w.u8(1);
            w.bytes(name.as_bytes(), "type-definition name length")?;
            w.u16(field_u16(variants.len(), "enum variant count")?);
            for v in variants {
                w.bytes(v.name.as_bytes(), "enum variant-name length")?;
                w.u16(field_u16(v.payloads.len(), "enum payload count")?);
                for p in &v.payloads {
                    enc_type_tag(w, *p);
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
    // v2 signature block (ADR-0025): parameter count + parameter tags + return tag, placed after
    // `num_registers` and before `code`.
    w.u16(field_u16(f.params.len(), "parameter count")?);
    for p in &f.params {
        enc_type_tag(w, *p);
    }
    enc_type_tag(w, f.ret);
    w.u32(field_u32(f.code.len(), "code length")?);
    for i in &f.code {
        enc_instr(w, i)?;
    }
    Ok(())
}

fn enc_instr(w: &mut Writer, i: &Instr) -> Result<(), EncodeError> {
    // Variants carrying non-`Copy` operands (register/arm vectors) are encoded by reference first.
    match i {
        Instr::NewRecord {
            dst,
            typedef,
            field_regs,
        } => {
            w.u8(op::NEW_RECORD);
            w.reg(*dst);
            w.u32(*typedef);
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
            typedef,
            variant,
            arg_regs,
        } => {
            w.u8(op::NEW_ENUM);
            w.reg(*dst);
            w.u32(*typedef);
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
        Instr::Call {
            func,
            base,
            argc,
            dst,
        } => {
            w.u8(op::CALL);
            w.u32(func.0);
            w.reg(base);
            w.u16(argc);
            w.reg(dst);
        }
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
        // Handled by reference at the top of the function (non-Copy operands).
        Instr::NewRecord { .. } | Instr::NewEnum { .. } | Instr::MatchDispatch { .. } => {
            unreachable!("vec-carrying composite instrs are encoded by reference above")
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

    // Type-definition section (v3). Read before the function table (signatures may reference it).
    let n_type_defs = r.u32()?;
    if n_type_defs > limits.max_type_defs {
        return Err(DecodeError::LimitExceeded {
            what: "type-definition count",
        });
    }
    let mut type_defs = Vec::new();
    for _ in 0..n_type_defs {
        type_defs.push(dec_type_def(&mut r, limits, &mut total_str)?);
    }

    let n_funcs = r.u32()?;
    if n_funcs > limits.max_functions {
        return Err(DecodeError::LimitExceeded {
            what: "function count",
        });
    }
    let mut functions = Vec::new();
    for _ in 0..n_funcs {
        functions.push(dec_function(&mut r, limits, &mut total_str)?);
    }

    if !r.at_end() {
        return Err(DecodeError::TrailingBytes);
    }

    let module = BytecodeModule {
        format_version,
        consts,
        type_defs,
        functions,
    };
    check_well_formed(&module)?;
    Ok(module)
}

/// Decode one composite type definition (v3 §3). Rejects an unknown `kind` byte and an unknown
/// (reserved/composite) `TypeTag` byte — the latter until composite field types land in a later step.
/// Counts are checked against the limits **before** the entry loops; the vectors grow with real input
/// bytes (BC-04), so a declared count cannot force an allocation larger than the input.
/// Decode a serialized [`TypeTag`] (v3 §4): a primitive byte, or `0x05` + a `u32` type-def index for
/// a composite. Unknown bytes are a controlled `BadTag`.
fn dec_type_tag(r: &mut Reader) -> Result<TypeTag, DecodeError> {
    let b = r.u8()?;
    match b {
        5 => Ok(TypeTag::Composite(r.u32()?)),
        _ => TypeTag::from_byte(b).ok_or(DecodeError::BadTag {
            what: "type",
            value: b,
        }),
    }
}

fn dec_type_def(
    r: &mut Reader,
    limits: &DecodeLimits,
    total: &mut u64,
) -> Result<TypeDef, DecodeError> {
    let kind = r.u8()?;
    match kind {
        0 => {
            let name = dec_string_limited(r, limits, total)?;
            let n_fields = r.u16()?;
            if n_fields > limits.max_record_fields {
                return Err(DecodeError::LimitExceeded {
                    what: "record field count",
                });
            }
            let mut fields = Vec::new();
            for _ in 0..n_fields {
                let fname = dec_string_limited(r, limits, total)?;
                let fty = dec_type_tag(r)?;
                fields.push((fname, fty));
            }
            Ok(TypeDef::Record { name, fields })
        }
        1 => {
            let name = dec_string_limited(r, limits, total)?;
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
                    payloads.push(dec_type_tag(r)?);
                }
                variants.push(EnumVariant {
                    name: vname,
                    payloads,
                });
            }
            Ok(TypeDef::Enum { name, variants })
        }
        other => Err(DecodeError::BadTypeDefKind { kind: other }),
    }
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
) -> Result<FunctionChunk, DecodeError> {
    let name = dec_string_limited(r, limits, total)?;
    let arity = r.u16()?;
    let num_registers = r.u32()?;
    // v2 signature block (ADR-0025): parameter count, parameter tags, return tag.
    let n_params = r.u16()?;
    if n_params > limits.max_params {
        return Err(DecodeError::LimitExceeded {
            what: "parameter count",
        });
    }
    // BC-04/§12: do NOT pre-allocate `n_params` capacity. A declared count (up to `max_params`) across
    // up to `max_functions` functions would otherwise reserve memory far exceeding `max_input_len`
    // (an amplification attack) even though each tag must be a real input byte. Growing the vector as
    // bytes are actually read keeps the aggregate signature allocation bounded by the input length —
    // the same discipline the code vector already uses.
    let mut params = Vec::new();
    for _ in 0..n_params {
        params.push(dec_type_tag(r)?);
    }
    let ret = dec_type_tag(r)?;
    let n_code = r.u32()?;
    if n_code > limits.max_code_len {
        return Err(DecodeError::LimitExceeded {
            what: "code length",
        });
    }
    let n_code = n_code as usize;
    let mut code = Vec::new();
    for _ in 0..n_code {
        code.push(dec_instr(r)?);
    }
    Ok(FunctionChunk {
        name,
        arity,
        num_registers,
        params,
        ret,
        code,
    })
}

fn dec_instr(r: &mut Reader) -> Result<Instr, DecodeError> {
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
        // primitive eq ops, per the ratified amendment (R4 malformed-bytecode coverage).
        op::COMPOSITE_EQ => Instr::CompositeEq {
            ne: dec_bool(r.u8()?, "composite-eq ne flag")?,
            dst: r.reg()?,
            a: r.reg()?,
            b: r.reg()?,
        },
        op::JUMP => Instr::Jump {
            target: crate::CodeOffset(r.u32()?),
        },
        op::JUMP_IF_FALSE => Instr::JumpIfFalse {
            cond: r.reg()?,
            target: crate::CodeOffset(r.u32()?),
        },
        op::CALL => Instr::Call {
            func: FuncIdx(r.u32()?),
            base: r.reg()?,
            argc: r.u16()?,
            dst: r.reg()?,
        },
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
            let typedef = r.u32()?;
            let n = r.u16()?;
            // BC-04: grow with real input bytes; the u16 count self-bounds the allocation.
            let mut field_regs = Vec::new();
            for _ in 0..n {
                field_regs.push(r.reg()?);
            }
            Instr::NewRecord {
                dst,
                typedef,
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
            let typedef = r.u32()?;
            let variant = r.u16()?;
            let n = r.u16()?;
            let mut arg_regs = Vec::new();
            for _ in 0..n {
                arg_regs.push(r.reg()?);
            }
            Instr::NewEnum {
                dst,
                typedef,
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
    for f in &m.functions {
        let code_len = f.code.len();
        for i in &f.code {
            // `MatchDispatch` carries a non-`Copy` arm vector, so its targets are checked by reference.
            if let Instr::MatchDispatch { arms, default, .. } = i {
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
                continue;
            }
            match *i {
                Instr::LoadConst { k, .. } if !crate::const_in_range(k, n_consts) => {
                    return Err(DecodeError::IndexOutOfRange { what: "constant" });
                }
                Instr::Jump { target } if !crate::offset_in_range(target, code_len) => {
                    return Err(DecodeError::IndexOutOfRange {
                        what: "jump target",
                    });
                }
                Instr::JumpIfFalse { target, .. } if !crate::offset_in_range(target, code_len) => {
                    return Err(DecodeError::IndexOutOfRange {
                        what: "jump target",
                    });
                }
                Instr::Call { func, .. } if !crate::func_in_range(func, n_funcs) => {
                    return Err(DecodeError::IndexOutOfRange { what: "function" });
                }
                Instr::NewRecord { typedef, .. } | Instr::NewEnum { typedef, .. }
                    if (typedef as usize) >= n_type_defs =>
                {
                    return Err(DecodeError::IndexOutOfRange {
                        what: "type definition",
                    });
                }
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

    fn modules_eq(a: &BytecodeModule, b: &BytecodeModule) -> bool {
        a.format_version == b.format_version
            && a.consts.entries() == b.consts.entries()
            && a.functions.len() == b.functions.len()
            && a.functions.iter().zip(&b.functions).all(|(x, y)| {
                x.name == y.name
                    && x.arity == y.arity
                    && x.num_registers == y.num_registers
                    && x.params == y.params
                    && x.ret == y.ret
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

    #[test]
    fn composite_eq_round_trips_both_flags() {
        for ne in [false, true] {
            let mut m = BytecodeModule::new();
            let mut f = FunctionChunk::new("f", 0);
            f.num_registers = 3;
            f.ret = TypeTag::Bool;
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
        // The `ne` flag must be exactly 0 or 1 (R4 malformed-bytecode coverage): any other byte is a
        // controlled BadTag, never a lenient "nonzero = true".
        let mut m = BytecodeModule::new();
        let mut f = FunctionChunk::new("f", 0);
        f.num_registers = 3;
        f.ret = TypeTag::Bool;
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
        // Truncated instruction bytes (R4): dropping operand bytes after the opcode yields a controlled
        // UnexpectedEof, never a panic.
        let mut m = BytecodeModule::new();
        let mut f = FunctionChunk::new("f", 0);
        f.num_registers = 3;
        f.ret = TypeTag::Bool;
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
            },
            Instr::Return { src: None },
        ];
        m.functions.push(f);
        assert_eq!(
            decode(&enc(&m)).unwrap_err(),
            DecodeError::IndexOutOfRange { what: "function" }
        );
    }

    // ---- VP9: encoder representability (pure validation, no giant allocation) ----------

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

    // ---- VP10: independent binary-format fixtures (bytes authored by hand) -------------
    //
    // These expected byte vectors are written by hand from the format spec (format version 2;
    // ADR-0025), *not* produced by the encoder under test. Each fixture is checked **both** ways: the
    // encoder must emit exactly these bytes, and the decoder must accept exactly these bytes and
    // rebuild the model. This pins magic, version, endianness, const tags, opcode identity, operand
    // order and width, length/count fields, the per-function signature block (v2), and the
    // Float/Bool/Unit/UTF-8 representations. (Historical v1 bytes are documented in ADR-0025.)

    #[test]
    fn fixture_empty_module_exact_bytes() {
        // MAGIC + version(3) + n_consts(0) + n_typedefs(0) + n_funcs(0). No functions ⇒ no signature block.
        let expected: &[u8] = &[
            0x50, 0x55, 0x52, 0x62, // "PURb"
            0x03, 0x00, // format version = 3 (u16 LE)
            0x00, 0x00, 0x00, 0x00, // n_consts = 0
            0x00, 0x00, 0x00, 0x00, // n_typedefs = 0 (v3)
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
        let expected: &[u8] = &[
            // header
            0x50, 0x55, 0x52, 0x62, // MAGIC
            0x03, 0x00, // version 3 (Alpha Batch 02)
            // constant pool: count = 5
            0x05, 0x00, 0x00, 0x00, // const0 Int(1): tag 0 + i64 LE
            0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            // const1 Float(-0.0): tag 1 + u64 LE of 0x8000_0000_0000_0000
            0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80,
            // const2 Str("Oi"): tag 2 + len(2) + 'O','i'
            0x02, 0x02, 0x00, 0x00, 0x00, 0x4F, 0x69, // const3 Bool(true): tag 3 + 1
            0x03, 0x01, // const4 Unit: tag 4
            0x04, // type-definition section (v3): count = 0
            0x00, 0x00, 0x00, 0x00, // n_typedefs = 0
            // function table: count = 1
            0x01, 0x00, 0x00, 0x00, // fn name "f": len(1) + 'f'
            0x01, 0x00, 0x00, 0x00, 0x66, // arity = 1 (u16 LE)
            0x01, 0x00, // num_registers = 3 (u32 LE)
            0x03, 0x00, 0x00, 0x00, // num_registers = 3 (u32 LE)
            0x01, 0x00, 0x02, 0x02, // v2 signature: n_params=1, param0=Int, ret=Int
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
        f.params = vec![TypeTag::Int];
        f.ret = TypeTag::Int;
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

    // ---- VP8 / VP11: extreme counts fail fast (bounded by input, no OOM / no hang) ------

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
        w.u32(0); // n_typedefs (v3)
        w.u32(u32::MAX); // n_funcs
        assert_eq!(
            decode(&w.out).unwrap_err(),
            DecodeError::LimitExceeded {
                what: "function count"
            }
        );
    }

    #[test]
    fn huge_declared_code_length_is_rejected_not_oom() {
        let mut w = Writer::default();
        w.out.extend_from_slice(&MAGIC);
        w.u16(BYTECODE_FORMAT_VERSION);
        w.u32(0); // n_consts
        w.u32(0); // n_typedefs (v3)
        w.u32(1); // n_funcs
        w.bytes(b"f", "test").unwrap(); // name
        w.u16(0); // arity
        w.u32(0); // num_registers
        w.u16(0); // v2 signature: n_params = 0
        w.u8(0); // v2 signature: ret tag = Unit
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
        // A function header declaring u16::MAX parameters but providing no parameter bytes must fail by
        // EOF — never by pre-allocating a parameter vector proportional to the declared count (BC-04).
        let mut w = Writer::default();
        w.out.extend_from_slice(&MAGIC);
        w.u16(BYTECODE_FORMAT_VERSION);
        w.u32(0); // n_consts
        w.u32(0); // n_typedefs (v3)
        w.u32(1); // n_funcs
        w.bytes(b"f", "test").unwrap(); // name
        w.u16(0); // arity
        w.u32(0); // num_registers
        w.u16(u16::MAX); // n_params: enormous, but no param bytes follow
        assert_eq!(decode(&w.out).unwrap_err(), DecodeError::UnexpectedEof);
    }

    #[test]
    fn param_count_over_limit_is_rejected() {
        // With a tightened `max_params`, a signature declaring more parameters is a controlled load
        // limit, independent of whether the bytes are present.
        let mut w = Writer::default();
        w.out.extend_from_slice(&MAGIC);
        w.u16(BYTECODE_FORMAT_VERSION);
        w.u32(0); // n_consts
        w.u32(0); // n_typedefs (v3)
        w.u32(1); // n_funcs
        w.bytes(b"f", "test").unwrap(); // name
        w.u16(0); // arity
        w.u32(0); // num_registers
        w.u16(4); // n_params = 4
        let limits = DecodeLimits {
            max_params: 2,
            ..DecodeLimits::default()
        };
        assert_eq!(
            decode_with_limits(&w.out, &limits).unwrap_err(),
            DecodeError::LimitExceeded {
                what: "parameter count"
            }
        );
    }

    #[test]
    fn v3_type_def_section_roundtrips() {
        // A module carrying a record and an enum type-def round-trips through encode→decode (v3 §3).
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "Point".to_string(),
            fields: vec![
                ("x".to_string(), TypeTag::Int),
                ("y".to_string(), TypeTag::Int),
            ],
        });
        // A record with a composite-typed field (exercises the 0x05 + u32 TypeTag form): Line { from: Point }.
        m.type_defs.push(TypeDef::Record {
            name: "Line".to_string(),
            fields: vec![("from".to_string(), TypeTag::Composite(0))],
        });
        m.type_defs.push(TypeDef::Enum {
            name: "Status".to_string(),
            variants: vec![
                EnumVariant {
                    name: "Off".to_string(),
                    payloads: vec![],
                },
                EnumVariant {
                    name: "On".to_string(),
                    payloads: vec![TypeTag::Bool, TypeTag::Str, TypeTag::Composite(0)],
                },
            ],
        });
        let bytes = enc(&m);
        let back = decode(&bytes).expect("v3 module with type-defs decodes");
        assert_eq!(back.format_version, 3);
        assert_eq!(back.type_defs, m.type_defs);
    }

    #[test]
    fn composite_opcodes_roundtrip() {
        // A module with a record def and an enum def, plus a function using all 7 composite opcodes,
        // round-trips through encode→decode (the code vector is preserved exactly).
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "P".to_string(),
            fields: vec![("x".to_string(), TypeTag::Int)],
        });
        m.type_defs.push(TypeDef::Enum {
            name: "E".to_string(),
            variants: vec![
                EnumVariant {
                    name: "A".to_string(),
                    payloads: vec![],
                },
                EnumVariant {
                    name: "B".to_string(),
                    payloads: vec![TypeTag::Int],
                },
            ],
        });
        let mut f = FunctionChunk::new("f", 0);
        f.num_registers = 4;
        f.code = vec![
            Instr::NewRecord {
                dst: Reg(0),
                typedef: 0,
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
                typedef: 1,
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
    fn v1_and_v2_are_rejected_only_v3_accepted() {
        // The active pipeline accepts only v3 (D-9): both v1 and v2 headers are UnsupportedVersion.
        for bad in [1u16, 2u16] {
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
                    expected: 3,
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

    // ---- VP11: deterministic single-byte mutations never panic -------------------------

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
}
