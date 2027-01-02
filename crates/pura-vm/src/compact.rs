//! Compact internal instruction stream for the simple-instruction loop.
//!
//! The decoded [`Instr`] is 64 bytes because a few rare variants carry lists inline; the instructions the hot loop
//! executes need at most 16 bytes at full operand width. Per run, every function's verified code is lowered once into
//! a flat stream of 16-byte [`CInstr`] with exactly one entry per pc (no added or removed slots; a superinstruction
//! only replaces the first entry of its sequence, see `fuse`): the simple instructions and the integrated-call
//! candidates are represented with all their operands at full width; every other
//! instruction is [`CInstr::General`], which hands it to the general dispatch, which reads the original [`Instr`] at
//! the same pc. Nothing is truncated: every operand keeps its original type.
//!
//! The stream is derived from verified data only, built before the first instruction, charged against
//! `Limits::max_decoded_bytes` before it is allocated (fallible allocation; a refusal leaves nothing behind), and freed
//! when the run ends. It coexists with the module's decoded `Instr` stream (the general dispatch still needs it): this
//! improves instruction density for the hot loop; it is not a memory reduction.

use pura_bytecode::{BytecodeModule, CmpOp, CodeOffset, ConstIdx, FuncIdx, Instr, NumBinOp, Reg};

use crate::{Limits, VmError};

/// One instruction of the compact stream (see the module documentation). 16 bytes, checked below.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CInstr {
    LoadConst {
        dst: Reg,
        k: ConstIdx,
    },
    /// `LoadConst` of an `Int` constant that fits 32 bits, specialized at load time (one instruction, the same pc): the
    /// value is in the instruction, so the handler has no runtime dispatch on the constant's kind. Same charge and effect
    /// as the `LoadConst` it replaces (an `Int` constant load cannot fail).
    LoadIntK {
        dst: u16,
        k: i32,
    },
    /// `LoadIntK` that begins a homogeneous region (marked at load time by [`mark_regions`]): this and at least
    /// [`REGION_MIN_RUN_K`]` - 1` following entries are `LoadIntK`-kind, so the whole run executes in the region.
    LoadIntKR {
        dst: u16,
        k: i32,
    },
    Move {
        dst: Reg,
        src: Reg,
    },
    /// The original `Move` at its pc, beginning a homogeneous region (marked at load time by [`mark_regions`]; it may
    /// replace a fused `Move2` whose first part it is): this and at least [`REGION_MIN_RUN_MOVE`]` - 1` following entries are
    /// `Move`-like.
    MoveR {
        dst: Reg,
        src: Reg,
        /// The number of consecutive entries from this one whose original instruction is a `Move` the
        /// verifier proved to read a concrete inline scalar (`Verified::scalar_move_proven`); 0 when unknown.
        proven: u16,
    },
    IntArith {
        op: NumBinOp,
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    /// Internal specialization of `IntArith { op: Add }` (same semantics, no operator sub-dispatch).
    IntAdd {
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    /// Specialized `IntArith { op: Sub }`.
    IntSub {
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    /// Specialized `IntCmp { op: Lt }`.
    IntLt {
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    /// Specialized `IntCmp { op: Le }`.
    IntLe {
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    FloatArith {
        op: NumBinOp,
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    /// `FloatArith` with the operator fixed at load time (`Add`, `Sub`, `Mul`): one dispatch, no operator switch.
    FloatAdd {
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    FloatSub {
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    FloatMul {
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    NegInt {
        dst: Reg,
        a: Reg,
    },
    NegFloat {
        dst: Reg,
        a: Reg,
    },
    Not {
        dst: Reg,
        a: Reg,
    },
    IntCmp {
        op: CmpOp,
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    FloatCmp {
        op: CmpOp,
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    BoolEq {
        ne: bool,
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    Jump {
        target: CodeOffset,
    },
    JumpIfFalse {
        cond: Reg,
        target: CodeOffset,
    },
    GetField {
        dst: Reg,
        src: Reg,
        field_idx: u16,
    },
    SetField {
        target: Reg,
        field_idx: u16,
        value: Reg,
    },
    /// A direct call without type arguments (an integrated-call candidate).
    Call {
        func: FuncIdx,
        base: Reg,
        argc: u16,
        dst: Reg,
    },
    /// Superinstruction with an immediate (fused at load time over the original
    /// instructions `pc` and `pc + 1`, which stay in the stream): `LoadConst kreg <- k` then `dst <- a OP kreg`
    /// (`op`: 0 Add, 1 Sub, 2 Lt, 3 Le). Same effects, charges and errors as the two instructions in order.
    IntOpK {
        op: u8,
        dst: u16,
        a: u16,
        kreg: u16,
        k: i32,
    },
    /// `LoadConst kreg <- k`, `dst <- a (< | <=) kreg`, `JumpIfFalse dst target` (three instructions; `le`: `<=`).
    IntCmpKJf {
        le: bool,
        dst: u16,
        a: u16,
        kreg: u16,
        k: i32,
        target: u32,
    },
    /// `dst <- a (< | <=) b`, `JumpIfFalse dst target` (two instructions).
    IntCmpJf {
        le: bool,
        dst: u16,
        a: u16,
        b: u16,
        target: u32,
    },
    /// `IntCmpKJf` / `IntCmpJf` for `>=` (`ge`) or `>` (else): the same parts, charges and pcs.
    IntCmpGeKJf {
        ge: bool,
        dst: u16,
        a: u16,
        kreg: u16,
        k: i32,
        target: u32,
    },
    IntCmpGeJf {
        ge: bool,
        dst: u16,
        a: u16,
        b: u16,
        target: u32,
    },
    /// `dst <- a OP b` (`FloatCmp`, `OP` one of `<`, `<=`, `>`, `>=`), `JumpIfFalse dst target` (two instructions; the
    /// same charges, reads, write and pcs as the parts).
    FloatCmpJf {
        op: CmpOp,
        dst: u16,
        a: u16,
        b: u16,
        target: u32,
    },
    /// Loop latch (fused at load time over the original instructions `pc` and `pc + 1`, which stay in the stream):
    /// `dst <- a + b` (`IntArith Add`) then `Jump target`. The add part runs as the `IntAdd` arm (charge, reads,
    /// overflow error at `pc`, write). The jump part follows in the same arm (in both instances of the
    /// simple loop; metered, with the `Jump`'s own charge at `pc + 1` first), then the backward-jump integrity check
    /// point at `pc + 1`. The switch window still dispatches the `Jump` entry at `pc + 1` through its own arm.
    IntAddJ {
        dst: u16,
        a: u16,
        b: u16,
        target: u32,
    },
    /// Two consecutive `Move`s (two instructions, in order).
    Move2 {
        d1: u16,
        s1: u16,
        d2: u16,
        s2: u16,
    },
    /// A direct call proven at load time to need no runtime boundary work (non-generic callee whose
    /// frame size is within the limit, argument count equal to its arity, argument types proven by verifier
    /// evidence; argument initialization proven by the verifier). Runs the lean call path.
    CallFast {
        func: FuncIdx,
        /// The callee's frame size (load-time copy: no table lookup per call).
        nregs: u32,
        base: u16,
        argc: u16,
        dst: u16,
        /// Whether the callee's non-argument registers may hold caller references at entry (load time: the call's
        /// residue range intersects the caller's reference-register set); `false`: the entry visits no residue.
        residues: bool,
    },
    /// A return of a non-generic function whose return type is proven by verifier evidence.
    ReturnFast {
        src: Option<Reg>,
        /// Whether the function's reference-register set is non-empty (load time); `false`: the return visits nothing.
        refs: bool,
    },
    CallIndirect {
        base: Reg,
        argc: u16,
        callee: Reg,
        /// Whether verification produced positive boundary evidence for this site (`Verified::boundary_proven`, read
        /// once at load time; `false` when lowered without evidence, which selects the fully checked path).
        proven: bool,
    },
    Return {
        src: Option<Reg>,
    },
    /// A `NewRecord` whose record type is named directly (`TypeRef::Instance`, resolved at load time) with at most four
    /// field registers, each below 2^16. The simple loop leaves at it (like `CallIndirect`) and the driver runs it through
    /// one out-of-line helper performing exactly the general path's steps (duplicate the fields in order, allocate,
    /// store), with the same charge, errors and failing pc, without the general dispatch's decode.
    NewRecK {
        dst: u16,
        n: u8,
        f: [u16; 4],
        ty: u32,
    },
    /// `m.get(k)` / `m.remove(k)` (`CallNativeT`, argument window `b, b + 1`, result in `b`) whose `Option` result only
    /// the immediately following tag test consumes — `Move s <- b`, `GetTag t <- s`, (when `flags & OPT_KCONST`)
    /// `LoadConst k <- 0 | 1`, `IntCmp Eq c <- t, k`, `JumpIfFalse c`, and, when `flags & OPT_PAYLOAD`,
    /// `GetPayload v <- s` (variant 1, slot 0) — with `b` and `s` proved dead after the sequence on both edges (see
    /// [`option_match_at`]). The driver runs the whole sequence out of line
    /// (`exec::opt_match`) with the same charges, checks, errors and failing pcs, and the `Option` object is admitted
    /// but never built. The original instructions at `pc + 1 ..` stay in the stream for any other path reaching them.
    OptMatch {
        b: u16,
        s: u16,
        t: u16,
        c: u16,
        k: u16,
        v: u16,
        flags: u8,
        /// The map's own register, read in place (the receiver's window copy was elided at load);
        /// `u16::MAX`: none, the map is read from `b` (the window copy), as before.
        m: u16,
    },
    /// Any other instruction: run by the general dispatch from the original [`Instr`] at the same pc.
    General,
    /// An extension-tier operation: the simple loop stops at it through one fixed arm, and the driver runs it through
    /// the out-of-line `ext::step`; the operation is identified by its `op` slot (the `label` carries its family and the
    /// contained-loop mark) and its operands are inline (the entry is its own fixed-size load-time descriptor). Produced
    /// only by `lower_fast` from verified code.
    Ext {
        label: ExtLabel,
        op: u8,
        x: u8,
        a: Reg,
        b: Reg,
        c: Reg,
    },
    /// A `LoadConst` of the `Unit` constant (decided at load time from the constant pool): writes `Unit`
    /// to `dst` (releasing what it held, as every write does). One instruction, one step.
    LoadUnit {
        dst: Reg,
    },
    /// `LoadConst s <- Unit` immediately followed by `Move d <- s` (the match statement's unit result): both
    /// instructions at their own pcs and steps, as two `LoadUnit`s; the `Move` stays in the stream at `pc + 1` for any
    /// other path reaching it (a jump there runs the original `Move`, whatever `s` then holds).
    LoadUnitMove {
        s: u16,
        d: u16,
    },
    /// The integer bit operation (format 13), with its own arm in the simple loop like `IntArith`: one step, both
    /// operands read as `Int` (the tag check stays: the verifier may delegate it at a join, `DynamicTypeCheck`), the
    /// semantics of `ops::int_bits`, a shift-count error at the instruction's pc, `dst` written only on success.
    IntBits {
        op: pura_bytecode::IntBitsOp,
        dst: Reg,
        a: Reg,
        b: Reg,
    },
}

/// Format 11 (`exec::map_match`) flag: the operation is `remove` (otherwise `get`).
pub(crate) const MM_REMOVE: u8 = 1;
/// Format 11 (`exec::map_match`) flag: the instruction has a destination (`dst`).
pub(crate) const MM_DST: u8 = 2;

/// The `exec::map_match` flags of an `Instr::MapMatch`: [`MM_REMOVE`], [`MM_DST`] and the value type at
/// [`OPT_WANT_SHIFT`] (as [`opt_want`]; the value type was checked by the decoder and the verifier).
pub(crate) fn map_match_flags(
    op: pura_bytecode::MapMatchOp,
    dst: Option<Reg>,
    val: pura_bytecode::PrimTy,
) -> Option<u8> {
    let want: u8 = match val {
        pura_bytecode::PrimTy::Int => 0,
        pura_bytecode::PrimTy::Float => 1,
        pura_bytecode::PrimTy::Bool => 2,
        pura_bytecode::PrimTy::Unit => 3,
        _ => return None,
    };
    let mut flags = want << OPT_WANT_SHIFT;
    if op == pura_bytecode::MapMatchOp::Remove {
        flags |= MM_REMOVE;
    }
    if dst.is_some() {
        flags |= MM_DST;
    }
    Some(flags)
}

/// The compact instruction size (verified on the real compiled type).
pub(crate) const CINSTR_BYTES: usize = 16;

#[cfg(test)]
thread_local! {
    /// Test-only switch: `false` disables every superinstruction fusion (the differential tests run each program
    /// with and without them).
    pub(crate) static FUSIONS_ON: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
}

#[cfg(test)]
thread_local! {
    /// Test-only switch: `false` disables the 5s `Unit` specialization alone (differential tests).
    pub(crate) static UNIT_FUSE: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
}

/// Whether the superinstruction fusions apply (always outside tests).
#[inline]
fn fusions_on() -> bool {
    #[cfg(test)]
    {
        FUSIONS_ON.with(std::cell::Cell::get)
    }
    #[cfg(not(test))]
    {
        true
    }
}

/// The shortest runs of same-kind entries that [`mark_regions`] marks as homogeneous regions (`LoadIntK`-kind; `Move`-like):
/// shorter runs execute at the main dispatch, where they cost less than entering a region. Chosen per kind at the
/// measured break-even of the run-length selection workloads (a `Move` region reads and classifies each source, so it
/// amortizes later than a constant load).
pub(crate) const REGION_MIN_RUN_K: usize = 4;
pub(crate) const REGION_MIN_RUN_MOVE: usize = 5;
const _: () = assert!(REGION_MIN_RUN_K >= 2 && REGION_MIN_RUN_MOVE >= 2);

/// `LoadIntK`-kind: executes as one `LoadIntK` at its pc (marked or not).
#[inline(always)]
pub(crate) fn load_int_like(i: &CInstr) -> Option<(u16, i32)> {
    match *i {
        CInstr::LoadIntK { dst, k } | CInstr::LoadIntKR { dst, k } => Some((dst, k)),
        _ => None,
    }
}

/// `Move`-like: the original `Move` at its pc, as `(dst, src)` — a `Move`, a marked `MoveR`, or a fused `Move2` (which
/// begins with the original `Move` at its pc; its second part is the entry at `pc + 1`).
#[inline(always)]
pub(crate) fn move_like(i: &CInstr) -> Option<(Reg, Reg)> {
    match *i {
        CInstr::Move { dst, src } | CInstr::MoveR { dst, src, .. } => Some((dst, src)),
        CInstr::Move2 { d1, s1, .. } => Some((Reg(u32::from(d1)), Reg(u32::from(s1)))),
        _ => None,
    }
}

/// Marks homogeneous regions in a function's compact stream, after fusion: every entry from which at least
/// [`REGION_MIN_RUN_K`] / [`REGION_MIN_RUN_MOVE`] consecutive same-kind entries start (itself included) becomes the marked form of the original
/// instruction at its pc (`LoadIntKR`, or `MoveR` — a `Move2` there is replaced by its first part, the `Move` at its
/// pc; the second part is still the entry at `pc + 1`). Interior entries of a long run are marked too, so a jump into
/// the run starts the region there. One backward pass, constant extra state, no allocation; every entry keeps its pc
/// and its original first instruction, so jump targets and per-instruction semantics are unchanged.
pub(crate) fn mark_regions(out: &mut [CInstr]) {
    let (mut kr, mut mr) = (0usize, 0usize);
    for e in out.iter_mut().rev() {
        kr = if load_int_like(e).is_some() {
            kr.saturating_add(1)
        } else {
            0
        };
        mr = if move_like(e).is_some() {
            mr.saturating_add(1)
        } else {
            0
        };
        if kr >= REGION_MIN_RUN_K {
            if let Some((dst, k)) = load_int_like(e) {
                *e = CInstr::LoadIntKR { dst, k };
            }
        } else if mr >= REGION_MIN_RUN_MOVE {
            if let Some((dst, src)) = move_like(e) {
                *e = CInstr::MoveR {
                    dst,
                    src,
                    proven: 0,
                };
            }
        }
    }
}
const _: () = assert!(std::mem::size_of::<CInstr>() == CINSTR_BYTES);

/// The label of an extension operation, one byte: its family (a label of the lowering, `0..=127`) and whether the
/// operation lies in a contained loop — a loop whose every instruction runs in the simple loop or is an extension
/// operation. The mark is set only by [`mark_contained_loops`]; it is advice on how execution continues after the
/// operation, and what the operation does does not depend on it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ExtLabel(u8);

impl ExtLabel {
    const CONTAINED: u8 = 0x80;

    /// The unmarked label of `family`; `None` for an id that does not fit beside the mark.
    pub(crate) const fn new(family: u8) -> Option<ExtLabel> {
        if family & Self::CONTAINED == 0 {
            Some(ExtLabel(family))
        } else {
            None
        }
    }

    /// Read by tests only: execution never depends on the family.
    #[cfg(test)]
    pub(crate) const fn family(self) -> u8 {
        self.0 & !Self::CONTAINED
    }

    pub(crate) const fn in_contained_loop(self) -> bool {
        self.0 & Self::CONTAINED != 0
    }

    /// Whether this is the (never marked) label of a self call ([`crate::ext::FAM_SELF`]).
    pub(crate) const fn is_self_call(self) -> bool {
        self.0 == crate::ext::FAM_SELF
    }

    fn mark(&mut self) {
        self.0 |= Self::CONTAINED;
    }
}

/// Whether the simple loop stops at `e` for something other than an extension operation: a call, a return or an
/// instruction of the general dispatch. Exhaustive on purpose (no wildcard): a new entry does not compile until it is
/// classified here.
pub(crate) fn leaves_simple_loop(e: &CInstr) -> bool {
    match e {
        CInstr::Call { .. }
        | CInstr::CallFast { .. }
        | CInstr::ReturnFast { .. }
        | CInstr::CallIndirect { .. }
        | CInstr::Return { .. }
        | CInstr::General => true,
        // OMS: a fused `Option` match is a leaf of the frame (a map lookup or removal and the tag test of its
        // result); the extension stretch runs it, so it does not end a contained loop.
        CInstr::OptMatch { .. } => false,
        CInstr::NewRecK { .. }
        | CInstr::LoadConst { .. }
        | CInstr::LoadUnit { .. }
        | CInstr::LoadUnitMove { .. }
        | CInstr::LoadIntK { .. }
        | CInstr::LoadIntKR { .. }
        | CInstr::Move { .. }
        | CInstr::MoveR { .. }
        | CInstr::IntArith { .. }
        | CInstr::IntBits { .. }
        | CInstr::IntAdd { .. }
        | CInstr::IntSub { .. }
        | CInstr::IntLt { .. }
        | CInstr::IntLe { .. }
        | CInstr::FloatArith { .. }
        | CInstr::FloatAdd { .. }
        | CInstr::FloatSub { .. }
        | CInstr::FloatMul { .. }
        | CInstr::NegInt { .. }
        | CInstr::NegFloat { .. }
        | CInstr::Not { .. }
        | CInstr::IntCmp { .. }
        | CInstr::FloatCmp { .. }
        | CInstr::BoolEq { .. }
        | CInstr::Jump { .. }
        | CInstr::JumpIfFalse { .. }
        | CInstr::GetField { .. }
        | CInstr::SetField { .. }
        | CInstr::IntOpK { .. }
        | CInstr::IntCmpKJf { .. }
        | CInstr::IntCmpJf { .. }
        | CInstr::IntCmpGeKJf { .. }
        | CInstr::IntCmpGeJf { .. }
        | CInstr::FloatCmpJf { .. }
        | CInstr::IntAddJ { .. }
        | CInstr::Move2 { .. } => false,
        // A self call lowered as an extension entry is a call: it leaves the simple loop.
        CInstr::Ext { label, .. } => label.is_self_call(),
    }
}

/// The target of the jump an entry may take (a fused compare-and-jump included).
fn jump_target(e: &CInstr) -> Option<u32> {
    match *e {
        CInstr::Jump { target } | CInstr::JumpIfFalse { target, .. } => Some(target.0),
        CInstr::IntCmpKJf { target, .. }
        | CInstr::IntCmpJf { target, .. }
        | CInstr::IntCmpGeKJf { target, .. }
        | CInstr::IntCmpGeJf { target, .. }
        | CInstr::FloatCmpJf { target, .. }
        | CInstr::IntAddJ { target, .. } => Some(target),
        // Format 11: the `none` edge of a compiled map match (an extension entry, `ext::map_match_target`).
        CInstr::Ext { .. } => crate::ext::map_match_target(e),
        _ => None,
    }
}

/// Which extension operations [`mark_contained_loops`] marks (test seam: the two extremes run every program through
/// one continuation only, so the differential tests compare them).
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Marking {
    /// The production rule.
    Loops,
    /// No operation is marked.
    Never,
    /// Every operation is marked.
    Always,
}

#[cfg(test)]
thread_local! {
    pub(crate) static MARKING: std::cell::Cell<Marking> = const { std::cell::Cell::new(Marking::Loops) };
}

/// Marks, in one function's compact stream, the extension operations of contained loops: an entry is marked when it
/// lies in the range `[target, pc]` of a backward jump at `pc` and no entry of that range leaves the simple loop for
/// a call, a return or the general dispatch (ranges may nest and overlap; the union is marked). Such a loop runs
/// without returning to the driver, so its extension operations continue in the out-of-line stretch; every other
/// extension operation runs alone. Two linear passes and one temporary `u32` per entry, only for a function that has
/// an extension operation; every entry keeps its pc and its operation.
///
/// `room` is the number of decoded bytes the run may still use. The temporary (4 bytes per entry, released on
/// return) is taken only if it fits in `room` and the host grants it; otherwise nothing is marked. That is not an
/// error: an unmarked operation runs alone with the same result, so the temporary never raises the run's peak
/// decoded memory above its limit and never changes which programs are admitted.
///
/// Returns whether the pass ran (`false`: the temporary did not fit or was refused, and nothing is marked).
pub(crate) fn mark_contained_loops(out: &mut [CInstr], room: u64) -> bool {
    let mark = |e: &mut CInstr| {
        // A self call is never marked (it is not an operation of the stretch).
        if let CInstr::Ext { label, .. } = e {
            if !label.is_self_call() {
                label.mark();
            }
        }
    };
    #[cfg(test)]
    match MARKING.with(std::cell::Cell::get) {
        Marking::Loops => {}
        Marking::Never => return true,
        Marking::Always => {
            out.iter_mut().for_each(mark);
            return true;
        }
    }
    if !out
        .iter()
        .any(|e| matches!(e, CInstr::Ext { .. } | CInstr::OptMatch { .. }))
    {
        return true;
    }
    // `reach[t]`: one past the last entry of the widest contained backward range that starts at `t` (0: none).
    let fits = (out.len() as u64)
        .checked_mul(MARK_TEMP_BYTES_PER_ENTRY)
        .is_some_and(|bytes| bytes <= room);
    let mut reach: Vec<u32> = Vec::new();
    if !fits || reach.try_reserve_exact(out.len()).is_err() {
        return false;
    }
    reach.resize(out.len(), 0);
    let mut last_leave: Option<usize> = None;
    // OMS: the entries a fused `Option` match covers after its first (`pc + 1 ..`) are kept in the stream (a
    // jump may still land on one, and then runs it through the general dispatch, which ends the stretch: correct, only
    // slower), but the fused path never executes them, so they do not stop the loop from being contained.
    let mut covered_until = 0usize;
    for (pc, e) in out.iter().enumerate() {
        if let CInstr::OptMatch { flags, .. } = e {
            covered_until = pc + opt_seq_len(*flags);
        } else if pc >= covered_until && leaves_simple_loop(e) {
            last_leave = Some(pc);
        }
        let Some(t) = jump_target(e).map(|t| t as usize) else {
            continue;
        };
        if t <= pc && last_leave.is_none_or(|l| l < t) {
            if let Ok(end) = u32::try_from(pc + 1) {
                reach[t] = reach[t].max(end);
            }
        }
    }
    let mut end = 0usize;
    for (pc, e) in out.iter_mut().enumerate() {
        end = end.max(reach[pc] as usize);
        if pc < end {
            mark(e);
        }
    }
    true
}

/// The bytes of [`mark_contained_loops`]'s temporary per stream entry.
const MARK_TEMP_BYTES_PER_ENTRY: u64 = std::mem::size_of::<u32>() as u64;

/// Lowers one verified instruction. Exhaustive on purpose (no wildcard): a new instruction does not compile until it
/// is classified here.
#[must_use]
pub(crate) fn lower(i: &Instr) -> CInstr {
    match *i {
        Instr::NewRecord {
            dst,
            ty: pura_bytecode::TypeRef::Instance(ty),
            ref field_regs,
        } if field_regs.len() <= 4
            && u16::try_from(dst.0).is_ok()
            && field_regs.iter().all(|r| u16::try_from(r.0).is_ok()) =>
        {
            let mut f = [0u16; 4];
            for (slot, r) in f.iter_mut().zip(field_regs) {
                *slot = r.0 as u16;
            }
            CInstr::NewRecK {
                dst: dst.0 as u16,
                n: field_regs.len() as u8,
                f,
                ty,
            }
        }
        Instr::LoadConst { dst, k } => CInstr::LoadConst { dst, k },
        Instr::Move { dst, src } => CInstr::Move { dst, src },
        Instr::IntArith {
            op: NumBinOp::Add,
            dst,
            a,
            b,
        } => CInstr::IntAdd { dst, a, b },
        Instr::IntArith {
            op: NumBinOp::Sub,
            dst,
            a,
            b,
        } => CInstr::IntSub { dst, a, b },
        Instr::IntArith { op, dst, a, b } => CInstr::IntArith { op, dst, a, b },
        Instr::FloatArith { op, dst, a, b } => match op {
            NumBinOp::Add => CInstr::FloatAdd { dst, a, b },
            NumBinOp::Sub => CInstr::FloatSub { dst, a, b },
            NumBinOp::Mul => CInstr::FloatMul { dst, a, b },
            _ => CInstr::FloatArith { op, dst, a, b },
        },
        Instr::NegInt { dst, a } => CInstr::NegInt { dst, a },
        Instr::NegFloat { dst, a } => CInstr::NegFloat { dst, a },
        Instr::Not { dst, a } => CInstr::Not { dst, a },
        Instr::IntCmp {
            op: CmpOp::Lt,
            dst,
            a,
            b,
        } => CInstr::IntLt { dst, a, b },
        Instr::IntCmp {
            op: CmpOp::Le,
            dst,
            a,
            b,
        } => CInstr::IntLe { dst, a, b },
        Instr::IntCmp { op, dst, a, b } => CInstr::IntCmp { op, dst, a, b },
        Instr::FloatCmp { op, dst, a, b } => CInstr::FloatCmp { op, dst, a, b },
        Instr::BoolEq { ne, dst, a, b } => CInstr::BoolEq { ne, dst, a, b },
        Instr::Jump { target } => CInstr::Jump { target },
        Instr::JumpIfFalse { cond, target } => CInstr::JumpIfFalse { cond, target },
        Instr::GetField {
            dst,
            src,
            field_idx,
        } => CInstr::GetField {
            dst,
            src,
            field_idx,
        },
        Instr::SetField {
            target,
            field_idx,
            value,
        } => CInstr::SetField {
            target,
            field_idx,
            value,
        },
        Instr::Call {
            func,
            base,
            argc,
            dst,
            ref targs,
        } => {
            if targs.is_empty() {
                CInstr::Call {
                    func,
                    base,
                    argc,
                    dst,
                }
            } else {
                CInstr::General
            }
        }
        Instr::CallIndirect { base, argc, callee } => CInstr::CallIndirect {
            base,
            argc,
            callee,
            proven: false,
        },
        Instr::Return { src } => CInstr::Return { src },
        Instr::StrEq { .. }
        | Instr::CallNative { .. }
        | Instr::NewRecord { .. }
        | Instr::NewEnum { .. }
        | Instr::GetTag { .. }
        | Instr::GetPayload { .. }
        | Instr::MatchDispatch { .. }
        | Instr::CompositeEq { .. }
        | Instr::ValueEq { .. }
        | Instr::ValueCmp { .. }
        | Instr::MakeFunc { .. }
        | Instr::MakeClosure { .. }
        | Instr::GetCapture { .. }
        | Instr::CellNew { .. }
        | Instr::CellGet { .. }
        | Instr::CellSet { .. }
        | Instr::LoadSelf { .. }
        | Instr::UpvalOpen { .. }
        | Instr::UpvalClose { .. }
        | Instr::GetUpval { .. }
        | Instr::SetUpval { .. }
        | Instr::CleanupPushClosure { .. }
        | Instr::CleanupPushDispose { .. }
        | Instr::CleanupRun { .. }
        | Instr::ErrAppend { .. }
        // Format v8: every collection and weak-reference instruction runs through the general dispatch (no internal
        // form without a measured, layout-paired benefit), so collection-free programs lower exactly as before.
        | Instr::CollNew { .. }
        | Instr::CollExtend { .. }
        | Instr::IndexGet { .. }
        | Instr::IndexSet { .. }
        | Instr::Len { .. }
        | Instr::CollKey { .. }
        | Instr::IterInit { .. }
        | Instr::IterNext { .. }
        | Instr::MakeWeak { .. }
        | Instr::Upgrade { .. }
        | Instr::CallNativeT { .. } => CInstr::General,
        // Format 11: the compiled map match is lowered to an extension entry by `ext::lower` when its registers
        // fit (see `lower_fast`); otherwise it runs through the general dispatch.
        Instr::MapMatch { .. } => CInstr::General,
        // Format 12: the typed map index write is lowered to an extension entry by `ext::lower`.
        Instr::MapSetInt { .. } => CInstr::General,
        // Format 13: the integer bit operation has its own simple-loop arm.
        Instr::IntBits { op, dst, a, b } => CInstr::IntBits { op, dst, a, b },
    }
}

/// The run's compact code: every function's stream, concatenated, with each function's start (one entry per pc).
#[derive(Debug)]
pub(crate) struct CompactCode {
    flat: Vec<CInstr>,
    /// `starts[f]..starts[f + 1]` is function `f`'s stream (`functions + 1` entries).
    starts: Vec<u32>,
}

/// What one entry contributes to a block of the metered switch window (`exec::run_window_l`): `Straight(s)`,
/// `s` steps (one per pc) and execution continues at `pc + s` inside the block; `Ends(n)`, the block ends with this entry,
/// whose `n` steps are part of it (a branch, a jump, a call or a return); `Stops`, the block ends before this entry,
/// which charges itself exactly or leaves the window. Exhaustive (no wildcard): a new kind must be classified, and the
/// window's arm must match its class.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum PreCost {
    Straight(u8),
    Ends(u32),
    Stops,
}

/// The class of `e` (see [`PreCost`]).
pub(crate) fn pre_cost(e: &CInstr) -> PreCost {
    match *e {
        CInstr::LoadConst { .. }
        | CInstr::LoadIntK { .. }
        | CInstr::Move { .. }
        | CInstr::IntArith { .. }
        | CInstr::IntBits { .. }
        | CInstr::IntAdd { .. }
        | CInstr::IntSub { .. }
        | CInstr::IntLt { .. }
        | CInstr::IntLe { .. }
        | CInstr::FloatArith { .. }
        | CInstr::FloatAdd { .. }
        | CInstr::FloatSub { .. }
        | CInstr::FloatMul { .. }
        | CInstr::NegInt { .. }
        | CInstr::NegFloat { .. }
        | CInstr::Not { .. }
        | CInstr::IntCmp { .. }
        | CInstr::FloatCmp { .. }
        | CInstr::BoolEq { .. }
        | CInstr::GetField { .. }
        | CInstr::SetField { .. }
        | CInstr::NewRecK { .. }
        | CInstr::LoadUnit { .. }
        // The metered window runs the `Jump` part of `IntAddJ` through its own entry at `pc + 1`.
        | CInstr::IntAddJ { .. } => PreCost::Straight(1),
        CInstr::IntOpK { .. } | CInstr::Move2 { .. } | CInstr::LoadUnitMove { .. } => PreCost::Straight(2),
        CInstr::Jump { .. } | CInstr::JumpIfFalse { .. } | CInstr::ReturnFast { .. } => PreCost::Ends(1),
        CInstr::IntCmpJf { .. } | CInstr::IntCmpGeJf { .. } | CInstr::FloatCmpJf { .. } => PreCost::Ends(2),
        CInstr::IntCmpKJf { .. } | CInstr::IntCmpGeKJf { .. } => PreCost::Ends(3),
        CInstr::CallFast { argc, .. } => PreCost::Ends(1 + u32::from(argc)),
        CInstr::Ext { label, op, b, .. } if op == crate::ext::SLOT_SELF_CALL && label.is_self_call() => {
            PreCost::Ends(1 + (b.0 >> 16))
        }
        CInstr::Ext { op, .. } if op == crate::ext::SLOT_GET_UPVAL => PreCost::Straight(1),
        CInstr::Ext { .. }
        | CInstr::LoadIntKR { .. }
        | CInstr::MoveR { .. }
        | CInstr::OptMatch { .. }
        | CInstr::Call { .. }
        | CInstr::CallIndirect { .. }
        | CInstr::Return { .. }
        | CInstr::General => PreCost::Stops,
    }
}

/// "never precharge" (no block bound fits, or the stream is not well formed for the analysis).
pub(crate) const PRE_NONE: u16 = u16::MAX;

/// M, the largest number of steps of a block starting at any pc of `code` (the cost of the straight run from
/// that pc to the end of its block, by [`pre_cost`]), or [`PRE_NONE`]. One backward pass, constant memory (a straight
/// entry spans at most 2 pcs, so the cost at `pc + s` is in a ring of 4).
pub(crate) fn self_call_budget(code: &[CInstr]) -> u16 {
    const RING: usize = 4;
    let mut ring = [0u64; RING];
    let mut max = 0u64;
    let n = code.len();
    for p in (0..n).rev() {
        let cost = match pre_cost(&code[p]) {
            PreCost::Straight(s) => {
                let s = usize::from(s);
                if s == 0 || s >= RING || p + s >= n {
                    return PRE_NONE;
                }
                s as u64 + ring[(p + s) % RING]
            }
            PreCost::Ends(k) => u64::from(k),
            PreCost::Stops => 0,
        };
        ring[p % RING] = cost;
        max = max.max(cost);
    }
    u16::try_from(max)
        .ok()
        .filter(|m| *m < PRE_NONE)
        .unwrap_or(PRE_NONE)
}

/// Stores the function's M ([`self_call_budget`]) in the upper half of `c` of each of its self-call entries
/// (`c`'s lower half is the return destination, a `u16`). No other reader of a self-call entry's `c` exists.
fn set_self_call_budget(code: &mut [CInstr]) {
    let is_self = |e: &CInstr| matches!(*e, CInstr::Ext { label, op, .. } if op == crate::ext::SLOT_SELF_CALL && label.is_self_call());
    if !code.iter().any(is_self) {
        return;
    }
    let m = self_call_budget(code);
    for e in code.iter_mut() {
        if let CInstr::Ext {
            label,
            op,
            ref mut c,
            ..
        } = *e
        {
            if op == crate::ext::SLOT_SELF_CALL && label.is_self_call() {
                *c = Reg(u32::from(c.0 as u16) | (u32::from(m) << 16));
            }
        }
    }
}

impl CompactCode {
    /// Lowers every function of the verified module, after charging the bytes against `max_decoded_bytes` (checked
    /// arithmetic, before any allocation). `already` is the run's decoded bytes charged so far.
    ///
    /// # Errors
    /// [`VmError::DecodedBytesExceeded`] if the stream would exceed the limit; [`VmError::HeapStorageUnavailable`] if
    /// the host refuses the memory. Nothing is retained on failure.
    pub(crate) fn build(
        module: &BytecodeModule,
        ctx: Option<&crate::ext::LowerCtx<'_>>,
        refsets: Option<&RefSets>,
        limits: &Limits,
        already: &mut u64,
    ) -> Result<CompactCode, VmError> {
        // The witness must be the witness of this very module: lowering reads the module's code with the witness's
        // evidence (fail closed; the single production caller passes `verified.module()`).
        if ctx.is_some_and(|c| !std::ptr::eq(c.verified().module(), module)) {
            return Err(VmError::HeapIntegrity);
        }
        let funcs = module.functions.len();
        let instrs: u64 = module.functions.iter().map(|f| f.code.len() as u64).sum();
        let bytes = Self::bytes_for(instrs, funcs as u64);
        let total = bytes
            .and_then(|b| already.checked_add(b))
            .filter(|t| *t <= limits.max_decoded_bytes)
            .ok_or(VmError::DecodedBytesExceeded {
                max: limits.max_decoded_bytes,
            })?;
        // The verifier bounds a module's code (2^22 instructions), so every start fits a `u32`.
        let n = usize::try_from(instrs).map_err(|_| VmError::HeapStorageUnavailable)?;
        let mut flat: Vec<CInstr> = Vec::new();
        let mut starts: Vec<u32> = Vec::new();
        flat.try_reserve_exact(crate::exec::prep_len(n))
            .map_err(|_| VmError::HeapStorageUnavailable)?;
        starts
            .try_reserve_exact(crate::exec::prep_len(funcs + 1))
            .map_err(|_| VmError::HeapStorageUnavailable)?;
        for (fi, f) in module.functions.iter().enumerate() {
            starts.push(u32::try_from(flat.len()).map_err(|_| VmError::HeapStorageUnavailable)?);
            let start = flat.len();
            flat.extend(f.code.iter().enumerate().map(|(pc, i)| match ctx {
                Some(c) => lower_fast(module, c, refsets, limits, fi as u32, pc as u32, i),
                None => lower(i),
            }));
            // Format v9: a function that opens an upvalue returns only through the general dispatch, which closes the
            // frame's open upvalues before its registers are released (the integrated and lean returns do not).
            if f.code.iter().any(|i| matches!(i, Instr::UpvalOpen { .. })) {
                for e in &mut flat[start..] {
                    if matches!(e, CInstr::Return { .. } | CInstr::ReturnFast { .. }) {
                        *e = CInstr::General;
                    }
                }
            }
            if let Some(c) = ctx {
                fuse_in(
                    &f.code,
                    &module.consts,
                    &mut flat[start..],
                    limits.max_decoded_bytes.saturating_sub(total),
                );
                fuse_option_matches(module, c, &f.code, &mut flat[start..]);
                mark_proven_move_runs(c.verified(), fi as u32, &f.code, &mut flat[start..]);
                // The retained stream is charged in full above (`total`); the pass's temporary must fit in what
                // the limit leaves beyond it.
                mark_contained_loops(
                    &mut flat[start..],
                    limits.max_decoded_bytes.saturating_sub(total),
                );
                // The block bound of the metered switch window (after every pass that changes entries).
                set_self_call_budget(&mut flat[start..]);
            }
        }
        starts.push(u32::try_from(flat.len()).map_err(|_| VmError::HeapStorageUnavailable)?);
        debug_assert_eq!(flat.len(), n);
        *already = total;
        Ok(CompactCode { flat, starts })
    }

    /// The decoded bytes charged for `instrs` instructions in `funcs` functions (`None` on overflow).
    fn bytes_for(instrs: u64, funcs: u64) -> Option<u64> {
        instrs
            .checked_mul(CINSTR_BYTES as u64)?
            .checked_add(funcs.checked_add(1)?.checked_mul(4)?)
    }

    /// Function `f`'s compact stream (same length as its code).
    #[inline(always)]
    pub(crate) fn of(&self, f: u32) -> &[CInstr] {
        let (s, e) = (self.starts[f as usize], self.starts[f as usize + 1]);
        &self.flat[s as usize..e as usize]
    }

    /// Bytes retained (allocated capacity) by the stream and its index — for measurement and reporting.
    #[cfg(test)]
    #[must_use]
    pub(crate) fn retained_bytes(&self) -> u64 {
        (self.flat.capacity() * CINSTR_BYTES + self.starts.capacity() * 4) as u64
    }
}

/// Test helper: lowers a code slice (tests that drive the simple loop directly).
#[cfg(test)]
#[must_use]
pub(crate) fn lower_slice(code: &[Instr]) -> Vec<CInstr> {
    code.iter().map(lower).collect()
}

#[cfg(test)]
mod tests;

/// The run's reference-register sets: for every function, the registers that
/// may hold a heap reference at some point of an activation. Derived per run from the verified module (no step charge,
/// not stored in `Verified`), charged against `max_decoded_bytes` before allocation, freed at run end.
///
/// **Derivation (flow-insensitive):** a register is a member if it is a parameter whose declared type may hold a
/// reference (non-scalar, or any parameter of a generic function), or the destination of an instruction that may write
/// a reference — every instruction outside the inline-result list below, except a direct non-generic `Call` whose
/// callee declares a scalar return, and except a `Move` whose source the verifier proved to be an inline scalar — or the
/// destination of a `LoadConst` of a string. Inline-result instructions: `IntArith`, `IntBits`, `FloatArith`, `NegInt`,
/// `NegFloat`, `Not`, `IntCmp`, `FloatCmp`, `BoolEq`, `StrEq`, `CompositeEq`, `ValueEq`, `ValueCmp`, `GetTag`,
/// `LoadConst` of a non-string, `Len` (an `Int`), `CollKey` (a `Bool`, `Unit` for `List.push`; see
/// [`pura_bytecode::Instr::CollKey`] for when its destination is written), `MakeWeak` (a weak reference, which owns
/// nothing) and `MapMatch` with a destination (written on its `Some` edge only, with the map's value, which the
/// verifier requires to be an inline scalar). Exclusions apply per writer, not per register: an excluded writer only
/// stops contributing its destination, and the register stays a member if any other writer of it may write a
/// reference. The inline-result list is a claim about what each of these instructions' executors write; a violation
/// would leak a reference, and the shadow assertion below covers it.
///
/// **Trust dependency:** the scalar-parameter and scalar-call-result exclusions rely on the
/// boundary type checks; where positive verifier evidence elides a comparison in release builds, they rely on the
/// deep-typing trust assumption (as every evidence-elided check does). A violation would leak (never free twice or
/// use after free) a reference; debug and `shadow-evidence` builds assert the property on every frame release
/// (including the frames the switch window enters and releases). The
/// scalar-`Move` exclusion relies on the verifier's proof of the source type (joined over every path into the `Move`);
/// if that proof were wrong, a reference written only by such a `Move` could go unreleased at frame exit. The same
/// debug and `shadow-evidence` assertion covers it.
#[derive(Debug)]
pub(crate) struct RefSets {
    /// Every function's members at or above its parameter count, sorted and deduplicated, concatenated.
    regs: Vec<u32>,
    /// Per function: (start in `regs`, parameter count `np`); members are `0..np` plus `regs[start..next start]`.
    starts: Vec<(u32, u32)>,
}

/// One function's reference-register set: registers `0..params` plus the sorted `listed` registers (all `>= params`).
/// Its size is O(the function's code), independent of register-index magnitudes and the declared frame size.
#[derive(Clone, Copy, Debug)]
pub(crate) struct RefSet<'a> {
    pub(crate) params: u32,
    pub(crate) listed: &'a [u32],
}

impl RefSet<'_> {
    /// Whether register `r` is a member.
    #[must_use]
    pub(crate) fn contains(&self, r: u32) -> bool {
        r < self.params || self.listed.binary_search(&r).is_ok()
    }

    /// The members in `lo..hi`, ascending.
    pub(crate) fn members_in(&self, lo: u32, hi: u32) -> impl Iterator<Item = u32> + '_ {
        let p = lo..self.params.min(hi);
        let from = self.listed.partition_point(|&x| x < lo);
        p.chain(
            self.listed[from..]
                .iter()
                .copied()
                .take_while(move |&x| x < hi),
        )
    }
}

/// [`CInstr::OptMatch`] flag: the native is `m.remove(k)` (otherwise `m.get(k)`).
pub(crate) const OPT_REMOVE: u8 = 1;
/// [`CInstr::OptMatch`] flag: the sequence ends with the `GetPayload` at `pc + 5`.
pub(crate) const OPT_PAYLOAD: u8 = 2;
/// [`CInstr::OptMatch`] flags: the `Some` payload's inline scalar type, `(flags >> OPT_WANT_SHIFT) & 3` = `Int`,
/// `Float`, `Bool`, `Unit`.
pub(crate) const OPT_WANT_SHIFT: u8 = 2;
/// [`CInstr::OptMatch`] flag: a `LoadConst k` of the `Int` constant `0` or `1` (`OPT_KVAL`) is at `pc + 3`, between the
/// `GetTag` and the `IntCmp` (every later instruction of the sequence is one further).
pub(crate) const OPT_KCONST: u8 = 16;
/// [`CInstr::OptMatch`] flag: with `OPT_KCONST`, the constant is `1` (otherwise `0`).
pub(crate) const OPT_KVAL: u8 = 32;
/// [`CInstr::OptMatch`] flag (widening, `None` arm first): the tag is compared with `0`, and the jump target
/// `e` (the `Some` arm) begins with `GetPayload v <- s` (variant 1, slot 0), which the fused match runs on the taken
/// edge (its own check point, step and write at `e`), continuing at `e + 1`. The `GetPayload` stays at `e` for any other
/// path reaching it.
pub(crate) const OPT_PAYLOAD_AT_TARGET: u8 = 64;

/// The number of instructions of the sequence an [`CInstr::OptMatch`] with `flags` fuses: `CallNativeT`, `Move`,
/// `GetTag`, `IntCmp`, `JumpIfFalse`, plus the optional `LoadConst` (`OPT_KCONST`) and `GetPayload` (`OPT_PAYLOAD`).
pub(crate) const fn opt_seq_len(flags: u8) -> usize {
    5 + (flags & OPT_KCONST != 0) as usize + (flags & OPT_PAYLOAD != 0) as usize
}

/// The payload type encoded in an [`CInstr::OptMatch`]'s flags.
pub(crate) const fn opt_want(flags: u8) -> pura_bytecode::ValTy {
    match (flags >> OPT_WANT_SHIFT) & 3 {
        0 => pura_bytecode::ValTy::Int,
        1 => pura_bytecode::ValTy::Float,
        2 => pura_bytecode::ValTy::Bool,
        _ => pura_bytecode::ValTy::Unit,
    }
}

#[cfg(test)]
thread_local! {
    /// Test seam: the `Option`-match fusion is not applied (every site runs its original instructions).
    pub(crate) static OPT_MATCH_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

// Census (tests only): why `option_match_at` refused a structural candidate, by pattern element; and the
// number of fused sites and of elided receiver copies.
#[cfg(test)]
thread_local! {
    pub(crate) static OPT_REFUSED: std::cell::RefCell<std::collections::BTreeMap<&'static str, u64>> =
        const { std::cell::RefCell::new(std::collections::BTreeMap::new()) };
    pub(crate) static OPT_FUSED_ELIDED: std::cell::Cell<(u64, u64)> = const { std::cell::Cell::new((0, 0)) };
}

#[inline]
fn refused(_why: &'static str) -> Option<CInstr> {
    #[cfg(test)]
    OPT_REFUSED.with(|m| *m.borrow_mut().entry(_why).or_insert(0) += 1);
    None
}

/// The [`CInstr::OptMatch`] for the sequence at `pc` of function `code`, or `None` (the sequence keeps its ordinary
/// lowering). Every condition is required, so any other shape falls back:
/// - `pc`: `CallNativeT` of the catalog's `Map.get` / `Map.remove` (bound to its catalog implementation:
///   `NativeHost::opt_native`), argument count 2, destination = window base `b`, return type a closed instance whose
///   resolved type is that instance and an intrinsic `Option` with an inline scalar payload (`opt_payload_of`);
/// - then `Move s <- b`, `GetTag t <- s`, optionally `LoadConst k <- Int(0 | 1)`, `IntCmp Eq c <- t, k`,
///   `JumpIfFalse c -> e`, and optionally `GetPayload v <- s` (variant 1, slot 0);
/// - `b, s, t, c, k` pairwise distinct, `v` distinct from all of them, every register below 2^16;
/// - `b` and `s` dead on entry to both continuations (the fall-through after the sequence and `e`), by the verifier's
///   bounded liveness query `pura_bytecode::verify::register_dead_from` (an exhausted or failed query refuses).
///
/// Work: O(1) per call — seven instruction reads and four liveness queries of at most
/// `pura_bytecode::verify::DEAD_REG_MAX_VISITS` instructions each.
fn option_match_at(
    module: &BytecodeModule,
    ctx: &crate::ext::LowerCtx<'_>,
    code: &[Instr],
    pc: usize,
) -> Option<CInstr> {
    use pura_bytecode::{ClosedArg, TypeRef, ValTy};
    let Instr::CallNativeT {
        native,
        base,
        argc: 2,
        dst,
        ret: TypeRef::Instance(ri),
    } = *code.get(pc)?
    else {
        return refused("not_call_typed_2arg");
    };
    if dst != base {
        return refused("dst_ne_base");
    }
    let kind = ctx.host().opt_native(native.0)?;
    let ret = ctx.resolver().arg_ty(&ClosedArg::Ref(ri))?;
    if ret != ValTy::Composite(ri) {
        return refused("ret_not_instance");
    }
    let pay =
        crate::native::opt_payload_of(&module.type_defs, ctx.verified().frozen_instances(), ret)?;
    let Instr::Move { dst: s, src } = *code.get(pc + 1)? else {
        return refused("no_move_after_call");
    };
    let Instr::GetTag { dst: t, src: ts } = *code.get(pc + 2)? else {
        return refused("no_gettag");
    };
    // An optional `LoadConst k <- 0 | 1` (the tag constant, when not already in a register).
    let kconst = match *code.get(pc + 3)? {
        Instr::LoadConst { dst, k } => match module.consts.get(k) {
            Some(pura_bytecode::Const::Int(x @ (0 | 1))) => Some((dst, *x)),
            _ => return refused("kconst_not_0_or_1"),
        },
        _ => None,
    };
    let o = usize::from(kconst.is_some());
    let Instr::IntCmp {
        op: pura_bytecode::CmpOp::Eq,
        dst: c,
        a,
        b: k,
    } = *code.get(pc + 3 + o)?
    else {
        return refused("no_intcmp_eq");
    };
    let Instr::JumpIfFalse { cond, target } = *code.get(pc + 4 + o)? else {
        return refused("no_jump_if_false");
    };
    if src != base || ts != s || a != t || cond != c || kconst.is_some_and(|(kd, _)| kd != k) {
        return refused("operands_mismatch");
    }
    let payload = match code.get(pc + 5 + o) {
        Some(&Instr::GetPayload {
            dst: v,
            src: ps,
            variant: 1,
            slot: 0,
        }) if ps == s => Some(v),
        _ => None,
    };
    // `None` arm first: the tag is compared with the constant `0`, so the taken edge is `Some`; its arm's first
    // instruction reads the payload.
    let e = target.0 as usize;
    let tpay = match (payload, kconst, code.get(e)) {
        (
            None,
            Some((_, 0)),
            Some(&Instr::GetPayload {
                dst: v,
                src: ps,
                variant: 1,
                slot: 0,
            }),
        ) if ps == s && e + 1 < code.len() => Some(v),
        _ => None,
    };
    let any_payload = payload.or(tpay);
    let regs = [base, s, t, c, k];
    for (i, r) in regs.iter().enumerate() {
        // The target's payload register may reuse `t`, `c` or `k` (the compiler frees them after the tag test): the
        // fused match writes `t`, `k`, `c` and then `v`, in the original order, so the last write wins as there. It must
        // differ from `b` and `s` (whose deadness after the target is required below).
        let aliases_payload = if tpay.is_some() {
            i < 2 && any_payload == Some(*r)
        } else {
            any_payload == Some(*r)
        };
        if regs[i + 1..].contains(r) || aliases_payload {
            return refused("registers_alias");
        }
    }
    let narrow = |r: Reg| u16::try_from(r.0).ok();
    let v = match any_payload {
        Some(v) => narrow(v)?,
        None => 0,
    };
    let next = pc + o + if payload.is_some() { 6 } else { 5 };
    // The taken edge continues after the target's `GetPayload` when the fused match runs it.
    let e = if tpay.is_some() { e + 1 } else { e };
    let dead = |from: usize, r: Reg| {
        pura_bytecode::verify::register_dead_from(
            code,
            from,
            r.0,
            pura_bytecode::verify::DEAD_REG_MAX_VISITS,
        ) == Some(true)
    };
    if !(dead(next, base) && dead(next, s) && dead(e, base) && dead(e, s)) {
        return refused("base_or_s_not_dead");
    }
    let want = match pay.want {
        ValTy::Int => 0u8,
        ValTy::Float => 1,
        ValTy::Bool => 2,
        ValTy::Unit => 3,
        _ => return refused("payload_kind"),
    };
    let mut flags = want << OPT_WANT_SHIFT;
    if kind == crate::native::OptNative::MapRemove {
        flags |= OPT_REMOVE;
    }
    if payload.is_some() {
        flags |= OPT_PAYLOAD;
    }
    if tpay.is_some() {
        flags |= OPT_PAYLOAD_AT_TARGET;
    }
    match kconst {
        Some((_, 1)) => flags |= OPT_KCONST | OPT_KVAL,
        Some(_) => flags |= OPT_KCONST,
        None => {}
    }
    Some(CInstr::OptMatch {
        b: narrow(base)?,
        s: narrow(s)?,
        t: narrow(t)?,
        c: narrow(c)?,
        k: narrow(k)?,
        v,
        flags,
        m: u16::MAX,
    })
}

/// Switch: `true` builds the A-C′ form (the receiver's window copy elided, the map read in place); `false`
/// the A-A form (the copy kept). A compile-time constant: the two forms are separate builds.
pub(crate) const ELIDE_RECEIVER_COPY: bool = true;
#[cfg(test)]
thread_local! {
    /// Test seam: the receiver-copy elision is not applied (the unelided form of every fused site).
    pub(crate) static RECEIVER_COPY_ELIDE_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Test probe: receiver copies elided as the second half of a split `Move2`.
    pub(crate) static MOVE2_SECOND_HALF_ELISIONS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}
#[inline]
fn receiver_copy_elide_on() -> bool {
    #[cfg(test)]
    if RECEIVER_COPY_ELIDE_OFF.with(std::cell::Cell::get) {
        return false;
    }
    ELIDE_RECEIVER_COPY
}

/// Every pc that some instruction of `code` can jump to (`Jump`, `JumpIfFalse`, `MatchDispatch`, `IterNext`: the
/// instructions with a code-offset operand).
fn jump_targets(code: &[Instr]) -> Vec<bool> {
    let mut t = vec![false; code.len() + 1];
    let mut hit = |o: CodeOffset| {
        if let Some(x) = t.get_mut(o.0 as usize) {
            *x = true;
        }
    };
    for i in code {
        match i {
            Instr::Jump { target } | Instr::JumpIfFalse { target, .. } => hit(*target),
            Instr::MatchDispatch { arms, default, .. } => {
                for (_, a) in arms {
                    hit(*a);
                }
                hit(*default);
            }
            Instr::IterNext { exit, .. } => hit(*exit),
            Instr::MapMatch { none, .. } => hit(*none),
            _ => {}
        }
    }
    t
}

/// The receiver copy `Move base <- m` of the fused call at `pc`, if it can be elided: it is the last write of
/// `base` before `pc`, every instruction between them is a register-only scalar-or-move instruction that neither reads
/// `base` nor writes `base` or `m` (so `m` still holds what the copy took, and nothing between runs Pura code or
/// allocates), and no jump lands strictly after the copy up to and including `pc` (so every path to the fused entry
/// passes through the copy's pc). Returns the copy's pc and `m`.
fn elidable_receiver_copy(
    code: &[Instr],
    consts: &pura_bytecode::ConstPool,
    targets: &[bool],
    pc: usize,
    base: Reg,
) -> Option<(usize, u16)> {
    let mut q = pc;
    for _ in 0..4 {
        q = q.checked_sub(1)?;
        if targets.get(q + 1).copied().unwrap_or(true) {
            return None;
        }
        match code[q] {
            Instr::Move { dst, src } if dst == base => {
                if src == base {
                    return None;
                }
                return Some((q, u16::try_from(src.0).ok()?));
            }
            Instr::Move { dst, src } if src != base && dst != base => {
                // Checked below against `m` once found: record nothing here (a write of `m` is refused below).
                let _ = (dst, src);
            }
            Instr::IntArith { dst, a, b, .. } if a != base && b != base && dst != base => {}
            // Only a scalar constant: a heap constant's load duplicates a reference (no allocation, but not needed).
            Instr::LoadConst { dst, k } if dst != base && scalar_const_k(consts, k) => {}
            // Widening (field key): a record field read. It runs no Pura code (a field read has no getter or
            // dispatch), allocates nothing and checks no limit: it duplicates the field's value (a count increment for
            // a heap value) and writes `dst`, releasing what `dst` held. Its only failure (a non-composite source or an
            // uninitialized register) is excluded for verified code.
            Instr::GetField { dst, src, .. } if dst != base && src != base => {}
            _ => return None,
        }
    }
    None
}

fn scalar_const_k(consts: &pura_bytecode::ConstPool, k: ConstIdx) -> bool {
    matches!(
        consts.get(k),
        Some(
            pura_bytecode::Const::Int(_)
                | pura_bytecode::Const::Float(_)
                | pura_bytecode::Const::Bool(_)
                | pura_bytecode::Const::Unit
        )
    )
}

/// Applies [`option_match_at`] to every `General` entry of one function's stream (`out[pc]` only: the sequence's other
/// entries are kept).
fn fuse_option_matches(
    module: &BytecodeModule,
    ctx: &crate::ext::LowerCtx<'_>,
    code: &[Instr],
    out: &mut [CInstr],
) {
    #[cfg(test)]
    if OPT_MATCH_OFF.with(std::cell::Cell::get) {
        return;
    }
    for pc in 0..code.len().min(out.len()) {
        if out[pc] == CInstr::General && matches!(code[pc], Instr::CallNativeT { .. }) {
            // Only a structural candidate reaches the paid analysis (at most four liveness queries, paid for before
            // lowering); with no paid site left the sequence keeps its ordinary instructions (identical semantics).
            if !option_match_candidate(ctx, code, pc) {
                continue;
            }
            if !ctx.take_fusion_site() {
                return;
            }
            #[cfg(test)]
            FUSION_SITES_ANALYZED.with(|c| c.set(c.get() + 1));
            if let Some(mut e) = option_match_at(module, ctx, code, pc) {
                if receiver_copy_elide_on() {
                    if let (
                        CInstr::OptMatch { b, ref mut m, .. },
                        Instr::CallNativeT { base, .. },
                    ) = (&mut e, &code[pc])
                    {
                        let _ = b;
                        let targets = jump_targets(code);
                        if let Some((q, mreg)) =
                            elidable_receiver_copy(code, &module.consts, &targets, pc, *base)
                        {
                            // `m` must not be written between the copy and the call.
                            let mr = Reg(u32::from(mreg));
                            let written = code[q + 1..pc].iter().any(|i| match i {
                                Instr::Move { dst, .. }
                                | Instr::IntArith { dst, .. }
                                | Instr::LoadConst { dst, .. }
                                | Instr::GetField { dst, .. } => *dst == mr,
                                _ => true,
                            });
                            // The copy may be a lone `Move` or the first half of a `Move2` (receiver and key moves
                            // fused): replacing the entry at `q` by the step-charging no-op leaves the original second
                            // `Move` at `q + 1` to run as itself (its own step), as for any other `Move2` entry point.
                            let first_half = match out[q] {
                                CInstr::Move { .. } => true,
                                CInstr::Move2 { d1, s1, .. } => {
                                    u32::from(d1) == base.0
                                        && s1 == mreg
                                        && matches!(out.get(q + 1), Some(CInstr::Move { .. }))
                                }
                                _ => false,
                            };
                            // The copy may also be the second half of a `Move2` starting at `q - 1` (an
                            // unrelated move fused with it). That `Move2` is split back into its first `Move` (which
                            // then continues at `q`, the step-charging no-op below), as `const_moves` splits one.
                            let second_half = matches!(out[q], CInstr::Move { .. })
                                && q.checked_sub(1).is_some_and(|p| {
                                    matches!(
                                        out[p],
                                        CInstr::Move2 { d2, s2, .. }
                                            if u32::from(d2) == base.0 && s2 == mreg
                                    )
                                });
                            if !written && (first_half || second_half) {
                                if second_half {
                                    if let CInstr::Move2 { d1, s1, .. } = out[q - 1] {
                                        out[q - 1] = CInstr::Move {
                                            dst: Reg(u32::from(d1)),
                                            src: Reg(u32::from(s1)),
                                        };
                                    }
                                    #[cfg(test)]
                                    MOVE2_SECOND_HALF_ELISIONS.with(|c| c.set(c.get() + 1));
                                }
                                *m = mreg;
                                // The copy's pc keeps its step (a jump to the next pc charges one step, copies nothing).
                                out[q] = CInstr::Jump {
                                    target: CodeOffset(u32::try_from(q + 1).unwrap_or(u32::MAX)),
                                };
                            }
                        }
                    }
                }
                #[cfg(test)]
                OPT_FUSED_ELIDED.with(|c| {
                    let (f, el) = c.get();
                    c.set((
                        f + 1,
                        el + u64::from(matches!(e, CInstr::OptMatch { m, .. } if m != u16::MAX)),
                    ));
                });
                out[pc] = e;
            }
        }
    }
}

/// Whether `pc` starts the structural shape of an `Option`-match fusion site (the constant-time checks
/// [`option_match_at`] makes before any liveness query): a two-argument typed call of an `Option`-returning collection
/// native writing its own window base, followed by `Move s <- base` and `GetTag`. Only such sites are paid for.
pub(crate) fn option_match_candidate(
    ctx: &crate::ext::LowerCtx<'_>,
    code: &[Instr],
    pc: usize,
) -> bool {
    let Some(Instr::CallNativeT {
        native,
        base,
        argc: 2,
        dst,
        ..
    }) = code.get(pc)
    else {
        return false;
    };
    dst == base
        && ctx.host().opt_native(native.0).is_some()
        && matches!(code.get(pc + 1), Some(Instr::Move { src, .. }) if src == base)
        && matches!(code.get(pc + 2), Some(Instr::GetTag { .. }))
}

/// The preparation-budget units one `Option`-match fusion site may spend: four bounded liveness queries.
pub(crate) const OPT_MATCH_SITE_UNITS: u64 = 4 * pura_bytecode::verify::DEAD_REG_QUERY_UNITS;

#[cfg(test)]
thread_local! {
    /// Test-only: fusion sites analyzed (each paid for).
    pub(crate) static FUSION_SITES_ANALYZED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Replaces the entry at the start of each fusable sequence by its superinstruction. The
/// other entries are unchanged, so a jump into the middle of a sequence runs the original instructions.
/// [`fuse_in`] with no temporary-memory limit (tests that drive the pass directly).
#[cfg(test)]
fn fuse(code: &[Instr], consts: &pura_bytecode::ConstPool, out: &mut [CInstr]) {
    fuse_in(code, consts, out, u64::MAX);
}

/// Test entry: [`fuse_in`] with the given room.
#[cfg(test)]
pub(crate) fn fuse_for_test(
    code: &[Instr],
    consts: &pura_bytecode::ConstPool,
    out: &mut [CInstr],
    room: u64,
) {
    fuse_in(code, consts, out, room);
}

/// Replaces the entry at the start of each fusable sequence by its superinstruction (see the pass below); `room` is
/// the decoded-bytes budget left for the constant-move pass's temporary ([`const_moves`]).
fn fuse_in(code: &[Instr], consts: &pura_bytecode::ConstPool, out: &mut [CInstr], room: u64) {
    use pura_bytecode::{CmpOp, Const, NumBinOp};
    let r16 = |r: Reg| u16::try_from(r.0).ok();
    let small = |k: pura_bytecode::ConstIdx| match consts.get(k) {
        Some(Const::Int(c)) => i32::try_from(*c).ok(),
        _ => None,
    };
    for pc in 0..code.len() {
        let next = code.get(pc + 1);
        let third = code.get(pc + 2);
        let fused = match (&code[pc], next) {
            (Instr::LoadConst { dst: kreg, k }, Some(op)) => {
                let (kreg, k) = match (r16(*kreg), small(*k)) {
                    (Some(r), Some(c)) => (r, c),
                    _ => continue,
                };
                let (code_op, dst, a, b) = match *op {
                    Instr::IntArith {
                        op: NumBinOp::Add,
                        dst,
                        a,
                        b,
                    } => (0u8, dst, a, b),
                    Instr::IntArith {
                        op: NumBinOp::Sub,
                        dst,
                        a,
                        b,
                    } => (1, dst, a, b),
                    Instr::IntCmp {
                        op: CmpOp::Lt,
                        dst,
                        a,
                        b,
                    } => (2, dst, a, b),
                    Instr::IntCmp {
                        op: CmpOp::Le,
                        dst,
                        a,
                        b,
                    } => (3, dst, a, b),
                    // `>=` / `>` only fuse with a following `JumpIfFalse` (there is no `IntOpK` for them).
                    Instr::IntCmp {
                        op: CmpOp::Ge,
                        dst,
                        a,
                        b,
                    } => (4, dst, a, b),
                    Instr::IntCmp {
                        op: CmpOp::Gt,
                        dst,
                        a,
                        b,
                    } => (5, dst, a, b),
                    _ => continue,
                };
                let (Some(dst), Some(a)) = (r16(dst), r16(a)) else {
                    continue;
                };
                if b.0 != u32::from(kreg) || a == kreg {
                    continue;
                }
                match third {
                    Some(Instr::JumpIfFalse { cond, target })
                        if code_op >= 4 && cond.0 == u32::from(dst) =>
                    {
                        CInstr::IntCmpGeKJf {
                            ge: code_op == 4,
                            dst,
                            a,
                            kreg,
                            k,
                            target: target.0,
                        }
                    }
                    _ if code_op >= 4 => continue,
                    Some(Instr::JumpIfFalse { cond, target })
                        if code_op >= 2 && cond.0 == u32::from(dst) =>
                    {
                        CInstr::IntCmpKJf {
                            le: code_op == 3,
                            dst,
                            a,
                            kreg,
                            k,
                            target: target.0,
                        }
                    }
                    _ => CInstr::IntOpK {
                        op: code_op,
                        dst,
                        a,
                        kreg,
                        k,
                    },
                }
            }
            (
                Instr::FloatCmp {
                    op: op @ (CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge),
                    dst,
                    a,
                    b,
                },
                Some(Instr::JumpIfFalse { cond, target }),
            ) if cond == dst => {
                let (Some(dst), Some(a), Some(b)) = (r16(*dst), r16(*a), r16(*b)) else {
                    continue;
                };
                CInstr::FloatCmpJf {
                    op: *op,
                    dst,
                    a,
                    b,
                    target: target.0,
                }
            }
            (
                Instr::IntCmp {
                    op: op @ (CmpOp::Ge | CmpOp::Gt),
                    dst,
                    a,
                    b,
                },
                Some(Instr::JumpIfFalse { cond, target }),
            ) if cond == dst => {
                let (Some(dst), Some(a), Some(b)) = (r16(*dst), r16(*a), r16(*b)) else {
                    continue;
                };
                CInstr::IntCmpGeJf {
                    ge: *op == CmpOp::Ge,
                    dst,
                    a,
                    b,
                    target: target.0,
                }
            }
            (
                Instr::IntArith {
                    op: NumBinOp::Add,
                    dst,
                    a,
                    b,
                },
                Some(Instr::Jump { target }),
            ) if fusions_on() => {
                let (Some(dst), Some(a), Some(b)) = (r16(*dst), r16(*a), r16(*b)) else {
                    continue;
                };
                CInstr::IntAddJ {
                    dst,
                    a,
                    b,
                    target: target.0,
                }
            }
            (
                Instr::IntCmp {
                    op: op @ (CmpOp::Lt | CmpOp::Le),
                    dst,
                    a,
                    b,
                },
                Some(Instr::JumpIfFalse { cond, target }),
            ) if cond == dst => {
                let (Some(dst), Some(a), Some(b)) = (r16(*dst), r16(*a), r16(*b)) else {
                    continue;
                };
                CInstr::IntCmpJf {
                    le: *op == CmpOp::Le,
                    dst,
                    a,
                    b,
                    target: target.0,
                }
            }
            (Instr::Move { dst: d1, src: s1 }, Some(Instr::Move { dst: d2, src: s2 })) => {
                let (Some(d1), Some(s1), Some(d2), Some(s2)) =
                    (r16(*d1), r16(*s1), r16(*d2), r16(*s2))
                else {
                    continue;
                };
                CInstr::Move2 { d1, s1, d2, s2 }
            }
            _ => continue,
        };
        out[pc] = fused;
    }
    const_moves(code, consts, out, room);
    // A `LoadConst` that no fusion above replaced, of a small `Int` constant, becomes `LoadIntK` (1:1, same pc).
    for (pc, i) in code.iter().enumerate() {
        if let (Instr::LoadConst { dst, k }, CInstr::LoadConst { .. }) = (i, &out[pc]) {
            if let (Some(dst), Some(k)) = (r16(*dst), small(*k)) {
                out[pc] = CInstr::LoadIntK { dst, k };
            }
        }
    }
    // A `LoadConst` of the `Unit` constant that no fusion replaced becomes `LoadUnit`, or, when the next
    // instruction is an unfused `Move` of that register, `LoadUnitMove` (1:1 at `pc`; the `Move` stays at `pc + 1`).
    #[cfg(test)]
    let unit_off = !UNIT_FUSE.with(std::cell::Cell::get);
    #[cfg(not(test))]
    let unit_off = false;
    for pc in 0..code.len() {
        if unit_off {
            break;
        }
        let (Instr::LoadConst { dst, k }, CInstr::LoadConst { .. }) = (&code[pc], &out[pc]) else {
            continue;
        };
        if !matches!(consts.get(*k), Some(Const::Unit)) {
            continue;
        }
        out[pc] = match (code.get(pc + 1), out.get(pc + 1)) {
            (Some(Instr::Move { dst: d, src }), Some(CInstr::Move { .. })) if src == dst => {
                match (r16(*dst), r16(*d)) {
                    (Some(s), Some(d)) => CInstr::LoadUnitMove { s, d },
                    _ => CInstr::LoadUnit { dst: *dst },
                }
            }
            _ => CInstr::LoadUnit { dst: *dst },
        };
    }
    mark_regions(out);
}

/// Records in each marked move region entry the length of the run of verifier-proven scalar `Move`s that
/// starts there (each entry's original instruction must be a `Move` with `scalar_move_proven`; the run ends at the
/// first entry that is not `Move`-like or not proven). Linear in the function's length.
fn mark_proven_move_runs(
    v: &pura_bytecode::Verified<'_>,
    fi: u32,
    code: &[Instr],
    out: &mut [CInstr],
) {
    let mut run: u32 = 0;
    for pc in (0..out.len()).rev() {
        let proven = move_like(&out[pc]).is_some()
            && matches!(code.get(pc), Some(Instr::Move { .. }))
            && v.scalar_move_proven(fi, pc as u32);
        run = if proven { run.saturating_add(1) } else { 0 };
        if let CInstr::MoveR { proven: p, .. } = &mut out[pc] {
            *p = u16::try_from(run).unwrap_or(u16::MAX);
        }
    }
}

/// One `LoadConst` of a small `Int` in a function's entry prefix, as kept by [`const_moves`]: the register, its pc,
/// the constant, and whether the function writes the register anywhere else.
#[derive(Clone, Copy)]
struct ConstDef {
    reg: u32,
    pc: u32,
    k: i32,
    sole: bool,
}

/// Bytes of [`const_moves`]'s temporary per prefix definition (charged before it is allocated).
pub(crate) const CONST_DEF_BYTES: u64 = std::mem::size_of::<ConstDef>() as u64;

/// Load-time constant forwarding into `Move`s: a `Move dst, t` whose source register `t` provably holds the small
/// `Int` constant `k` at that pc becomes `LoadIntK dst, k` (1:1, same pc). Both are one simple instruction that charges
/// one step at its own pc and writes the inline `Int` `k` to `dst` (through the same register write); the `Move`'s
/// only other effect, the initialization fault of its read, cannot occur because `t` is initialized. The `LoadConst`
/// that defines `t` is unchanged. So every pc, step charge, error and its order is the original one.
///
/// `t` holds `k` at the `Move` when, in the function:
/// - every instruction is one whose register effects are exactly known: a simple scalar instruction, `LoadConst`,
///   `Move`, `Jump`, `JumpIfFalse`, `Return`, or a direct, native or indirect call (otherwise nothing is rewritten);
/// - `t` is written by exactly one instruction, a `LoadConst` of a small `Int` at pc `p` in the entry prefix — before
///   the first `Jump`/`JumpIfFalse`/`Return` and before the lowest jump target — so `p` runs exactly once per
///   activation, before every later pc;
/// - the `Move` is after `p`;
/// - `t` lies below the argument base of every direct and indirect call: a callee's window starts at its caller's
///   argument base and every deeper window above it, so no activation started from this one writes below that base;
///   a call result is written only to its destination (counted as a writer). A native call duplicates its arguments
///   and writes only its destination; a Pura function run by a native is pushed at the storage's extent, above this
///   frame's whole window.
///
/// A `Move2` fused at the pc before a rewritten `Move` is split back to its first part (the original `Move` at its
/// pc), so execution reaches the rewritten entry; its effects are unchanged. The temporary (one entry per prefix
/// definition) is charged against `room` before allocation; when it does not fit, nothing is rewritten.
fn const_moves(code: &[Instr], consts: &pura_bytecode::ConstPool, out: &mut [CInstr], room: u64) {
    use pura_bytecode::Const;
    #[cfg(test)]
    if CONST_MOVES_OFF.with(std::cell::Cell::get) {
        return;
    }
    let mut min_base = u32::MAX;
    let mut prefix_end = code.len();
    for (pc, i) in code.iter().enumerate() {
        match i {
            Instr::LoadConst { .. }
            | Instr::Move { .. }
            | Instr::IntArith { .. }
            | Instr::FloatArith { .. }
            | Instr::NegInt { .. }
            | Instr::NegFloat { .. }
            | Instr::Not { .. }
            | Instr::IntCmp { .. }
            | Instr::FloatCmp { .. }
            | Instr::BoolEq { .. } => {}
            Instr::Jump { target } | Instr::JumpIfFalse { target, .. } => {
                prefix_end = prefix_end.min(pc).min(target.0 as usize);
            }
            Instr::Return { .. } => prefix_end = prefix_end.min(pc),
            // A native call reads its argument window (by duplication) and writes only its destination (a writer);
            // a Pura function a native runs is pushed at the storage's extent, above this frame's window.
            Instr::CallNative { .. } => {}
            Instr::Call { base, .. } | Instr::CallIndirect { base, .. } => {
                min_base = min_base.min(base.0)
            }
            _ => return,
        }
    }
    let small_def = |i: &Instr| match *i {
        Instr::LoadConst { dst, k } if dst.0 < min_base => match consts.get(k) {
            Some(Const::Int(c)) => i32::try_from(*c).ok().map(|k| (dst.0, k)),
            _ => None,
        },
        _ => None,
    };
    let count = code[..prefix_end]
        .iter()
        .filter(|i| small_def(i).is_some())
        .count();
    let fits = (count as u64)
        .checked_mul(CONST_DEF_BYTES)
        .is_some_and(|b| b <= room);
    if count == 0 || !fits {
        return;
    }
    let mut defs: Vec<ConstDef> = Vec::new();
    if defs.try_reserve_exact(count).is_err() {
        return;
    }
    for (pc, i) in code[..prefix_end].iter().enumerate() {
        if let Some((reg, k)) = small_def(i) {
            // The verifier bounds a function's code below 2^22 instructions, so a pc fits a `u32`.
            let Ok(pc) = u32::try_from(pc) else { return };
            defs.push(ConstDef {
                reg,
                pc,
                k,
                sole: true,
            });
        }
    }
    defs.sort_unstable_by_key(|d| (d.reg, d.pc));
    let range = |defs: &[ConstDef], r: u32| {
        let lo = defs.partition_point(|d| d.reg < r);
        lo..lo + defs[lo..].partition_point(|d| d.reg == r)
    };
    // Every other writer of a listed register disqualifies it (two prefix definitions disqualify each other).
    for (pc, i) in code.iter().enumerate() {
        let Some((r, _)) = written(i, consts) else {
            continue;
        };
        let rg = range(&defs, r.0);
        for d in &mut defs[rg] {
            if d.pc as usize != pc {
                d.sole = false;
            }
        }
    }
    let mut rewritten = 0u64;
    for (q, i) in code.iter().enumerate() {
        let Instr::Move { dst, src } = *i else {
            continue;
        };
        let rg = range(&defs, src.0);
        let (Some(d), true) = (defs.get(rg.start).copied(), rg.len() == 1) else {
            continue;
        };
        let Ok(dst16) = u16::try_from(dst.0) else {
            continue;
        };
        if !d.sole || (d.pc as usize) >= q || move_like(&out[q]).is_none() {
            continue;
        }
        out[q] = CInstr::LoadIntK { dst: dst16, k: d.k };
        if let Some(CInstr::Move2 { d1, s1, .. }) = q.checked_sub(1).map(|p| out[p]) {
            out[q - 1] = CInstr::Move {
                dst: Reg(u32::from(d1)),
                src: Reg(u32::from(s1)),
            };
        }
        rewritten += 1;
    }
    #[cfg(test)]
    CONST_MOVES.with(|c| c.set(c.get() + rewritten));
    let _ = rewritten;
}

#[cfg(test)]
thread_local! {
    /// Test probe: `Move`s rewritten by [`const_moves`] on this thread.
    pub(crate) static CONST_MOVES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Test seam: turns [`const_moves`] off on this thread (the reference lowering for differential tests).
    pub(crate) static CONST_MOVES_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether a fast call's entry must walk the callee's non-argument registers inside the caller's own window
/// (`caller_n` registers) — the residue range `[base + argc, min(base + nregs, caller_n))` meets the caller's
/// reference-register set (`None`: unknown, walk). The part past the caller's window is decided at run time (only an
/// ancestor extending past the caller can own references there; see `ExecState::fast_enter`).
pub(crate) fn residues_flag(
    caller_n: u32,
    base: u32,
    argc: u16,
    nregs: u32,
    set: Option<RefSet<'_>>,
) -> bool {
    let lo = base.saturating_add(u32::from(argc));
    let end = base.saturating_add(nregs).min(caller_n);
    set.is_none_or(|s| s.members_in(lo, end.max(lo)).next().is_some())
}

/// Lowers `i` (instruction `pc` of function `func`), selecting the lean call/return forms where the
/// verifier's evidence proves the boundary checks redundant. Everything else is [`lower`].
fn lower_fast(
    module: &BytecodeModule,
    ctx: &crate::ext::LowerCtx<'_>,
    refsets: Option<&RefSets>,
    limits: &Limits,
    func: u32,
    pc: u32,
    i: &Instr,
) -> CInstr {
    let verified = ctx.verified();
    if let Some(e) = crate::ext::lower(module, ctx, func, i) {
        return e;
    }
    match *i {
        Instr::Call {
            func: callee,
            base,
            argc,
            dst,
            ref targs,
        } if targs.is_empty()
            && verified.boundary_proven(func, pc)
            && module.functions.get(callee.0 as usize).is_some_and(|c| {
                !c.is_generic()
                    && c.num_registers <= limits.max_frame_registers
                    && u32::from(argc) <= c.num_registers
            })
            && verified
                .closed_signature(callee)
                .is_some_and(|(ps, _)| ps.len() == usize::from(argc))
            && u16::try_from(base.0).is_ok()
            && u16::try_from(dst.0).is_ok() =>
        {
            let nregs = module.functions[callee.0 as usize].num_registers;
            // The caller registers the callee's non-argument registers cover inside the
            // caller's window, intersected with the caller's reference-register set (no set: assume references).
            // The part of the callee window past the caller's own window is decided at run time (`fast_enter`).
            let residues = residues_flag(
                module.functions[func as usize].num_registers,
                base.0,
                argc,
                nregs,
                refsets.map(|r| r.of(func)),
            );
            // A self call becomes an extension entry with the same operands: `a` = nregs,
            // `b` = base | argc << 16, `c` = dst, `x` = residues (in every mode; shadow builds re-check it).
            match crate::compact::ExtLabel::new(crate::ext::FAM_SELF) {
                Some(label) if callee.0 == func => CInstr::Ext {
                    label,
                    op: crate::ext::SLOT_SELF_CALL,
                    x: u8::from(residues),
                    a: Reg(nregs),
                    b: Reg(u32::from(base.0 as u16) | (u32::from(argc) << 16)),
                    c: Reg(u32::from(dst.0 as u16)),
                },
                _ => CInstr::CallFast {
                    func: callee,
                    nregs,
                    residues,
                    base: base.0 as u16,
                    argc,
                    dst: dst.0 as u16,
                },
            }
        }
        Instr::CallIndirect { base, argc, callee } => CInstr::CallIndirect {
            base,
            argc,
            callee,
            proven: verified.boundary_proven(func, pc),
        },
        Instr::Return { src }
            if !module.functions[func as usize].is_generic()
                && verified.boundary_proven(func, pc) =>
        {
            let f = &module.functions[func as usize];
            let refs =
                refsets.is_none_or(|r| r.of(func).members_in(0, f.num_registers).next().is_some());
            CInstr::ReturnFast { src, refs }
        }
        _ => lower(i),
    }
}

/// Whether `i` is a direct, non-generic call of a function whose declared return type is a scalar primitive.
fn scalar_call_result(i: &Instr, functions: &[pura_bytecode::FunctionChunk]) -> bool {
    use pura_bytecode::{PrimTy, TypeExpr};
    match i {
        Instr::Call { func, targs, .. } if targs.is_empty() => {
            functions.get(func.0 as usize).is_some_and(|f| {
                !f.is_generic()
                    && matches!(
                        f.ret_ty,
                        TypeExpr::Prim(PrimTy::Int | PrimTy::Float | PrimTy::Bool | PrimTy::Unit)
                    )
            })
        }
        _ => false,
    }
}

/// Test seam: the register `written` reports for `i` (any value kind).
#[cfg(test)]
pub(crate) fn written_reg_for_test(i: &Instr) -> Option<u32> {
    written(i, &pura_bytecode::ConstPool::default()).map(|(r, _)| r.0)
}

/// The register an instruction writes and whether the value written is always inline (`None`: writes no register).
fn written(i: &Instr, consts: &pura_bytecode::ConstPool) -> Option<(Reg, bool)> {
    use Instr as I;
    Some(match i {
        I::LoadConst { dst, k } => (
            *dst,
            !matches!(consts.get(*k), Some(pura_bytecode::Const::Str(_)) | None),
        ),
        I::IntArith { dst, .. }
        // Format 13: the bit operation's result is an `Int`.
        | I::IntBits { dst, .. }
        | I::FloatArith { dst, .. }
        | I::NegInt { dst, .. }
        | I::NegFloat { dst, .. }
        | I::Not { dst, .. }
        | I::IntCmp { dst, .. }
        | I::FloatCmp { dst, .. }
        | I::BoolEq { dst, .. }
        | I::StrEq { dst, .. }
        | I::CompositeEq { dst, .. }
        | I::ValueEq { dst, .. }
        | I::ValueCmp { dst, .. }
        | I::GetTag { dst, .. }
        // Format v8: a length is an `Int`; a weak reference owns nothing.
        | I::Len { dst, .. }
        // Format 10: a key operation's result is a `Bool` (`Unit` for `List.push`).
        | I::CollKey { dst, .. }
        | I::MakeWeak { dst, .. } => (*dst, true),
        // Format 11: a map match writes an inline scalar to its destination (on its `Some` edge only).
        I::MapMatch { dst: Some(d), .. } => (*d, true),
        I::MapMatch { dst: None, .. } => return None,
        I::Move { dst, .. }
        | I::Call { dst, .. }
        | I::CallNative { dst, .. }
        | I::NewRecord { dst, .. }
        | I::GetField { dst, .. }
        | I::NewEnum { dst, .. }
        | I::GetPayload { dst, .. }
        | I::MakeFunc { dst, .. }
        | I::MakeClosure { dst, .. }
        | I::GetCapture { dst, .. }
        | I::UpvalOpen { dst, .. }
        | I::GetUpval { dst, .. }
        | I::CellNew { dst, .. }
        | I::CellGet { dst, .. }
        | I::LoadSelf { dst }
        | I::CleanupRun { dst, .. }
        | I::ErrAppend { dst, .. }
        | I::CollNew { dst, .. }
        | I::IndexGet { dst, .. }
        | I::Upgrade { dst, .. }
        | I::CallNativeT { dst, .. }
        // The first destination of an iteration step (the second: `written_second`).
        | I::IterNext { dst, .. } => (*dst, false),
        // An iteration state holds the collection reference in its first register (position and generation
        // snapshot are inline).
        I::IterInit { state, .. } => (*state, false),
        // Copy-on-write stores a fresh composite into its target register.
        I::SetField { target, .. } => (*target, false),
        // The result of an indirect call is written to its argument base.
        I::CallIndirect { base, .. } => (*base, false),
        I::Jump { .. }
        | I::JumpIfFalse { .. }
        | I::Return { .. }
        | I::MatchDispatch { .. }
        | I::CellSet { .. }
        // Format v9: `SetUpval` writes a register of the declaring frame, of that register's own element type (a write
        // the declaring function's own code already accounts for); closing moves nothing into a register.
        | I::UpvalClose { .. }
        | I::SetUpval { .. }
        | I::CleanupPushClosure { .. }
        | I::CleanupPushDispose { .. }
        | I::CollExtend { .. }
        | I::IndexSet { .. }
        | I::MapSetInt { .. } => return None,
    })
}

/// The second register an instruction may write a reference to (format v8: an enumerate or entries iteration step's
/// second destination).
fn written_second(i: &Instr) -> Option<Reg> {
    match i {
        Instr::IterNext { dst2, .. } => *dst2,
        _ => None,
    }
}

impl RefSets {
    #[cfg(test)]
    pub(crate) fn build(
        module: &BytecodeModule,
        limits: &Limits,
        already: &mut u64,
    ) -> Result<RefSets, VmError> {
        Self::build_with_evidence(module, None, limits, already)
    }

    pub(crate) fn build_verified(
        module: &BytecodeModule,
        verified: &pura_bytecode::Verified,
        limits: &Limits,
        already: &mut u64,
    ) -> Result<RefSets, VmError> {
        Self::build_with_evidence(module, Some(verified), limits, already)
    }

    /// Derives every function's set, after charging its bytes (4 per listed destination of a non-inline instruction —
    /// bounded by the function's instruction count — plus an 8-byte entry per function and one more) against
    /// `max_decoded_bytes` with checked arithmetic, before any allocation. The charge counts destinations before
    /// deduplication (an upper bound of what is kept), so it is exact on the allocation reserved.
    ///
    /// # Errors
    /// [`VmError::DecodedBytesExceeded`] or [`VmError::HeapStorageUnavailable`]; nothing stays allocated.
    fn build_with_evidence(
        module: &BytecodeModule,
        verified: Option<&pura_bytecode::Verified>,
        limits: &Limits,
        already: &mut u64,
    ) -> Result<RefSets, VmError> {
        let funcs = module.functions.len() as u64;
        // Parameters are members only when their declared type may hold a reference (non-scalar, or generic):
        // every argument is type-checked against the declared parameter types at entry (or proven by verifier
        // evidence — the shadow check validates), so a scalar-typed parameter holds an inline value until a listed
        // destination overwrites it. The prefix count is 0; reference-capable parameters are listed explicitly.
        let np = |_f: &pura_bytecode::FunctionChunk| 0u32;
        fn dests<'m>(
            f: &'m pura_bytecode::FunctionChunk,
            consts: &'m pura_bytecode::ConstPool,
            functions: &'m [pura_bytecode::FunctionChunk],
            verified: Option<&'m pura_bytecode::Verified>,
            fi: u32,
            p: u32,
        ) -> impl Iterator<Item = u32> + 'm {
            let ref_params = (0..u32::from(f.arity).min(f.num_registers)).filter(move |k| {
                f.is_generic()
                    || !matches!(
                        f.params_ty.get(*k as usize),
                        Some(pura_bytecode::TypeExpr::Prim(
                            pura_bytecode::PrimTy::Int
                                | pura_bytecode::PrimTy::Float
                                | pura_bytecode::PrimTy::Bool
                                | pura_bytecode::PrimTy::Unit
                        ))
                    )
            });
            ref_params
                .chain(f.code.iter().enumerate().filter_map(move |(pc, i)| {
                    match written(i, consts) {
                        // A direct, non-generic call whose callee declares a scalar return writes an inline value (the
                        // result is the callee's checked return value — type-compared unless proven by verifier evidence,
                        // the same trust as every other typed register; validated by the shadow check).
                        Some((d, false)) if scalar_call_result(i, functions) => {
                            let _ = d;
                            None
                        }
                        // A reachable Move whose source has a concrete scalar type in the verifier's joined state cannot
                        // materialize a heap reference. Every unproved Move remains conservative; any other non-scalar
                        // writer to the same destination is still listed and survives deduplication.
                        Some((_, false))
                            if matches!(i, Instr::Move { .. })
                                && verified
                                    .is_some_and(|v| v.scalar_move_proven(fi, pc as u32)) =>
                        {
                            None
                        }
                        // A `GetUpval` of a non-generic function whose capture slot's element type is a
                        // scalar primitive writes an inline value. The verifier types the destination by that element
                        // type (`cap_tys`), and an upvalue holds a value of its element type for its whole life: the
                        // open register by `check_open_registers`/`check_open_write`, the closed cell by the `SetUpval`
                        // and `UpvalClose` type checks. Any other writer of the same register is still listed. Shadow
                        // builds assert the property at every frame release, as for the scalar-`Move` exclusion.
                        Some((_, false))
                            if match i {
                                Instr::GetUpval { idx, .. } => {
                                    !f.is_generic()
                                        && f.captures.get(usize::from(*idx)).is_some_and(|c| {
                                            c.kind == pura_bytecode::CaptureKind::Cell
                                                && matches!(
                                                    c.ty,
                                                    pura_bytecode::TypeExpr::Prim(
                                                        pura_bytecode::PrimTy::Int
                                                            | pura_bytecode::PrimTy::Float
                                                            | pura_bytecode::PrimTy::Bool
                                                            | pura_bytecode::PrimTy::Unit
                                                    )
                                                )
                                        })
                                }
                                _ => false,
                            } =>
                        {
                            None
                        }
                        Some((d, false)) if d.0 >= p && d.0 < f.num_registers => Some(d.0),
                        _ => None,
                    }
                }))
                .chain(
                    f.code
                        .iter()
                        .filter_map(written_second)
                        .filter(move |d| d.0 >= p && d.0 < f.num_registers)
                        .map(|d| d.0),
                )
        }
        let nlisted: u64 = module
            .functions
            .iter()
            .enumerate()
            .map(|(fi, f)| {
                dests(
                    f,
                    &module.consts,
                    &module.functions,
                    verified,
                    fi as u32,
                    np(f),
                )
                .count() as u64
            })
            .sum();
        let total = nlisted
            .checked_mul(4)
            .and_then(|b| b.checked_add(funcs.checked_add(1)?.checked_mul(8)?))
            .and_then(|b| already.checked_add(b))
            .filter(|t| *t <= limits.max_decoded_bytes)
            .ok_or(VmError::DecodedBytesExceeded {
                max: limits.max_decoded_bytes,
            })?;
        let nlisted = usize::try_from(nlisted).map_err(|_| VmError::HeapStorageUnavailable)?;
        let mut regs: Vec<u32> = Vec::new();
        let mut starts: Vec<(u32, u32)> = Vec::new();
        regs.try_reserve_exact(crate::exec::prep_len(nlisted))
            .map_err(|_| VmError::HeapStorageUnavailable)?;
        starts
            .try_reserve_exact(crate::exec::prep_len(module.functions.len() + 1))
            .map_err(|_| VmError::HeapStorageUnavailable)?;
        for (fi, f) in module.functions.iter().enumerate() {
            let s = regs.len();
            starts.push((
                u32::try_from(s).map_err(|_| VmError::HeapStorageUnavailable)?,
                np(f),
            ));
            regs.extend(dests(
                f,
                &module.consts,
                &module.functions,
                verified,
                fi as u32,
                np(f),
            ));
            regs[s..].sort_unstable();
            // Deduplicate in place within this function's segment (no allocation).
            let mut w = s;
            for r in s..regs.len() {
                if w == s || regs[w - 1] != regs[r] {
                    regs[w] = regs[r];
                    w += 1;
                }
            }
            regs.truncate(w);
        }
        starts.push((
            u32::try_from(regs.len()).map_err(|_| VmError::HeapStorageUnavailable)?,
            0,
        ));
        *already = total;
        Ok(RefSets { regs, starts })
    }

    /// Function `f`'s set.
    #[inline]
    pub(crate) fn of(&self, f: u32) -> RefSet<'_> {
        let (s, params) = self.starts[f as usize];
        let e = self.starts[f as usize + 1].0;
        RefSet {
            params,
            listed: &self.regs[s as usize..e as usize],
        }
    }
}
