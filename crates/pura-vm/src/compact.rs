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
}

/// The compact instruction size (verified on the real compiled type).
pub(crate) const CINSTR_BYTES: usize = 16;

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
        CInstr::Move { dst, src } | CInstr::MoveR { dst, src } => Some((dst, src)),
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
                *e = CInstr::MoveR { dst, src };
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

    fn mark(&mut self) {
        self.0 |= Self::CONTAINED;
    }
}

/// Whether the simple loop stops at `e` for something other than an extension operation: a call, a return or an
/// instruction of the general dispatch. Exhaustive on purpose (no wildcard): a new entry does not compile until it is
/// classified here.
fn leaves_simple_loop(e: &CInstr) -> bool {
    match e {
        CInstr::Call { .. }
        | CInstr::CallFast { .. }
        | CInstr::ReturnFast { .. }
        | CInstr::CallIndirect { .. }
        | CInstr::Return { .. }
        | CInstr::General => true,
        CInstr::NewRecK { .. }
        | CInstr::LoadConst { .. }
        | CInstr::LoadIntK { .. }
        | CInstr::LoadIntKR { .. }
        | CInstr::Move { .. }
        | CInstr::MoveR { .. }
        | CInstr::IntArith { .. }
        | CInstr::IntAdd { .. }
        | CInstr::IntSub { .. }
        | CInstr::IntLt { .. }
        | CInstr::IntLe { .. }
        | CInstr::FloatArith { .. }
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
        | CInstr::Move2 { .. }
        | CInstr::Ext { .. } => false,
    }
}

/// The target of the jump an entry may take (a fused compare-and-jump included).
fn jump_target(e: &CInstr) -> Option<u32> {
    match *e {
        CInstr::Jump { target } | CInstr::JumpIfFalse { target, .. } => Some(target.0),
        CInstr::IntCmpKJf { target, .. } | CInstr::IntCmpJf { target, .. } => Some(target),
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
        if let CInstr::Ext { label, .. } = e {
            label.mark();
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
    if !out.iter().any(|e| matches!(e, CInstr::Ext { .. })) {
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
    for (pc, e) in out.iter().enumerate() {
        if leaves_simple_loop(e) {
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
        Instr::FloatArith { op, dst, a, b } => CInstr::FloatArith { op, dst, a, b },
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
        Instr::CallIndirect { base, argc, callee } => CInstr::CallIndirect { base, argc, callee },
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
        | Instr::IterInit { .. }
        | Instr::IterNext { .. }
        | Instr::MakeWeak { .. }
        | Instr::Upgrade { .. }
        | Instr::CallNativeT { .. } => CInstr::General,
    }
}

/// The run's compact code: every function's stream, concatenated, with each function's start (one entry per pc).
#[derive(Debug)]
pub(crate) struct CompactCode {
    flat: Vec<CInstr>,
    /// `starts[f]..starts[f + 1]` is function `f`'s stream (`functions + 1` entries).
    starts: Vec<u32>,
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
            if ctx.is_some() {
                fuse(&f.code, &module.consts, &mut flat[start..]);
                // The retained stream is charged in full above (`total`); the pass's temporary must fit in what
                // the limit leaves beyond it.
                mark_contained_loops(
                    &mut flat[start..],
                    limits.max_decoded_bytes.saturating_sub(total),
                );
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
/// destination of a `LoadConst` of a string. Inline-result instructions: `IntArith`, `FloatArith`, `NegInt`,
/// `NegFloat`, `Not`, `IntCmp`, `FloatCmp`, `BoolEq`, `StrEq`, `CompositeEq`, `ValueEq`, `ValueCmp`, `GetTag`,
/// `LoadConst` of a non-string. Exclusions apply per writer, not per register: an excluded writer only stops
/// contributing its destination, and the register stays a member if any other writer of it may write a reference.
///
/// **Trust dependency:** the scalar-parameter and scalar-call-result exclusions rely on the
/// boundary type checks; where positive verifier evidence elides a comparison in release builds, they rely on the
/// deep-typing trust assumption (as every evidence-elided check does). A violation would leak (never free twice or
/// use after free) a reference; debug and `shadow-evidence` builds assert the property on every frame release. The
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

/// Replaces the entry at the start of each fusable sequence by its superinstruction. The
/// other entries are unchanged, so a jump into the middle of a sequence runs the original instructions.
fn fuse(code: &[Instr], consts: &pura_bytecode::ConstPool, out: &mut [CInstr]) {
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
    // A `LoadConst` that no fusion above replaced, of a small `Int` constant, becomes `LoadIntK` (1:1, same pc).
    for (pc, i) in code.iter().enumerate() {
        if let (Instr::LoadConst { dst, k }, CInstr::LoadConst { .. }) = (i, &out[pc]) {
            if let (Some(dst), Some(k)) = (r16(*dst), small(*k)) {
                out[pc] = CInstr::LoadIntK { dst, k };
            }
        }
    }
    mark_regions(out);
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
            CInstr::CallFast {
                func: callee,
                nregs,
                residues,
                base: base.0 as u16,
                argc,
                dst: dst.0 as u16,
            }
        }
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

/// The register an instruction writes and whether the value written is always inline (`None`: writes no register).
fn written(i: &Instr, consts: &pura_bytecode::ConstPool) -> Option<(Reg, bool)> {
    use Instr as I;
    Some(match i {
        I::LoadConst { dst, k } => (
            *dst,
            !matches!(consts.get(*k), Some(pura_bytecode::Const::Str(_)) | None),
        ),
        I::IntArith { dst, .. }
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
        | I::MakeWeak { dst, .. } => (*dst, true),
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
        | I::CleanupPushClosure { .. }
        | I::CleanupPushDispose { .. }
        | I::CollExtend { .. }
        | I::IndexSet { .. } => return None,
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
