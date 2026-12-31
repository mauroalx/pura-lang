//! Call frames and execution state.
//!
//! A run keeps its frames' registers in one register storage (a vector of slots), each frame owning the contiguous
//! window `[base, base + size)` in call order; a frame record holds the window's position and the activation's state.
//! Every frame is admitted (size, call depth, aggregate of active registers) before its window is reserved, and the
//! window is released before its record when the frame returns. Registers are reached only through views of the top
//! frame's window. See [`ExecState`] for the storage's growth and reclamation policy.

use std::rc::Rc;

use pura_bytecode::{ClosedArg, FuncIdx, Reg, ValTy};

use crate::error::VmError;
use crate::limits::Limits;
use crate::value::{HObj, Heap, Slot, TypeEnvs, Value};

/// One function activation record (a compact 40-byte record with no drop glue). Its registers are the window
/// `[base, base + size)` of the run's register storage ([`ExecState`]); they are reached only through [`FrameRef`] /
/// [`FrameMut`], which hold exactly that window. The rare per-activation state — a generic type environment, a called
/// function value, a cleanup frame kind — lives in the run's LIFO auxiliary table (`FrameExt`), referenced by `ext`;
/// an ordinary direct call of a non-generic function has none and pushes nothing there.
#[derive(Clone, Copy, Debug)]
pub struct Frame {
    pub(crate) func: FuncIdx,
    /// The number of registers of this frame (the length of its window).
    size: u32,
    /// The caller register that receives this frame's return value.
    pub(crate) return_dst: Reg,
    /// v7: the register storage's length when this frame was pushed, restored when it is released. With overlapping
    /// windows a callee's window starts at its caller's argument window and may end below the storage's end (inside its
    /// caller's window, or an earlier frame's), so the storage end is not the top frame's end. At most
    /// `max_total_registers` (`<= 2^27`), so it fits a `u32`.
    prev_len: u32,
    /// The index in the run's cleanup stack where this frame's cleanup entries begin (v6): the frame's entries are
    /// `cleanups[cleanup_base..]` while it is the top frame. At most `max_cleanup_entries` (a `u32`).
    cleanup_base: u32,
    /// The index of this activation's auxiliary entry, or [`NO_EXT`]. Auxiliary entries are pushed and popped with
    /// their frames (LIFO), so a frame's entry is always the last one while it is the top frame.
    ext: u32,
    /// The first slot of this frame's window in the run's register storage.
    base: usize,
    pub(crate) pc: usize,
}

/// `Frame::ext` of an activation without auxiliary state.
const NO_EXT: u32 = u32::MAX;

/// `Frame::ext` tag: the activation *borrows* its callee value from the caller's register at the
/// absolute storage index in the low 31 bits, instead of holding an owned reference in the auxiliary table. Used only
/// when that register lies below the callee's window (`callee < base` in the caller), where nothing can write it while
/// the activation exists: the caller does not run, and every deeper window starts at or above the callee's base. The
/// storage index stays valid across storage reallocation. Such an activation has no type environment and is
/// `Ordinary`; ending it releases nothing. An auxiliary index has the bit clear; `NO_EXT` has it set (and is not a
/// valid storage index: storage indices are below `max_total_registers <= 2^27`).
const BORROWED: u32 = 1 << 31;

/// The rare per-activation state, in the run's LIFO auxiliary table.
#[derive(Debug)]
pub(crate) struct FrameExt {
    /// This activation's generic type environment: the concrete canonical type argument of each of the function's type
    /// parameters (`Param(k)` ↦ `tenv[k]`), resolved by the caller at the call site, or carried by the function value
    /// called (`None` for a non-generic function). Immutable and reference-counted: shared, never copied.
    tenv: Option<Rc<Vec<ClosedArg>>>,
    /// The function value this activation was called through (`CallIndirect`, cleanup closures): an owned heap
    /// reference held by the activation — a root, never a heap edge — released when the frame ends. For a closure
    /// body it is the closure instance whose captures `GetCapture` reads and which `LoadSelf` yields.
    callee: Option<Value>,
    /// What kind of activation this is (v6): an ordinary call, or a cleanup closure being run.
    kind: FrameKind,
}

impl FrameExt {
    /// The auxiliary entry of an activation, or `None` when it has no rare state (an ordinary, non-generic, direct
    /// call).
    fn new(
        tenv: Option<Rc<Vec<ClosedArg>>>,
        callee: Option<Value>,
        kind: FrameKind,
    ) -> Option<Self> {
        if tenv.is_none() && callee.is_none() && matches!(kind, FrameKind::Ordinary) {
            None
        } else {
            Some(FrameExt { tenv, callee, kind })
        }
    }
}

/// The kind of every activation without an auxiliary entry.
const ORDINARY: &FrameKind = &FrameKind::Ordinary;

/// The kind of an activation (v6).
#[derive(Clone, Debug)]
pub enum FrameKind {
    /// An ordinary call.
    Ordinary,
    /// A cleanup closure run by `CleanupRun` on the normal path: its result goes to the caller's `return_dst`; `ctx`
    /// is the in-flight `Error` recorded as context if this cleanup raises a controlled panic.
    CleanupNormal {
        ctx: Option<Rc<crate::resources::ErrorObj>>,
    },
    /// A cleanup closure run while unwinding after a controlled panic: its result is recorded in the report.
    CleanupUnwind,
}

/// One registered cleanup entry of a frame (v6).
#[derive(Debug)]
pub enum CleanupEntry {
    /// A cleanup closure (built inside the entry; never in a register): an owned heap reference (a root).
    Closure(Value),
    /// The disposal of a native handle through its catalog disposer.
    Dispose {
        handle: crate::resources::Handle,
        disposer: u32,
        fallible: bool,
    },
}

impl Frame {
    /// This activation's function.
    #[must_use]
    pub fn func(&self) -> FuncIdx {
        self.func
    }

    /// The index of this activation's next instruction.
    #[must_use]
    pub fn pc(&self) -> usize {
        self.pc
    }
}

/// A frame with shared access to its register window (exactly `[base, base + size)` of the run's storage: a register
/// index outside the window is not reachable through it).
pub struct FrameRef<'a> {
    rec: &'a Frame,
    regs: &'a [Slot],
    /// The run's auxiliary table (this frame's entry, if any, is `aux[rec.ext]`).
    aux: &'a [FrameExt],
    pub(crate) heap: &'a Heap,
}

/// A frame with exclusive access to its register window (as [`FrameRef`]).
pub struct FrameMut<'a> {
    rec: &'a mut Frame,
    regs: &'a mut [Slot],
    /// The storage below this window: where a borrowed callee lives (see [`BORROWED`]) and where the registers of the
    /// open upvalues this activation's closure reads and writes live (format v9; written only through an open upvalue).
    below: &'a mut [Slot],
    /// The run's auxiliary table (read-only through a frame view).
    aux: &'a [FrameExt],
    /// The run's heap: every register overwrite releases the old value through it.
    pub(crate) heap: &'a mut Heap,
}

/// The auxiliary entry of `rec` in `aux`, if it has one.
#[inline]
fn ext_of<'a>(rec: &Frame, aux: &'a [FrameExt]) -> Option<&'a FrameExt> {
    if rec.ext & BORROWED != 0 {
        None
    } else {
        Some(&aux[rec.ext as usize])
    }
}

/// The callee value of the activation `rec`: owned in its auxiliary entry, or borrowed from the caller's register in
/// `below` (a borrowed slot that does not hold a value — impossible by the borrowing invariant — is an integrity fault,
/// never `None`).
fn callee_of<'a>(
    rec: &Frame,
    aux: &'a [FrameExt],
    below: &'a [Slot],
) -> Result<Option<&'a Value>, VmError> {
    let ext = rec.ext;
    if ext & BORROWED == 0 {
        return Ok(aux[ext as usize].callee.as_ref());
    }
    if ext == NO_EXT {
        return Ok(None);
    }
    match below.get((ext & !BORROWED) as usize) {
        Some(Slot::Value(v)) => Ok(Some(v)),
        _ => Err(VmError::HeapIntegrity),
    }
}

macro_rules! frame_view_ext {
    ($t:ident) => {
        impl $t<'_> {
            /// This activation's type environment (`None` for a non-generic function).
            #[must_use]
            pub(crate) fn tenv(&self) -> Option<&Rc<Vec<ClosedArg>>> {
                ext_of(self.rec, self.aux).and_then(|e| e.tenv.as_ref())
            }

            /// This activation's type environment as a slice (empty for a non-generic function).
            #[must_use]
            pub fn tenv_slice(&self) -> &[ClosedArg] {
                self.tenv().map_or(&[], |t| t.as_slice())
            }

            /// What kind of activation this is.
            #[must_use]
            pub fn kind(&self) -> &FrameKind {
                ext_of(self.rec, self.aux).map_or(ORDINARY, |e| &e.kind)
            }
        }
    };
}
frame_view_ext!(FrameRef);
frame_view_ext!(FrameMut);

impl std::ops::Deref for FrameRef<'_> {
    type Target = Frame;
    fn deref(&self) -> &Frame {
        self.rec
    }
}

impl std::ops::Deref for FrameMut<'_> {
    type Target = Frame;
    fn deref(&self) -> &Frame {
        self.rec
    }
}

impl std::ops::DerefMut for FrameMut<'_> {
    fn deref_mut(&mut self) -> &mut Frame {
        self.rec
    }
}

fn uninit(func: FuncIdx, reg: Reg, pc: u32) -> VmError {
    VmError::UninitializedRegister {
        func: func.0,
        pc,
        reg: reg.0,
    }
}

/// The type error for `v` (its type read through the heap; a stale or foreign handle is a heap integrity error).
fn type_error_of(func: FuncIdx, pc: u32, expected: ValTy, v: &Value, heap: &Heap) -> VmError {
    match v.ty(heap) {
        Ok(found) => type_error(func, pc, expected, found),
        Err(_) => VmError::HeapIntegrity,
    }
}

fn type_error(func: FuncIdx, pc: u32, expected: ValTy, found: ValTy) -> VmError {
    VmError::TypeError {
        func: func.0,
        pc,
        expected,
        found,
    }
}

/// The fixed length of a frame's typed window (`Win::lo`): registers `0..WIN` of every frame are reachable through a
/// `[Slot; WIN]` view, so an operand proven below `WIN` at load time indexes it with no bounds check.
pub(crate) const WIN: usize = 256;

/// The register storage: a vector whose physical length is its logical length plus a permanent tail of [`WIN`] slots
/// (once a frame has been entered). The tail owns nothing; it exists so that the window of the top frame always spans
/// `WIN` physical slots. Every reader sees only the logical slots ([`std::ops::Deref`]); growth reserves the tail
/// fallibly before changing anything (as the plain vector did for the logical slots).
#[derive(Default, Debug)]
pub(crate) struct Storage {
    v: Vec<Slot>,
    /// The logical length (`v.len() - WIN` once the tail exists, 0 before): one load for every logical view.
    len: usize,
}

impl Storage {
    #[inline]
    fn logical_len(&self) -> usize {
        debug_assert_eq!(self.len, self.v.len().saturating_sub(WIN));
        self.len
    }

    /// The logical capacity (the physical capacity less the tail).
    pub(crate) fn capacity(&self) -> usize {
        self.v.capacity().saturating_sub(WIN)
    }

    /// Reserves room for `additional` more logical slots and the tail (fallible, before any change).
    fn try_reserve_logical(&mut self, additional: usize) -> Result<(), ()> {
        let need = self
            .logical_len()
            .checked_add(additional)
            .and_then(|n| n.checked_add(WIN))
            .ok_or(())?;
        let have = self.v.len();
        try_reserve(&mut self.v, need.saturating_sub(have))
    }

    /// Replaces the vector by one of logical capacity `target` holding the same slots (fallible; unchanged on failure).
    fn try_shrink_to(&mut self, target: usize) -> Result<(), ()> {
        let mut smaller: Vec<Slot> = Vec::new();
        try_reserve(&mut smaller, target.checked_add(WIN).ok_or(())?)?;
        smaller.append(&mut self.v);
        self.v = smaller;
        Ok(())
    }

    /// Establishes the tail (first use only); within the capacity reserved by `try_reserve_logical`.
    #[inline]
    fn ensure_tail(&mut self) {
        if self.v.len() < WIN {
            self.v.resize_with(WIN, || Slot::Uninitialized);
        }
    }

    /// Appends one logical slot (the first tail slot, which owns nothing, takes the value; the tail is restored).
    fn push(&mut self, s: Slot) {
        self.ensure_tail();
        let n = self.logical_len();
        self.v[n] = s;
        self.v.push(Slot::Uninitialized);
        self.len = n + 1;
    }

    /// Sets the logical length to `n`. New logical slots are fresh (`f()`), including those taken from the tail;
    /// shrinking keeps the removed slots as tail (they must own nothing, as for the plain vector's truncation).
    fn resize_with(&mut self, n: usize, mut f: impl FnMut() -> Slot) {
        self.ensure_tail();
        let len = self.logical_len();
        if n > len {
            for s in &mut self.v[len..(len + WIN).min(n)] {
                *s = f();
            }
        }
        self.v.resize_with(n + WIN, || Slot::Uninitialized);
        if n > len + WIN {
            for s in &mut self.v[len + WIN..n] {
                *s = f();
            }
        }
        self.len = n;
    }

    /// Truncates the logical length to `n` (no effect if it is already at most `n`).
    fn truncate(&mut self, n: usize) {
        if n < self.logical_len() {
            self.v.truncate(n + WIN);
            self.len = n;
        }
    }

    /// The physical slots (logical slots then the tail): only for building the top frame's window.
    #[inline(always)]
    fn phys_mut(&mut self) -> &mut [Slot] {
        &mut self.v
    }
}

impl std::ops::Deref for Storage {
    type Target = [Slot];
    #[inline(always)]
    fn deref(&self) -> &[Slot] {
        let n = self.logical_len();
        &self.v[..n]
    }
}

impl std::ops::DerefMut for Storage {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut [Slot] {
        let n = self.logical_len();
        &mut self.v[..n]
    }
}

impl IntoIterator for Storage {
    type Item = Slot;
    type IntoIter = std::vec::IntoIter<Slot>;
    fn into_iter(self) -> Self::IntoIter {
        self.v.into_iter()
    }
}

/// Reads a register of a window, requiring it to be initialized (defense in depth).
#[inline]
fn read_slot(func: FuncIdx, regs: &[Slot], reg: Reg, pc: u32) -> Result<&Value, VmError> {
    match regs.get(reg.0 as usize) {
        Some(Slot::Value(v)) => Ok(v),
        _ => Err(uninit(func, reg, pc)),
    }
}

macro_rules! typed_reads {
    () => {
        /// Reads a register, requiring it to be initialized (defense in depth).
        ///
        /// # Errors
        /// [`VmError::UninitializedRegister`] if the slot is uninitialized or outside the frame's window (the
        /// verifier forbids this on reachable paths; checked anyway).
        #[inline]
        pub fn read(&self, reg: Reg, pc: u32) -> Result<&Value, VmError> {
            read_slot(self.rec.func, self.regs, reg, pc)
        }

        /// The error of a failed typed read (out of line: the fast path is one tag test).
        #[cold]
        #[inline(never)]
        fn read_fail(&self, reg: Reg, pc: u32, expected: ValTy) -> VmError {
            match self.read(reg, pc) {
                Err(e) => e,
                Ok(v) => type_error_of(self.rec.func, pc, expected, v, self.heap),
            }
        }

        /// Reads an `Int`, or a controlled [`VmError::TypeError`] if the tag is not `Int`.
        #[inline(always)]
        pub fn read_int(&self, reg: Reg, pc: u32) -> Result<i64, VmError> {
            match self.regs.get(reg.0 as usize) {
                Some(Slot::Value(Value::Int(x))) => Ok(*x),
                _ => Err(self.read_fail(reg, pc, ValTy::Int)),
            }
        }

        /// Reads a `Float`, or a controlled [`VmError::TypeError`].
        #[inline(always)]
        pub fn read_float(&self, reg: Reg, pc: u32) -> Result<f64, VmError> {
            match self.regs.get(reg.0 as usize) {
                Some(Slot::Value(Value::Float(x))) => Ok(*x),
                _ => Err(self.read_fail(reg, pc, ValTy::Float)),
            }
        }

        /// Reads a `Bool`, or a controlled [`VmError::TypeError`].
        #[inline(always)]
        pub fn read_bool(&self, reg: Reg, pc: u32) -> Result<bool, VmError> {
            match self.regs.get(reg.0 as usize) {
                Some(Slot::Value(Value::Bool(x))) => Ok(*x),
                _ => Err(self.read_fail(reg, pc, ValTy::Bool)),
            }
        }

        /// Reads a `Str` (cloning the cheap `Rc`), or a controlled [`VmError::TypeError`].
        pub fn read_str(&self, reg: Reg, pc: u32) -> Result<Rc<str>, VmError> {
            let v = self.read(reg, pc)?;
            v.as_str(self.heap)
                .cloned()
                .ok_or_else(|| type_error_of(self.rec.func, pc, ValTy::Str, v, self.heap))
        }
    };
}

impl FrameRef<'_> {
    typed_reads!();

    /// The argument window `[base, base + argc)` of a call, every register checked initialized (in index order: the
    /// first uninitialized or out-of-window register is the error, exactly as reading them one by one).
    ///
    /// # Errors
    /// [`VmError::UninitializedRegister`].
    #[inline]
    pub(crate) fn arg_window(&self, base: Reg, argc: u16, pc: u32) -> Result<&[Slot], VmError> {
        let start = base.0 as usize;
        if let Some(w) = self.regs.get(start..start + usize::from(argc)) {
            if w.iter().all(Slot::is_initialized) {
                return Ok(w);
            }
        }
        Err(self.arg_window_fail(base, argc, pc))
    }

    #[cold]
    #[inline(never)]
    fn arg_window_fail(&self, base: Reg, argc: u16, pc: u32) -> VmError {
        for i in 0..u32::from(argc) {
            if let Err(e) = self.read(Reg(base.0 + i), pc) {
                return e;
            }
        }
        unreachable!("arg_window fails only with an uninitialized register")
    }
}

impl FrameMut<'_> {
    /// A new owned reference to a register's value (`+1` for a heap object; scalars are copied), requiring the register
    /// initialized. A count overflow or an invalid handle is a heap integrity error (defense in depth).
    #[inline]
    /// Checks that each of the `n` registers from `base` holds a value whose heap reference (if any) is live — the
    /// checks a duplication would make — without changing anything. Lending the window (see `take_checked`) happens
    /// only after this succeeds, so a failed check leaves every register untouched.
    ///
    /// # Errors
    /// [`VmError::UninitializedRegister`] for the first uninitialized register; [`VmError::HeapIntegrity`] for the
    /// first stale reference (as `dup_reg` reports it).
    pub(crate) fn check_window(&self, base: Reg, n: u32, pc: u32) -> Result<(), VmError> {
        for i in 0..n {
            if let Value::Obj(h) = read_slot(self.rec.func, self.regs, Reg(base.0 + i), pc)? {
                self.heap.index_of(h).map_err(|_| VmError::HeapIntegrity)?;
            }
        }
        Ok(())
    }

    /// Moves the value out of `reg` (checked by [`FrameMut::check_window`]), leaving it uninitialized until
    /// [`FrameMut::put_back`] restores it (no reference count changes).
    pub(crate) fn take_checked(&mut self, reg: Reg) -> Value {
        match std::mem::replace(&mut self.regs[reg.0 as usize], Slot::Uninitialized) {
            Slot::Value(v) => v,
            Slot::Uninitialized => unreachable!("the window was checked"),
        }
    }

    /// Restores a value taken by [`FrameMut::take_checked`] into its (uninitialized) register.
    pub(crate) fn put_back(&mut self, reg: Reg, v: Value) {
        let slot = &mut self.regs[reg.0 as usize];
        debug_assert!(
            matches!(slot, Slot::Uninitialized),
            "put_back into an initialized register"
        );
        *slot = Slot::Value(v);
    }

    pub(crate) fn dup_reg(&mut self, reg: Reg, pc: u32) -> Result<Value, VmError> {
        let v = read_slot(self.rec.func, self.regs, reg, pc)?;
        v.dup(self.heap).map_err(|_| VmError::HeapIntegrity)
    }

    /// New owned references to `regs`, in order (fallible capacity first; a failure releases what was taken).
    pub(crate) fn dup_regs(&mut self, regs: &[Reg], pc: u32) -> Result<Vec<Value>, VmError> {
        let mut out: Vec<Value> = Vec::new();
        out.try_reserve_exact(regs.len())
            .map_err(|_| VmError::HeapStorageUnavailable)?;
        for r in regs {
            match self.dup_reg(*r, pc) {
                Ok(x) => out.push(x),
                Err(e) => {
                    for x in out {
                        x.release(self.heap);
                    }
                    return Err(e);
                }
            }
        }
        Ok(out)
    }

    /// A new owned reference to field `i` of the composite in `reg` (`Err(true)`: not a composite; `Err(false)`: index
    /// out of range), for `GetField`/`GetPayload`. A heap fault is a `VmError`.
    #[inline]
    pub(crate) fn dup_field_of(
        &mut self,
        reg: Reg,
        i: usize,
        pc: u32,
    ) -> Result<Result<Value, bool>, VmError> {
        let v = read_slot(self.rec.func, self.regs, reg, pc)?;
        // The composite is resolved (handle validated: generation and payload) once: kind, index range and an inline
        // field are read from that one resolution. Only a heap-valued field resolves it again, inside the heap's own
        // `dup_child`, which validates the parent and the child for the duplication (handles stay in the heap module).
        // Outcomes are those of the separate checks: an unresolvable handle or a non-composite is `Err(true)`, as
        // `as_composite` reported it.
        let Value::Obj(h) = v else {
            return Ok(Err(true));
        };
        match self.heap.get(h) {
            Ok(crate::value::HObj::Comp { fields, .. }) => match fields.get(i) {
                None => return Ok(Err(false)),
                Some(f) => {
                    if let Some(x) = f.inline_copy() {
                        return Ok(Ok(x));
                    }
                }
            },
            _ => return Ok(Err(true)),
        }
        match crate::value::dup_field(v, i, self.heap) {
            Some(Ok(x)) => Ok(Ok(x)),
            Some(Err(_)) => Err(VmError::HeapIntegrity),
            None => Ok(Err(false)),
        }
    }

    /// `SetField`: stores a new owned reference to `value`'s content into field `i` of the composite in `target`, with
    /// value semantics — in place when the composite is uniquely owned, otherwise a copy (copy-on-write) written back to
    /// `target`. The new value is duplicated first, so a self-store sees a shared object and copies (no cycle). Every
    /// failure leaves the registers and counts unchanged (the duplicated value is released). `Err(true)`: not a
    /// composite; `Err(false)`: index out of range.
    pub(crate) fn set_field(
        &mut self,
        target: Reg,
        i: usize,
        value: Reg,
        pc: u32,
        limits: &Limits,
    ) -> Result<Result<(), bool>, VmError> {
        let newval = self.dup_reg(value, pc)?;
        let t = match read_slot(self.rec.func, self.regs, target, pc) {
            Ok(t) => t,
            Err(e) => {
                newval.release(self.heap);
                return Err(e);
            }
        };
        let n = match t.as_composite(self.heap) {
            None => {
                newval.release(self.heap);
                return Ok(Err(true));
            }
            Some((_, _, fields)) => fields.len(),
        };
        if i >= n {
            newval.release(self.heap);
            return Ok(Err(false));
        }
        let Value::Obj(h) = t else {
            unreachable!("composites are heap objects")
        };
        if let Ok(Some(crate::value::HObj::Comp { fields, .. })) = self.heap.get_unique_mut(h) {
            // Uniquely owned: in place; the old field value is released after the new one is stored.
            let old = std::mem::replace(&mut fields[i], newval);
            old.release(self.heap);
            return Ok(Ok(()));
        }
        // Shared: copy every other field (duplicated), store the new value, allocate, write back to `target`.
        let mut copy: Vec<Value> = Vec::new();
        if copy.try_reserve_exact(n).is_err() {
            newval.release(self.heap);
            return Err(VmError::HeapStorageUnavailable);
        }
        let (type_idx, variant) = match t.as_composite(self.heap) {
            Some((ti, var, _)) => (ti, var),
            None => unreachable!("checked above"),
        };
        let mut newval = Some(newval);
        for k in 0..n {
            if k == i {
                copy.push(newval.take().expect("stored once"));
                continue;
            }
            match crate::value::dup_field(t, k, self.heap) {
                Some(Ok(x)) => copy.push(x),
                _ => {
                    for x in copy {
                        x.release(self.heap);
                    }
                    if let Some(nv) = newval {
                        nv.release(self.heap);
                    }
                    return Err(VmError::HeapIntegrity);
                }
            }
        }
        let fresh = crate::value::alloc_or_release(
            self.heap,
            crate::value::HObj::Comp {
                type_idx,
                variant,
                fields: copy,
            },
        )
        .map_err(|e| VmError::from_heap(e, limits))?;
        self.write(target, fresh);
        Ok(Ok(()))
    }

    /// A new owned reference to the content of the cell in `cell` (`None`: not a cell).
    pub(crate) fn cell_get(&mut self, cell: Reg, pc: u32) -> Result<Option<Value>, VmError> {
        let c = read_slot(self.rec.func, self.regs, cell, pc)?;
        let Value::Obj(h) = c else { return Ok(None) };
        let ci = self.heap.index_of(h).map_err(|_| VmError::HeapIntegrity)?;
        cell_content_at(self.heap, ci, self.below, self.regs, self.rec.base)
    }

    /// Stores `v` into the cell in `cell`; `Ok(Ok(old))` gives the previous content to release, `Ok(Err(v))` gives `v`
    /// back when `cell` is not a cell.
    pub(crate) fn cell_set(
        &mut self,
        cell: Reg,
        v: Value,
        pc: u32,
    ) -> Result<Result<Value, Value>, VmError> {
        let c = match read_slot(self.rec.func, self.regs, cell, pc) {
            Ok(c) => c,
            Err(e) => {
                v.release(self.heap);
                return Err(e);
            }
        };
        let Value::Obj(h) = c else { return Ok(Err(v)) };
        // An open upvalue's index is read first (the handle lives in this window), then the write goes through the
        // register slices; the previous value is released there, so the caller receives `Unit` to release.
        let open = match self.heap.get(h) {
            Ok(HObj::OpenCell(i)) => Some(*i as usize),
            _ => None,
        };
        match open {
            Some(i) => {
                let base = self.rec.base;
                upval_store(self.heap, i, v, self.below, self.regs, base)?;
                Ok(Ok(Value::Unit))
            }
            None => Ok(crate::value::cell_set(c, v, self.heap)),
        }
    }

    /// `GetUpval` (format v9): a new owned reference to the content of the upvalue in capture slot `i` of the active
    /// closure — the declaring frame's register while it is open, its closed content otherwise. `Ok(None)`: the slot
    /// does not hold a cell (excluded by verification).
    pub(crate) fn upval_get(&mut self, i: usize) -> Result<Option<Value>, VmError> {
        let ci = self.capture_cell(i)?;
        cell_content_at(self.heap, ci, self.below, self.regs, self.rec.base)
    }

    /// `SetUpval` (format v9): stores `v` (owned) into the upvalue in capture slot `i` of the active closure — into the
    /// declaring frame's register while it is open, into its closed content otherwise; the previous value is released.
    /// `Ok(Err(v))` gives `v` back when the slot does not hold a cell (excluded by verification).
    pub(crate) fn upval_set(&mut self, i: usize, v: Value) -> Result<Result<(), Value>, VmError> {
        let ci = match self.capture_cell(i) {
            Ok(ci) => ci,
            Err(e) => {
                v.release(self.heap);
                return Err(e);
            }
        };
        let open = match self.heap.get_at(ci) {
            Some(HObj::OpenCell(r)) => Some(*r as usize),
            Some(HObj::Cell(_)) => None,
            _ => return Ok(Err(v)),
        };
        if let Some(r) = open {
            let base = self.rec.base;
            return upval_store(self.heap, r, v, self.below, self.regs, base).map(Ok);
        }
        let old = match self.heap.get_at_mut(ci) {
            Some(HObj::Cell(c)) => std::mem::replace(c, v),
            _ => return Ok(Err(v)),
        };
        old.release(self.heap);
        Ok(Ok(()))
    }

    /// The heap slot index of the cell in capture slot `i` of the active closure (validated). A callee that is not a
    /// closure, an out-of-range slot or a slot without a cell: a heap integrity error (excluded by verification).
    fn capture_cell(&self, i: usize) -> Result<u32, VmError> {
        let Some(Value::Obj(clo)) = callee_of(self.rec, self.aux, &*self.below)? else {
            return Err(VmError::HeapIntegrity);
        };
        self.heap
            .child_index(clo, |p| match p {
                HObj::Closure { caps, .. } => match caps.get(i) {
                    Some(Value::Obj(c)) => Some(c),
                    _ => None,
                },
                _ => None,
            })
            .map_err(|_| VmError::HeapIntegrity)
    }

    /// A new owned reference to this activation's callee value (`None` for a direct call of a plain function).
    pub(crate) fn dup_callee(&mut self) -> Result<Option<Value>, VmError> {
        match callee_of(self.rec, self.aux, &*self.below)? {
            None => Ok(None),
            Some(c) => c
                .dup(self.heap)
                .map(Some)
                .map_err(|_| VmError::HeapIntegrity),
        }
    }

    /// A new owned reference to capture `i` of this activation's closure (`None`: no closure or out of range).
    pub(crate) fn dup_capture(&mut self, i: usize) -> Result<Option<Value>, VmError> {
        match callee_of(self.rec, self.aux, &*self.below)? {
            None => Ok(None),
            Some(c) => match crate::value::capture_get(c, i, self.heap) {
                Some(Ok(v)) => Ok(Some(v)),
                Some(Err(_)) => Err(VmError::HeapIntegrity),
                None => Ok(None),
            },
        }
    }

    /// Allocates `payload` and stores it in `dst` (the old value released); a refusal releases the payload's handles.
    #[inline]
    pub(crate) fn alloc_into(
        &mut self,
        dst: Reg,
        payload: crate::value::HObj,
        limits: &Limits,
    ) -> Result<(), VmError> {
        let v = crate::value::alloc_or_release(self.heap, payload)
            .map_err(|e| VmError::from_heap(e, limits))?;
        self.write(dst, v);
        Ok(())
    }
}

/// Compile-time guard of the scalar `forget` shortcuts (`store!` — used by `FrameMut::write` and the typed scalar
/// writes — and the argument copy of `enter_call`): they are sound only while neither `Value` nor `Slot` has a `Drop`
/// impl of its own (the forgotten values are then scalars or uninitialized slots, which own nothing). Adding such an impl makes the two impls below overlap, so the crate no
/// longer compiles until the shortcuts are revisited.
#[allow(dead_code)]
trait ForgetShortcutsNeedNoDropImpl {}
#[allow(drop_bounds)]
impl<T: Drop> ForgetShortcutsNeedNoDropImpl for T {}
impl ForgetShortcutsNeedNoDropImpl for Value {}
impl ForgetShortcutsNeedNoDropImpl for Slot {}

/// Compile-time guard: values and slots carry no drop glue in release builds; ownership ends only through the heap.
#[cfg(not(debug_assertions))]
const _: () = assert!(!std::mem::needs_drop::<Value>() && !std::mem::needs_drop::<Slot>());

/// Overwrites a register slot with a value (never with `Uninitialized`: the macro takes a `Value`, so a write cannot
/// create an uninitialized register). The new value is always stored directly in the register (built in place — a
/// macro, not a function taking the new slot by value, so the compiler does not assemble it in a temporary). When the
/// old content owns nothing (uninitialized or a plain scalar — [`Slot::owns_nothing`], one tag comparison) it is
/// forgotten (no drop glue); otherwise it is moved out first and dropped after the store, out of line (same order as
/// before: the new value is stored, then the old one is released; no drop can observe the frame).
macro_rules! store {
    ($heap:expr, $slot:expr, $value:expr) => {{
        let slot: &mut Slot = $slot;
        if slot.owns_nothing() {
            *slot = Slot::Value($value); // owns nothing: a plain store (no copy of the old value, no release)
        } else {
            release_owned($heap, std::mem::replace(slot, Slot::Value($value)));
        }
    }};
}

/// Drops a register's former value that owns something, out of line. Marked cold for code placement and register
/// allocation only: the release is unchanged and runs whenever the slot owned something, but the hot scalar paths of
/// the simple-instruction loop do not keep their loop state in memory to serve this call.
#[cold]
#[inline(never)]
pub(crate) fn release_owned(heap: &mut Heap, old: Slot) {
    if let Slot::Value(v) = old {
        v.release(heap);
    }
}

#[cfg(test)]
thread_local! {
    /// Path evidence (format v9): upvalues closed `(by UpvalClose, by a frame exit, by the run's teardown)`.
    pub(crate) static UPVAL_CLOSES: std::cell::Cell<(u64, u64, u64)> = const { std::cell::Cell::new((0, 0, 0)) };
}

/// The register at absolute storage index `i`, seen from a frame whose window `regs` starts at `base` with the storage
/// below it in `below` (format v9: the register of an open upvalue). `None`: out of both (a broken invariant).
/// A scalar upvalue content, carried in registers from the lookup to the typed window write.
#[derive(Clone, Copy)]
pub(crate) enum UpScalar {
    Int(i64),
    Float(f64),
    Bool(bool),
}

/// The open-upvalue read as one straight-line lookup with the same validated steps as
/// [`FrameMut::capture_cell`] + [`cell_content_at`] (callee decode, closure handle → slot with brand and generation,
/// `Closure` payload, capture bounds, cell handle → slot with brand and generation, `OpenCell` payload, register below
/// the window holding a value) but without `Result` plumbing, out-of-line calls or a second validation of the cell slot.
/// Any other outcome (closed upvalue, heap content, register at or above `below.len()`, any integrity failure) is
/// `None`: the caller runs the unchanged general body.
#[inline(always)]
fn open_upval_scalar(
    rec: &Frame,
    aux: &[FrameExt],
    below: &[Slot],
    heap: &Heap,
    i: usize,
) -> Option<UpScalar> {
    let Ok(Some(Value::Obj(clo))) = callee_of(rec, aux, below) else {
        return None;
    };
    let ci = heap
        .child_index(clo, |p| match p {
            HObj::Closure { caps, .. } => match caps.get(i) {
                Some(Value::Obj(c)) => Some(c),
                _ => None,
            },
            _ => None,
        })
        .ok()?;
    let Some(HObj::OpenCell(r)) = heap.get_at(ci) else {
        return None;
    };
    match below.get(*r as usize)? {
        Slot::Value(Value::Int(x)) => Some(UpScalar::Int(*x)),
        Slot::Value(Value::Float(x)) => Some(UpScalar::Float(*x)),
        Slot::Value(Value::Bool(x)) => Some(UpScalar::Bool(*x)),
        _ => None,
    }
}

fn abs_slot<'s>(
    i: usize,
    below: &'s mut [Slot],
    regs: &'s mut [Slot],
    base: usize,
) -> Option<&'s mut Slot> {
    if i < base {
        below.get_mut(i)
    } else {
        regs.get_mut(i - base)
    }
}

/// A new owned reference to the content of the cell or upvalue at heap slot `ci`: for an open upvalue, a copy of the
/// declaring frame's register (absolute index; see [`abs_slot`]); for a closed one or a cell, a copy of its content.
/// `Ok(None)`: not a cell. A register that is not a value, or out of the storage: a heap integrity error.
fn cell_content_at(
    heap: &mut Heap,
    ci: u32,
    below: &mut [Slot],
    regs: &mut [Slot],
    base: usize,
) -> Result<Option<Value>, VmError> {
    let r = match heap.get_at(ci) {
        Some(HObj::OpenCell(r)) => *r as usize,
        Some(HObj::Cell(c)) => {
            if let Some(x) = c.inline_copy() {
                return Ok(Some(x));
            }
            return heap
                .dup_child_at(ci, |p| match p {
                    HObj::Cell(Value::Obj(c)) => Some(c),
                    _ => None,
                })
                .map(|h| Some(Value::Obj(h)))
                .map_err(|_| VmError::HeapIntegrity);
        }
        Some(_) => return Ok(None),
        None => return Err(VmError::HeapIntegrity),
    };
    match abs_slot(r, below, regs, base) {
        Some(Slot::Value(v)) => v.dup(heap).map(Some).map_err(|_| VmError::HeapIntegrity),
        _ => Err(VmError::HeapIntegrity),
    }
}

/// Stores `v` (owned) into the register of an open upvalue (absolute index `r`), releasing its previous value. The
/// register must hold a value (an open upvalue's register is initialized for as long as it is open); otherwise `v` is
/// released and the result is a heap integrity error.
fn upval_store(
    heap: &mut Heap,
    r: usize,
    v: Value,
    below: &mut [Slot],
    regs: &mut [Slot],
    base: usize,
) -> Result<(), VmError> {
    match abs_slot(r, below, regs, base) {
        Some(slot @ Slot::Value(_)) => {
            let old = std::mem::replace(slot, Slot::Value(v));
            release_owned(heap, old);
            Ok(())
        }
        _ => {
            v.release(heap);
            Err(VmError::HeapIntegrity)
        }
    }
}

impl FrameMut<'_> {
    typed_reads!();

    /// The heap object handle in register `reg` together with the heap (disjoint borrows), for an operation on the
    /// object that does not take a new reference to it. Not a heap reference: an integrity fault.
    /// The values of `argc` (1 or 2) argument registers from `base` and the heap, borrowed together (the second is
    /// `None` when `argc` is 1). An uninitialized register is the controlled fault.
    /// Two registers (anywhere in the frame) and the heap, read checked (an uninitialized register is the
    /// controlled fault at `pc`).
    pub(crate) fn reg_pair_and_heap(
        &mut self,
        a: Reg,
        b: Reg,
        pc: u32,
    ) -> Result<(&Value, Option<&Value>, &mut Heap), VmError> {
        let x = read_slot(self.rec.func, self.regs, a, pc)?;
        let y = read_slot(self.rec.func, self.regs, b, pc)?;
        Ok((x, Some(y), &mut *self.heap))
    }

    pub(crate) fn args2_and_heap(
        &mut self,
        base: Reg,
        argc: u8,
        pc: u32,
    ) -> Result<(&Value, Option<&Value>, &mut Heap), VmError> {
        let a = read_slot(self.rec.func, self.regs, base, pc)?;
        let b = if argc >= 2 {
            Some(read_slot(self.rec.func, self.regs, Reg(base.0 + 1), pc)?)
        } else {
            None
        };
        Ok((a, b, &mut *self.heap))
    }

    /// The values of the registers `ra` and, when given, `rb` (read in that order) and the heap, borrowed together: the
    /// two operands of a collection member operation, from a native window (`rb` = `ra + 1`) or from two named
    /// registers (`CollKey`). An uninitialized register is the controlled fault.
    pub(crate) fn regs2_and_heap(
        &mut self,
        ra: Reg,
        rb: Option<Reg>,
        pc: u32,
    ) -> Result<(&Value, Option<&Value>, &mut Heap), VmError> {
        let a = read_slot(self.rec.func, self.regs, ra, pc)?;
        let b = match rb {
            Some(r) => Some(read_slot(self.rec.func, self.regs, r, pc)?),
            None => None,
        };
        Ok((a, b, &mut *self.heap))
    }

    /// The handle in `coll`, the value in `key` (borrowed, not duplicated) and the heap, together. The key is read first
    /// (as a duplication read it), then the collection.
    pub(crate) fn coll_key_and_heap(
        &mut self,
        coll: Reg,
        key: Reg,
        pc: u32,
    ) -> Result<(&crate::rheap::Handle, &Value, &mut Heap), VmError> {
        let k = read_slot(self.rec.func, self.regs, key, pc)?;
        match read_slot(self.rec.func, self.regs, coll, pc)? {
            Value::Obj(h) => Ok((h, k, &mut *self.heap)),
            _ => Err(VmError::HeapIntegrity),
        }
    }

    /// The inline element `coll[key]` when `coll` holds a `List`, `key` holds an in-range `Int` and the element is an inline
    /// value; `None` otherwise (the caller then runs the full operation, which reports every error in its order). Pure:
    /// reads only, so falling back after `None` repeats no effect.
    #[inline]
    pub(crate) fn list_get_inline(&self, coll: Reg, key: Reg) -> Option<Value> {
        let (Some(Slot::Value(Value::Obj(h))), Some(Slot::Value(Value::Int(i)))) = (
            self.regs.get(coll.0 as usize),
            self.regs.get(key.0 as usize),
        ) else {
            return None;
        };
        match self.heap.get(h) {
            Ok(crate::value::HObj::List { items, .. }) => {
                items.get(usize::try_from(*i).ok()?)?.inline_copy()
            }
            _ => None,
        }
    }

    pub(crate) fn obj_and_heap(
        &mut self,
        reg: Reg,
        pc: u32,
    ) -> Result<(&crate::rheap::Handle, &mut Heap), VmError> {
        match read_slot(self.rec.func, self.regs, reg, pc)? {
            Value::Obj(h) => Ok((h, &mut *self.heap)),
            _ => Err(VmError::HeapIntegrity),
        }
    }

    /// Writes (materializes / substitutes) a value into a register of this frame's window (a register outside the
    /// window is ignored). Any previous value in the slot is dropped (its `Rc` released) deterministically.
    #[inline]
    pub fn write(&mut self, reg: Reg, value: Value) {
        if let Some(slot) = self.regs.get_mut(reg.0 as usize) {
            store!(self.heap, slot, value);
        } else {
            // Outside the window (impossible for verified code): the write is ignored and the value it owned is
            // released immediately — never lost.
            value.release(self.heap);
        }
    }

    /// Writes an `Int` (see [`store`]: a direct store unless the register held a value that owns something).
    #[inline]
    pub(crate) fn write_int(&mut self, reg: Reg, value: i64) {
        if let Some(slot) = self.regs.get_mut(reg.0 as usize) {
            // Same type: only the payload changes (one store, the tag is already right).
            if let Slot::Value(Value::Int(x)) = slot {
                *x = value;
            } else {
                store!(self.heap, slot, Value::Int(value));
            }
        }
    }

    /// Writes a `Float` (see [`store`]).
    #[inline]
    pub(crate) fn write_float(&mut self, reg: Reg, value: f64) {
        if let Some(slot) = self.regs.get_mut(reg.0 as usize) {
            // Same type: only the payload changes (one store, the tag is already right).
            if let Slot::Value(Value::Float(x)) = slot {
                *x = value;
            } else {
                store!(self.heap, slot, Value::Float(value));
            }
        }
    }

    /// Writes `Unit` (see [`store`]; the simple loop's `Move`/`LoadConst` of a `Unit`).
    #[inline]
    pub(crate) fn write_unit(&mut self, reg: Reg) {
        if let Some(slot) = self.regs.get_mut(reg.0 as usize) {
            if !matches!(slot, Slot::Value(Value::Unit)) {
                store!(self.heap, slot, Value::Unit);
            }
        }
    }

    /// Writes a `Bool` (see [`store`]).
    #[inline]
    pub(crate) fn write_bool(&mut self, reg: Reg, value: bool) {
        if let Some(slot) = self.regs.get_mut(reg.0 as usize) {
            // Same type: only the payload changes (one store, the tag is already right).
            if let Slot::Value(Value::Bool(x)) = slot {
                *x = value;
            } else {
                store!(self.heap, slot, Value::Bool(value));
            }
        }
    }
}

/// The simple loop's register access (`exec::run_window`). Two views implement it:
/// - [`HotFrame`], for a frame of at most [`WIN`] registers: its operands index a `[Slot; WIN]` array view with the
///   index reduced modulo `WIN`, so the access needs no length check. The verifier bounds every register operand and
///   argument window of a function by its `num_registers`, which is the frame's size, so a proven operand is below the
///   size and below `WIN` and the reduction is the identity: the frame reaches only its own registers;
/// - [`FrameMut`], for a larger frame: every access is the checked one.
///
/// Everything else the loop does on the frame (reference moves, field access, constants) goes through
/// [`WinFrame::plain`], a checked [`FrameMut`] over exactly the frame's registers.
pub(crate) trait WinFrame: std::ops::DerefMut<Target = Frame> {
    fn w_read(&self, reg: Reg, pc: u32) -> Result<&Value, VmError>;
    fn w_read_int(&self, reg: Reg, pc: u32) -> Result<i64, VmError>;
    fn w_read_float(&self, reg: Reg, pc: u32) -> Result<f64, VmError>;
    fn w_read_bool(&self, reg: Reg, pc: u32) -> Result<bool, VmError>;
    fn w_write_int(&mut self, reg: Reg, value: i64);
    fn w_write_float(&mut self, reg: Reg, value: f64);
    fn w_write_bool(&mut self, reg: Reg, value: bool);
    /// Writes `Unit`.
    fn w_write_unit(&mut self, reg: Reg);
    /// The checked view of exactly this frame's registers.
    fn plain(&mut self) -> FrameMut<'_>;
    /// Whether the frame has no type environment.
    fn w_no_tenv(&self) -> bool;
    /// Whether the heap's integrity latch is set (the loop's check point at backward jumps and exits).
    fn w_fault(&self) -> bool;
    /// The scalar content of the active closure's upvalue `i` when it is open, its register lies below
    /// this window and holds an `Int`, `Float` or `Bool`; `None` in every other case (the caller then runs the general
    /// `GetUpval` body, which reproduces every error). Reads only; latches exactly as the general path's lookups do.
    fn w_open_upval_scalar(&self, i: usize) -> Option<UpScalar>;
}

impl WinFrame for FrameMut<'_> {
    #[inline(always)]
    fn w_read(&self, reg: Reg, pc: u32) -> Result<&Value, VmError> {
        self.read(reg, pc)
    }
    #[inline(always)]
    fn w_read_int(&self, reg: Reg, pc: u32) -> Result<i64, VmError> {
        self.read_int(reg, pc)
    }
    #[inline(always)]
    fn w_read_float(&self, reg: Reg, pc: u32) -> Result<f64, VmError> {
        self.read_float(reg, pc)
    }
    #[inline(always)]
    fn w_read_bool(&self, reg: Reg, pc: u32) -> Result<bool, VmError> {
        self.read_bool(reg, pc)
    }
    #[inline(always)]
    fn w_write_int(&mut self, reg: Reg, value: i64) {
        self.write_int(reg, value);
    }
    #[inline(always)]
    fn w_write_float(&mut self, reg: Reg, value: f64) {
        self.write_float(reg, value);
    }
    #[inline(always)]
    fn w_write_bool(&mut self, reg: Reg, value: bool) {
        self.write_bool(reg, value);
    }
    #[inline(always)]
    fn w_write_unit(&mut self, reg: Reg) {
        self.write_unit(reg);
    }
    #[inline(always)]
    fn plain(&mut self) -> FrameMut<'_> {
        FrameMut {
            rec: &mut *self.rec,
            regs: &mut *self.regs,
            below: &mut *self.below,
            aux: self.aux,
            heap: &mut *self.heap,
        }
    }
    #[inline(always)]
    fn w_no_tenv(&self) -> bool {
        self.tenv().is_none()
    }
    #[inline(always)]
    fn w_fault(&self) -> bool {
        self.heap.fault()
    }
    #[inline(always)]
    fn w_open_upval_scalar(&self, i: usize) -> Option<UpScalar> {
        open_upval_scalar(self.rec, self.aux, &*self.below, &*self.heap, i)
    }
}

/// The simple loop's view of the top frame (see [`ExecState::top_view_and_steps`]).
pub(crate) enum TopView<'a> {
    /// A frame of at most [`WIN`] registers: the typed view.
    Hot(HotFrame<'a>),
    /// A larger frame: the checked view.
    Big(FrameMut<'a>),
}

/// The simple loop's view of a frame of at most [`WIN`] registers (see [`WinFrame`]): `lo` = the physical slots
/// `base .. base + WIN` (the frame's registers, then, for a frame smaller than `WIN`, slots that are not its own and
/// that only the reduced index of a proven operand could name — which the verifier excludes). Built once per window
/// entry ([`ExecState::top_hot_and_steps`]); the general path never builds it.
pub(crate) struct HotFrame<'a> {
    rec: &'a mut Frame,
    lo: &'a mut [Slot; WIN],
    size: usize,
    below: &'a mut [Slot],
    aux: &'a [FrameExt],
    heap: &'a mut Heap,
}

/// The window over the whole register storage. The simple loop runs the top frame through a [`HotFrame`]
/// built from it ([`HotSwitch::sw_view`]: `base`/`size` of the top frame, one split and one chunk check); a load-time-proven
/// call or return that needs no storage growth, no record growth and no residue walk changes the top frame here
/// (`base`, `size` and the frame record), after which the loop builds the next view. Every other case leaves the loop
/// toward the driver's arm exactly as before. The storage never grows while this exists (`rlen` is its logical length):
/// a call whose window would pass it is not eligible, so the physical slice stays valid.
/// No cached copy of the top frame's position: it is read from the top record (the only copy), and the
/// storage's logical length from the physical slice (`len - WIN`).
pub(crate) struct HotSwitch<'s> {
    phys: &'s mut [Slot],
    stack: &'s mut Vec<Frame>,
    /// The auxiliary table and the heap (the eager switch state also builds the top frame's view).
    aux: &'s [FrameExt],
    heap: &'s mut Heap,
    logical_active: &'s mut u64,
    extent: &'s mut usize,
    /// The cleanup stack: constant while the loop runs (no instruction of the loop registers or runs a cleanup).
    cleanups: &'s [CleanupEntry],
    upvals: &'s [(u32, crate::rheap::Handle)],
    /// The admission bound of an in-loop self call: a call is switched only with fewer than `admit` records
    /// on the stack. `min(record capacity, max_call_depth)` when the window's entry proved the facts the commit's
    /// remaining checks need (see [`ExecState::hot_switch`]), else 0 (no call is switched; the driver runs each one).
    admit: usize,
    /// `max_total_registers` (the aggregate-register bound of an in-loop self call).
    reg_max: u64,
}

impl HotSwitch<'_> {
    /// The storage's logical length (the physical slice keeps `WIN` tail slots past it).
    #[inline(always)]
    fn rlen(&self) -> usize {
        self.phys.len() - WIN
    }

    /// The switch window's view of the top frame (at most `WIN` registers), from the base and size the caller holds
    /// (handed over by the switch that made it the top frame, or read once at the window's entry).
    #[inline(always)]
    pub(crate) fn sw_view_at(&mut self, base: usize, size: usize) -> SwFrame<'_> {
        let rec = self
            .stack
            .last_mut()
            .expect("non-empty stack while running");
        debug_assert_eq!((rec.base, rec.size as usize), (base, size));
        debug_assert!(size <= WIN);
        let (below, rest) = self.phys.split_at_mut(base);
        let (lo, _) = rest
            .split_first_chunk_mut::<WIN>()
            .expect("the storage keeps WIN slots past its logical end");
        SwFrame {
            rec,
            lo,
            size,
            below,
            aux: self.aux,
            heap: &mut *self.heap,
        }
    }

    /// The top frame, read-only (the shadow re-checks of the switch window run on it).
    #[cfg(any(debug_assertions, feature = "shadow-evidence"))]
    pub(crate) fn top_ref(&self) -> FrameRef<'_> {
        let rec = self.stack.last().expect("non-empty stack while running");
        FrameRef {
            rec,
            regs: &self.phys[rec.base..rec.base + rec.size as usize],
            aux: self.aux,
            heap: &*self.heap,
        }
    }

    /// The top frame's base, size and pc (read from its record once, at the switch window's entry).
    #[inline(always)]
    pub(crate) fn top_pos(&self) -> (usize, usize, usize) {
        let rec = self.stack.last().expect("non-empty stack while running");
        (rec.base, rec.size as usize, rec.pc)
    }

    /// The top frame's function and pc (checks only).
    #[cfg(any(test, debug_assertions, feature = "shadow-evidence"))]
    pub(crate) fn top_func_pc(&self) -> (u32, usize) {
        let rec = self.stack.last().expect("non-empty stack while running");
        (rec.func.0, rec.pc)
    }

    /// Whether a self `CallFast` (callee `func` of `num_registers`, arguments at `arg_base`) can run here: the top frame
    /// runs `func` (only a self call switches), no residue release (`residues` false and no ancestor window
    /// past the caller's end), a callee of at most `WIN` registers, its window inside the current storage (no growth) and
    /// room for one more record (no record growth). Pure: nothing is charged, checked or changed. Returns the
    /// record count the commit uses (read once here).
    #[inline(always)]
    /// Also the call's limits, as eligibility: fewer than `admit` records (call depth and record capacity in
    /// one comparison; the u32 ranges proven at the window's entry) and the aggregate registers within `reg_max`. A call
    /// that fails one of them is not switched (the driver's arm runs it and raises its error, if any, in its order).
    /// `logical_active <= reg_max <= u64::MAX / 2` holds while the loop runs (entry proof, then every switched call
    /// keeps the total within `reg_max`), so the sum cannot overflow.
    pub(crate) fn call_plan(
        &self,
        func: FuncIdx,
        num_registers: u32,
        arg_base: Reg,
        residues: bool,
    ) -> Option<CallPlan> {
        let n = self.stack.len();
        let top = self.stack.last().expect("a running frame");
        let caller_end = top.base + top.size as usize;
        let end = top.base + arg_base.0 as usize + num_registers as usize;
        debug_assert!(*self.logical_active <= self.reg_max && self.reg_max <= u64::MAX / 2);
        let total = *self.logical_active + u64::from(num_registers);
        let shape = top.func == func
            && !residues
            && num_registers as usize <= WIN
            && end <= self.rlen()
            && *self.extent <= caller_end;
        let within = n < self.admit && total <= self.reg_max;
        // (test probe: not counting the record-capacity case, which was not eligible before either)
        #[cfg(test)]
        if shape && !within && n < self.stack.capacity() {
            ADMISSION_LIMIT_LEAVES.with(|c| c.set(c.get() + 1));
        }
        (shape && within).then_some(CallPlan { n, total })
    }

    /// The eligible `CallFast` after its charges: the caller's pc advanced, then [`ExecState::fast_enter`]'s
    /// effects in its order (push; extent). Returns the new top frame's base (its record holds the same).
    /// No failure path: `fast_enter`'s checks (call depth, aggregate registers, the extent's and the cleanup
    /// base's `u32` ranges) all pass for a call [`Self::call_plan`] admitted (depth and registers by the plan; the two
    /// ranges by the window's entry proof: the cleanup stack is constant while the loop runs, and the extent stays at
    /// most `max(extent at entry, logical length)`, both checked there to fit a `u32`).
    #[inline(always)]
    pub(crate) fn call_commit_base(
        &mut self,
        plan: CallPlan,
        func: FuncIdx,
        num_registers: u32,
        return_dst: Reg,
        arg_base: Reg,
    ) -> usize {
        let n = plan.n;
        debug_assert_eq!(n, self.stack.len());
        let top = self.stack.last_mut().expect("a running frame");
        top.pc += 1;
        let base = top.base + arg_base.0 as usize;
        let total = plan.total;
        let end = base + num_registers as usize;
        debug_assert!(end <= self.rlen() && n < self.stack.capacity() && n < self.admit);
        debug_assert!(
            *self.extent <= u32::MAX as usize && self.cleanups.len() <= u32::MAX as usize
        );
        // Proven at the window's entry (see above): neither conversion truncates.
        let prev_len_u32 = *self.extent as u32;
        let cleanup_base = self.cleanups.len() as u32;
        *self.logical_active = total;
        self.stack.push(Frame {
            func,
            size: num_registers,
            return_dst,
            prev_len: prev_len_u32,
            cleanup_base,
            ext: NO_EXT,
            base,
            pc: 0,
        });
        *self.extent = (*self.extent).max(end);
        base
    }

    /// Whether a `ReturnFast` of register `src` (with `refs` false) can run here: the conditions of
    /// [`ExecState::fast_return_eligible`] (a caller; an ordinary activation; no registered cleanup entries), a caller of
    /// at most `WIN` registers, and `fast_return`'s common case (both slots inside the storage, a destination that owns
    /// nothing). Pure. Returns the facts the commit uses (read once here).
    #[inline(always)]
    pub(crate) fn return_plan(&self, src: Reg) -> Option<RetPlan> {
        let n = self.stack.len();
        if n < 2 {
            return None;
        }
        let (rec, caller) = (&self.stack[n - 1], &self.stack[n - 2]);
        let from = rec.base + src.0 as usize;
        let to = caller.base + rec.return_dst.0 as usize;
        // Only a return to a frame of the same function switches in the loop (the code stays the same).
        (caller.func == rec.func
            && (rec.ext == NO_EXT || rec.ext & BORROWED != 0)
            && self.cleanups.len() <= rec.cleanup_base as usize
            && caller.size as usize <= WIN
            && from < self.rlen()
            && to < self.rlen()
            && self.phys[to].owns_nothing())
        .then_some(RetPlan {
            n,
            from,
            to,
            size: rec.size,
            prev_len: rec.prev_len,
            caller_base: caller.base,
            caller_size: caller.size,
            caller_pc: caller.pc,
        })
    }

    /// The eligible `ReturnFast` after its charge: exactly `fast_return`'s common case (the result moved into the
    /// destination, the callee's register left uninitialized, accounting released, record popped).
    /// From the plan; the destination owns nothing (plan), so moving the result there and resetting the
    /// source leaves exactly what the former exchange followed by the reset left.
    /// _m: in the metered instance (`TYPED`), an `Int` result (the common case) is written as an `Int` (its
    /// payload in a register, no 16-byte temporary on the stack), then the source reset; any other result, and every
    /// result of the plain instance, moves as before. The same final slots.
    #[inline(always)]
    pub(crate) fn return_commit<const TYPED: bool>(&mut self, p: RetPlan) {
        debug_assert!(self
            .upvals
            .last()
            .is_none_or(|(i, _)| (*i as usize) < self.stack.last().map_or(0, |r| r.base)));
        debug_assert_eq!(p.n, self.stack.len());
        let rlen = self.rlen();
        let regs = &mut self.phys[..rlen];
        debug_assert!(matches!(regs[p.from], Slot::Value(_)));
        debug_assert!(regs[p.to].owns_nothing());
        if p.from != p.to {
            if let (true, Slot::Value(Value::Int(x))) = (TYPED, &regs[p.from]) {
                let x = *x;
                regs[p.to] = Slot::Value(Value::Int(x));
                regs[p.from] = Slot::Uninitialized;
            } else {
                regs[p.to] = std::mem::replace(&mut regs[p.from], Slot::Uninitialized);
            }
        }
        #[cfg(any(debug_assertions, feature = "shadow-evidence"))]
        if crate::exec::shadow_evidence() {
            self.shadow_window_return(&p);
        }
        *self.logical_active -= u64::from(p.size);
        *self.extent = p.prev_len as usize;
        self.stack.truncate(p.n - 1);
    }
}

#[cfg(test)]
thread_local! {
    /// Record capacity reserved by `ExecState::try_new` before the first frame (test seam; 0 = none).
    pub(crate) static PREGROW_RECORDS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// The largest record capacity seen at a switch window's entry since the last reset.
    pub(crate) static ENTRY_RECORD_CAP: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Seam: the admission bound forced to 0 (every in-loop self call runs in the driver).
    pub(crate) static SELF_CALL_ADMIT_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Probe: in-loop self calls of the right shape that the depth or register limit sent to the driver.
    pub(crate) static ADMISSION_LIMIT_LEAVES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// What an eligible in-loop self call's commit needs from its eligibility test (the record count).
/// And the aggregate register count after the call (checked within `max_total_registers` there).
#[derive(Clone, Copy)]
pub(crate) struct CallPlan {
    n: usize,
    total: u64,
}

/// What an eligible in-loop return's commit needs from its eligibility test.
#[derive(Clone, Copy)]
pub(crate) struct RetPlan {
    n: usize,
    from: usize,
    to: usize,
    size: u32,
    prev_len: u32,
    /// The caller's base, size and resume pc (the window's head after the return).
    caller_base: usize,
    caller_size: u32,
    caller_pc: usize,
}

impl RetPlan {
    /// The caller's (base, size, pc), as its record holds them (the commit does not change them).
    #[inline(always)]
    pub(crate) fn caller_pos(&self) -> (usize, usize, usize) {
        (self.caller_base, self.caller_size as usize, self.caller_pc)
    }
}

impl std::ops::Deref for HotFrame<'_> {
    type Target = Frame;
    fn deref(&self) -> &Frame {
        self.rec
    }
}

impl std::ops::DerefMut for HotFrame<'_> {
    fn deref_mut(&mut self) -> &mut Frame {
        self.rec
    }
}

impl HotFrame<'_> {
    /// The error of a failed typed read, computed on the checked view (the same error as the checked path).
    #[cold]
    #[inline(never)]
    fn fail(&self, reg: Reg, pc: u32, expected: ValTy) -> VmError {
        FrameRef {
            rec: self.rec,
            regs: &self.lo[..self.size],
            aux: self.aux,
            heap: self.heap,
        }
        .read_fail(reg, pc, expected)
    }

    #[inline(always)]
    fn slot(&self, reg: Reg) -> &Slot {
        &self.lo[reg.0 as usize & (WIN - 1)]
    }
}

impl WinFrame for HotFrame<'_> {
    #[inline(always)]
    fn w_read(&self, reg: Reg, pc: u32) -> Result<&Value, VmError> {
        match self.slot(reg) {
            Slot::Value(v) => Ok(v),
            Slot::Uninitialized => Err(uninit(self.rec.func, reg, pc)),
        }
    }
    #[inline(always)]
    fn w_read_int(&self, reg: Reg, pc: u32) -> Result<i64, VmError> {
        match self.slot(reg) {
            Slot::Value(Value::Int(x)) => Ok(*x),
            _ => Err(self.fail(reg, pc, ValTy::Int)),
        }
    }
    #[inline(always)]
    fn w_read_float(&self, reg: Reg, pc: u32) -> Result<f64, VmError> {
        match self.slot(reg) {
            Slot::Value(Value::Float(x)) => Ok(*x),
            _ => Err(self.fail(reg, pc, ValTy::Float)),
        }
    }
    #[inline(always)]
    fn w_read_bool(&self, reg: Reg, pc: u32) -> Result<bool, VmError> {
        match self.slot(reg) {
            Slot::Value(Value::Bool(x)) => Ok(*x),
            _ => Err(self.fail(reg, pc, ValTy::Bool)),
        }
    }
    #[inline(always)]
    fn w_write_int(&mut self, reg: Reg, value: i64) {
        let idx = reg.0 as usize & (WIN - 1);
        let slot = &mut self.lo[idx];
        if let Slot::Value(Value::Int(x)) = slot {
            *x = value;
        } else {
            store!(self.heap, slot, Value::Int(value));
        }
    }
    #[inline(always)]
    fn w_write_float(&mut self, reg: Reg, value: f64) {
        let idx = reg.0 as usize & (WIN - 1);
        let slot = &mut self.lo[idx];
        if let Slot::Value(Value::Float(x)) = slot {
            *x = value;
        } else {
            store!(self.heap, slot, Value::Float(value));
        }
    }
    #[inline(always)]
    fn w_write_bool(&mut self, reg: Reg, value: bool) {
        let idx = reg.0 as usize & (WIN - 1);
        let slot = &mut self.lo[idx];
        if let Slot::Value(Value::Bool(x)) = slot {
            *x = value;
        } else {
            store!(self.heap, slot, Value::Bool(value));
        }
    }
    #[inline(always)]
    fn w_write_unit(&mut self, reg: Reg) {
        let idx = reg.0 as usize & (WIN - 1);
        let slot = &mut self.lo[idx];
        if !matches!(slot, Slot::Value(Value::Unit)) {
            store!(self.heap, slot, Value::Unit);
        }
    }
    #[inline(always)]
    fn plain(&mut self) -> FrameMut<'_> {
        FrameMut {
            rec: &mut *self.rec,
            regs: &mut self.lo[..self.size],
            below: &mut *self.below,
            aux: self.aux,
            heap: &mut *self.heap,
        }
    }
    #[inline(always)]
    fn w_no_tenv(&self) -> bool {
        ext_of(self.rec, self.aux)
            .and_then(|e| e.tenv.as_ref())
            .is_none()
    }
    #[inline(always)]
    fn w_fault(&self) -> bool {
        self.heap.fault()
    }
    #[inline(always)]
    fn w_open_upval_scalar(&self, i: usize) -> Option<UpScalar> {
        open_upval_scalar(self.rec, self.aux, &*self.below, &*self.heap, i)
    }
}

/// The switch window's view of its top frame. The same fields and register semantics as [`HotFrame`]
/// (a `[Slot; WIN]` array view, operands reduced modulo `WIN`), used only by the switch window. Unlike `HotFrame`, no
/// function receives its address: a failed read's error is built by [`sw_fail`] from the fields passed by value, and
/// an out-of-line callee that needs a frame gets a `HotFrame` reborrowed from it ([`SwFrame::hot`]) on its own path.
/// So the hot loop keeps the fields as values and never needs a current stack copy of the whole view.
pub(crate) struct SwFrame<'a> {
    rec: &'a mut Frame,
    lo: &'a mut [Slot; WIN],
    size: usize,
    below: &'a mut [Slot],
    aux: &'a [FrameExt],
    heap: &'a mut Heap,
}

impl std::ops::Deref for SwFrame<'_> {
    type Target = Frame;
    fn deref(&self) -> &Frame {
        self.rec
    }
}

impl std::ops::DerefMut for SwFrame<'_> {
    fn deref_mut(&mut self) -> &mut Frame {
        self.rec
    }
}

/// The error of a failed typed read in the switch window: exactly [`HotFrame`]'s (the checked view's
/// error), from the view's fields passed by value.
#[cold]
#[inline(never)]
fn sw_fail(
    rec: &Frame,
    regs: &[Slot],
    aux: &[FrameExt],
    heap: &Heap,
    reg: Reg,
    pc: u32,
    expected: ValTy,
) -> VmError {
    FrameRef {
        rec,
        regs,
        aux,
        heap,
    }
    .read_fail(reg, pc, expected)
}

impl SwFrame<'_> {
    /// The same frame as a [`HotFrame`] (reborrowed), for an out-of-line callee.
    #[inline(always)]
    pub(crate) fn hot(&mut self) -> HotFrame<'_> {
        HotFrame {
            rec: &mut *self.rec,
            lo: &mut *self.lo,
            size: self.size,
            below: &mut *self.below,
            aux: self.aux,
            heap: &mut *self.heap,
        }
    }

    #[inline(always)]
    fn slot(&self, reg: Reg) -> &Slot {
        &self.lo[reg.0 as usize & (WIN - 1)]
    }

    /// One `Move` when its source holds an `Int` and its destination owns nothing:
    /// the destination becomes that value, exactly as `w_write_int`'s plain-store branch leaves it; no read can fail and
    /// nothing is released. `false` with nothing done otherwise (the caller runs the general arm: every other source
    /// kind, an uninitialized source, a destination that owns something; errors and releases unchanged). One tag test
    /// per side (a three-kind form compiles to a jump table on the value kind).
    #[inline(always)]
    pub(crate) fn sw_move_scalar(&mut self, dst: Reg, src: Reg) -> bool {
        let Slot::Value(Value::Int(x)) = self.lo[src.0 as usize & (WIN - 1)] else {
            return false;
        };
        let slot = &mut self.lo[dst.0 as usize & (WIN - 1)];
        if !slot.owns_nothing() {
            return false;
        }
        *slot = Slot::Value(Value::Int(x));
        true
    }

    /// Whether register `src` holds a heap object (one tag test). Such a source is
    /// initialized, so its `Move` is exactly `move_ref` (the general arm's reference case); no read can fail first.
    #[inline(always)]
    pub(crate) fn sw_src_is_obj(&self, src: Reg) -> bool {
        matches!(
            self.lo[src.0 as usize & (WIN - 1)],
            Slot::Value(Value::Obj(_))
        )
    }
}

impl WinFrame for SwFrame<'_> {
    #[inline(always)]
    fn w_read(&self, reg: Reg, pc: u32) -> Result<&Value, VmError> {
        match self.slot(reg) {
            Slot::Value(v) => Ok(v),
            Slot::Uninitialized => Err(uninit(self.rec.func, reg, pc)),
        }
    }
    #[inline(always)]
    fn w_read_int(&self, reg: Reg, pc: u32) -> Result<i64, VmError> {
        match self.slot(reg) {
            Slot::Value(Value::Int(x)) => Ok(*x),
            _ => Err(sw_fail(
                self.rec,
                &self.lo[..self.size],
                self.aux,
                self.heap,
                reg,
                pc,
                ValTy::Int,
            )),
        }
    }
    #[inline(always)]
    fn w_read_float(&self, reg: Reg, pc: u32) -> Result<f64, VmError> {
        match self.slot(reg) {
            Slot::Value(Value::Float(x)) => Ok(*x),
            _ => Err(sw_fail(
                self.rec,
                &self.lo[..self.size],
                self.aux,
                self.heap,
                reg,
                pc,
                ValTy::Float,
            )),
        }
    }
    #[inline(always)]
    fn w_read_bool(&self, reg: Reg, pc: u32) -> Result<bool, VmError> {
        match self.slot(reg) {
            Slot::Value(Value::Bool(x)) => Ok(*x),
            _ => Err(sw_fail(
                self.rec,
                &self.lo[..self.size],
                self.aux,
                self.heap,
                reg,
                pc,
                ValTy::Bool,
            )),
        }
    }
    #[inline(always)]
    fn w_write_int(&mut self, reg: Reg, value: i64) {
        let idx = reg.0 as usize & (WIN - 1);
        let slot = &mut self.lo[idx];
        if let Slot::Value(Value::Int(x)) = slot {
            *x = value;
        } else {
            store!(self.heap, slot, Value::Int(value));
        }
    }
    #[inline(always)]
    fn w_write_float(&mut self, reg: Reg, value: f64) {
        let idx = reg.0 as usize & (WIN - 1);
        let slot = &mut self.lo[idx];
        if let Slot::Value(Value::Float(x)) = slot {
            *x = value;
        } else {
            store!(self.heap, slot, Value::Float(value));
        }
    }
    #[inline(always)]
    fn w_write_bool(&mut self, reg: Reg, value: bool) {
        let idx = reg.0 as usize & (WIN - 1);
        let slot = &mut self.lo[idx];
        if let Slot::Value(Value::Bool(x)) = slot {
            *x = value;
        } else {
            store!(self.heap, slot, Value::Bool(value));
        }
    }
    #[inline(always)]
    fn w_write_unit(&mut self, reg: Reg) {
        let idx = reg.0 as usize & (WIN - 1);
        let slot = &mut self.lo[idx];
        if !matches!(slot, Slot::Value(Value::Unit)) {
            store!(self.heap, slot, Value::Unit);
        }
    }
    #[inline(always)]
    fn plain(&mut self) -> FrameMut<'_> {
        FrameMut {
            rec: &mut *self.rec,
            regs: &mut self.lo[..self.size],
            below: &mut *self.below,
            aux: self.aux,
            heap: &mut *self.heap,
        }
    }
    #[inline(always)]
    fn w_no_tenv(&self) -> bool {
        ext_of(self.rec, self.aux)
            .and_then(|e| e.tenv.as_ref())
            .is_none()
    }
    #[inline(always)]
    fn w_fault(&self) -> bool {
        self.heap.fault()
    }
    #[inline(always)]
    fn w_open_upval_scalar(&self, i: usize) -> Option<UpScalar> {
        open_upval_scalar(self.rec, self.aux, &*self.below, &*self.heap, i)
    }
}

/// The capacity the register storage is never shrunk below (slots; see `shrink_floor` for small limits).
pub(crate) const STORAGE_FLOOR: usize = 1024;

/// The smallest capacity the register storage grows to (slots): a small program reserves little more than it uses,
/// and a growing one doubles from here (a few more small copies on the way to the floor).
pub(crate) const STORAGE_INITIAL: usize = 64;

/// The smallest capacity the frame records grow to.
pub(crate) const RECORD_INITIAL: usize = 8;

#[cfg(test)]
thread_local! {
    /// Test-only allocation-failure injection: the next `n` reservations made by the register storage, the frame
    /// records (growth, shrink, record growth) and the generic-site table are refused as if the allocator had failed.
    pub(crate) static FAIL_RESERVATIONS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    /// Reservations allowed before the injected refusals start (so a later reservation of one operation can be refused).
    pub(crate) static ALLOW_RESERVATIONS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    /// Test-only: no generic site is kept (every site resolved afresh), the reference for exact charging.
    pub(crate) static NO_SITE_CACHE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Test-only: the number of generic-site table hits in this thread, calls and returns.
    pub(crate) static SITE_HITS: std::cell::Cell<(u64, u64)> = const { std::cell::Cell::new((0, 0)) };
}

/// Counts a generic-site table hit of a call (`is_return` false) or a return (tests only).
#[inline(always)]
pub(crate) fn note_site_hit(is_return: bool) {
    #[cfg(test)]
    SITE_HITS.with(|c| {
        let (calls, returns) = c.get();
        c.set(if is_return {
            (calls, returns + 1)
        } else {
            (calls + 1, returns)
        });
    });
    #[cfg(not(test))]
    let _ = is_return;
}

/// Whether the next reservation is refused by test injection (always false outside tests).
#[inline(always)]
fn injected_failure() -> bool {
    #[cfg(test)]
    {
        let allowed = ALLOW_RESERVATIONS.with(|a| {
            let k = a.get();
            if k > 0 {
                a.set(k - 1);
            }
            k > 0
        });
        if allowed {
            return false;
        }
        FAIL_RESERVATIONS.with(|c| {
            let n = c.get();
            if n > 0 {
                c.set(n - 1);
                true
            } else {
                false
            }
        })
    }
    #[cfg(not(test))]
    {
        false
    }
}

/// `Vec::try_reserve_exact` with test-only failure injection.
fn try_reserve<T>(v: &mut Vec<T>, additional: usize) -> Result<(), ()> {
    if injected_failure() {
        return Err(());
    }
    v.try_reserve_exact(additional).map_err(|_| ())
}

/// The size of a frame record on 64-bit targets (documented in `vm-runtime.md`).
#[cfg(test)]
/// 40 bytes (previously 96): plain data, no drop glue; the type environment, callee value and cleanup kind of
/// the activations that have one live in the LIFO auxiliary table ([`FrameExt`]).
const FRAME_RECORD_BYTES_64: usize = 40;

/// The recent peak loses `1 / PEAK_DECAY` of itself on every release: from a quarter of the capacity it takes about 355
/// releases to fall below it, so a burst of calls shorter than that (an event handler's recursion, a large call
/// among small ones) keeps its capacity, while an unwinding recursion deeper than that is reclaimed as it unwinds.
pub(crate) const PEAK_DECAY: u64 = 256;

/// The recent peaks are kept in fixed point with this many fractional bits, so that the decay is the same fraction at
/// every size and reaches zero (an integer `x -= x / 256` stops at 255). Peaks are at most `2^27` registers or
/// `2^22` frames, so the fixed-point values (`u64`) cannot overflow.
pub(crate) const PEAK_FRACTION: u32 = 16;

/// The frame-record capacity the shrink policy never goes below.
pub(crate) const RECORD_FLOOR: usize = 64;

/// The VM execution state: the call stack (frame records), the run's **register storage**, the cleanup and handle
/// tables, and the instruction-step counter (counted only under a finite step policy).
///
/// Register storage: one vector of slots per run; each active frame's registers are the contiguous window
/// `[base, base + size)`. With overlapping call windows (v7) a callee's window starts at its caller's argument window, so
/// a caller's and its callee's windows may overlap. The aggregate admitted against `max_total_registers` is the logical
/// total of the active frames' sizes ([`ExecState::active_registers`]); the active frames' extent (`max(base + size)`)
/// is at most that total. The storage length may exceed the extent by a high-water tail left by fast returns, which
/// owns nothing; the hard bound on the storage is `max_total_registers`. Its capacity is managed explicitly:
/// - growth happens only after a frame is admitted, by a fallible exact reservation to a target that never exceeds
///   `max_total_registers` (twice the capacity, at least `STORAGE_INITIAL`; straight to the limit once the target
///   would exceed half of it), so the requested capacity is at most the limit and the old and new buffers together are
///   at most 1.5 times the limit while one growth copies;
/// - a failed reservation is [`VmError::RegisterStorageUnavailable`] (nothing changed; no smaller capacity is tried,
///   so the requested capacity always follows this policy);
/// - after a frame's window is released, if both the active total and a slowly decaying recent peak of the storage
///   length (raised to the length by every push, reduced by `1 / PEAK_DECAY` = 1/256 by every release) are below a
///   quarter of the capacity, and the capacity is above `STORAGE_FLOOR`, the storage is shrunk to twice that peak
///   (at least the floor), fallibly (a failed shrink keeps the storage as it is). A repeated call pattern or a burst of up to about 355
///   releases keeps its capacity (its peak is refreshed before it decays), while a longer unwinding recursion is
///   reclaimed as it unwinds; with no further calls nothing is reclaimed until the run ends; frame records follow the same rule above 64. When the last frame is
///   released, the storage and the frame records are freed.
#[derive(Debug)]
pub struct ExecState {
    pub(crate) stack: Vec<Frame>,
    /// The auxiliary table: one entry per activation that has a type environment, a callee value or a
    /// cleanup kind, in frame order (LIFO with the frames). Never longer than the stack; its capacity follows the frame
    /// records' growth and shrink policy and is freed with them.
    aux: Vec<FrameExt>,
    /// The run's reference-register sets, installed at run start; absent (e.g. a state built directly by a test) means
    /// every slot of a released window is visited.
    refsets: Option<crate::compact::RefSets>,
    /// The register storage (see above).
    regs: Storage,
    /// A slowly decaying high-water mark of the active registers: raised by every push to the new length, reduced by
    /// `1 / PEAK_DECAY` on every release. The storage shrinks only once this mark (and the length) is below a quarter of
    /// the capacity, so a repeated pattern of calls (a large call among small ones) keeps its capacity, while a
    /// finished deep recursion is reclaimed as it unwinds.
    recent_peak: u64,
    /// The same decaying high-water mark for the frame-record count (depth).
    recent_depth: u64,
    /// The capacity the storage is never shrunk below: `min(STORAGE_FLOOR, max_total_registers / 2)`, so that the
    /// growth back to the limit never holds more than 1.5 × the limit (set at the first push of the run).
    shrink_floor: usize,
    /// `max_total_registers` and `max_call_depth` of the run (set at every push): the capacity bounds.
    limit_regs: usize,
    limit_depth: usize,
    /// Storage growths and shrinks so far (measurement and tests).
    grows: u64,
    shrinks: u64,
    /// Shrinks the allocator refused (each one defers the next attempt by a full decay horizon).
    shrink_refusals: u64,
    /// Frame-record buffer shrinks so far.
    record_shrinks: u64,
    /// Resolved generic call and return sites (a small direct-mapped table, [`GENERIC_SITES`] entries; see
    /// [`GenericSite`]).
    pub(crate) generic_sites: Vec<Option<GenericSite>>,
    /// Set when the table's allocation was refused: no further attempt is made in this run (resolution continues
    /// uncached).
    sites_unavailable: bool,
    /// Global instruction counter — never reset per frame.
    pub(crate) steps: u64,
    /// v7: the sum of the active frames' sizes — the quantity admission counts against `max_total_registers`
    /// (unchanged from v6). The active frames' extent is at most this; the storage (`regs.len()`) may keep a
    /// high-water tail left by fast returns (owning nothing), always within `max_total_registers`.
    logical_active: u64,
    /// The active frames' extent (`max(base + size)`), kept incrementally (O(1), no stack scan). Every frame
    /// record's `prev_len` is the extent before that frame was pushed, so a pop restores it. The storage may be longer
    /// (high-water left by fast returns); every slot at or above the extent owns nothing.
    extent: usize,
    /// The run's cleanup stack (v6): every frame's registered entries, contiguous per frame in frame order.
    pub(crate) cleanups: Vec<CleanupEntry>,
    /// Live cleanup entries (v6): registered, detached while unwinding, or being run. Incremented at registration
    /// (checked first) and decremented only at completion; detachment never resets it.
    pub(crate) live_entries: u64,
    /// The run's native handle table (v6).
    pub(crate) handles: crate::resources::HandleTable,
    /// The error in flight on the exit whose disposal just failed with a controlled panic (v6): the context of that
    /// panic. Set only between that failure and the start of the unwinding.
    pub(crate) panic_context: Option<Rc<crate::resources::ErrorObj>>,
    /// The run's object heap (strings, records/enums, cells, closures, errors).
    pub(crate) heap: Heap,
    /// The run's interned closed type environments.
    pub(crate) tenvs: TypeEnvs,
    /// The open upvalues (format v9): `(absolute register index, counted reference)`, one per open variable. Entries
    /// of a frame lie after those of every frame below it (a frame's entries are closed before it exits), so the
    /// entries of the top frame are the tail at or above its base. The list's reference keeps the object alive while
    /// it is open; closing replaces the object's `OpenCell` by a `Cell` holding the register's value and releases the
    /// list's reference. Bounded by the live registers (at most one entry per register).
    upvals: Vec<(u32, crate::rheap::Handle)>,
}

/// The number of entries of the generic-site table.
pub(crate) const GENERIC_SITES: usize = 64;

/// The largest environment (type arguments) and parameter list an entry may hold: a site whose caller environment,
/// callee environment or parameter list is longer is resolved every time and never cached. With the entry count this
/// bounds the table's retained memory independently of the program ([`GENERIC_SITES_MAX_BYTES`]); without it an entry
/// could retain a parameter list as long as a frame's register limit.
pub(crate) const GENERIC_SITE_MAX_ITEMS: usize = 16;

/// An upper bound of the bytes the generic-site table retains on 64-bit targets: the table itself plus, per entry, two
/// environments and one parameter list of at most [`GENERIC_SITE_MAX_ITEMS`] items behind their `Rc` headers (an
/// environment may also be referenced by a live frame; it is counted as if the table were its only owner).
#[cfg(test)]
pub(crate) const GENERIC_SITES_MAX_BYTES: usize = GENERIC_SITES
    * (std::mem::size_of::<Option<GenericSite>>()
        + 2 * (2 * std::mem::size_of::<usize>()
            + std::mem::size_of::<Vec<ClosedArg>>()
            + GENERIC_SITE_MAX_ITEMS * std::mem::size_of::<ClosedArg>())
        + 2 * std::mem::size_of::<usize>()
        + GENERIC_SITE_MAX_ITEMS * std::mem::size_of::<ValTy>());

/// A resolved generic site of this run: a `Call` of a generic function, or the `Return` of a generic activation, at
/// instruction `(func, pc)`, resolved under the type environment `env` (the caller's for a call, the activation's for
/// a return; `None` = empty). The resolution is a pure function of the verified, immutable module and of that
/// environment, so an entry stays valid for the whole run; it holds the environment's `Rc`, so the identity it is
/// compared by (`Rc::ptr_eq`) cannot be reused while the entry exists. `units` is the resolution work the entry
/// stands for: a hit charges exactly that work to a finite step budget, as resolving again would.
#[derive(Debug)]
pub(crate) struct GenericSite {
    pub(crate) func: u32,
    pub(crate) pc: u32,
    pub(crate) env: Option<Rc<Vec<ClosedArg>>>,
    pub(crate) units: u64,
    /// For a call: the callee's environment and its parameter types. For a return: empty, and `ret` set.
    pub(crate) callee_env: Option<Rc<Vec<ClosedArg>>>,
    pub(crate) params: Rc<[ValTy]>,
    pub(crate) ret: Option<ValTy>,
}

impl GenericSite {
    /// Whether a resolution with these environments and parameter count may be cached (see
    /// [`GENERIC_SITE_MAX_ITEMS`]); one that may not is resolved, and charged, every time.
    pub(crate) fn cacheable(
        env: Option<&Rc<Vec<ClosedArg>>>,
        callee_env: Option<&Rc<Vec<ClosedArg>>>,
        params: usize,
    ) -> bool {
        env.map_or(0, |e| e.len()) <= GENERIC_SITE_MAX_ITEMS
            && callee_env.map_or(0, |e| e.len()) <= GENERIC_SITE_MAX_ITEMS
            && params <= GENERIC_SITE_MAX_ITEMS
    }

    /// The table slot of `(func, pc, kind)` (`kind` separates calls from returns).
    pub(crate) fn slot(func: u32, pc: u32, is_return: bool) -> usize {
        let h = (u64::from(func).wrapping_mul(0x9E37_79B9)
            ^ u64::from(pc).wrapping_mul(0x85EB_CA6B))
        .wrapping_add(u64::from(is_return));
        (h as usize) % GENERIC_SITES
    }

    /// Whether this entry is the resolution of the call (`is_return` false) or return at `(func, pc)` under `env`.
    pub(crate) fn matches(
        &self,
        func: u32,
        pc: u32,
        is_return: bool,
        env: Option<&Rc<Vec<ClosedArg>>>,
    ) -> bool {
        self.func == func
            && self.pc == pc
            && self.ret.is_some() == is_return
            && match (&self.env, env) {
                (None, None) => true,
                (Some(a), Some(b)) => Rc::ptr_eq(a, b),
                _ => false,
            }
    }
}

/// The register storage's current shape (for measurement and tests).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StorageStats {
    /// Active registers (the sum of every active frame's size).
    pub active: usize,
    /// Allocated slot capacity.
    pub capacity: usize,
    /// Storage growths so far.
    pub grows: u64,
    /// Storage shrinks so far.
    pub shrinks: u64,
    /// Shrinks refused by the allocator.
    pub shrink_refusals: u64,
    /// v7: physical register slots held (the storage length). The active frames' extent is at most
    /// [`StorageStats::active`] (overlapping windows); the storage may additionally keep a high-water tail left by
    /// fast returns (it owns nothing and is trimmed when a frame is pushed at the storage's end, at a shrink, or on
    /// idle reclamation), so this can exceed `active`. The hard bound is `max_total_registers`.
    pub physical: usize,
    /// Allocated frame-record capacity.
    pub record_capacity: usize,
    /// Frame-record buffer shrinks.
    pub record_shrinks: u64,
}

/// Dropping a state (outside a run, e.g. a host that builds one directly) discards everything it holds together with
/// its heap: storage-only, no counts (the whole heap goes away). A run always tears down through
/// `ExecState::teardown` first, which releases every value and reports a latched fault.
impl Drop for ExecState {
    fn drop(&mut self) {
        for s in std::mem::take(&mut self.regs) {
            if let Slot::Value(v) = s {
                v.discard();
            }
        }
        self.stack.clear();
        for e in std::mem::take(&mut self.aux) {
            if let Some(c) = e.callee {
                c.discard();
            }
        }
        for e in std::mem::take(&mut self.cleanups) {
            e.discard();
        }
        for (_, h) in std::mem::take(&mut self.upvals) {
            crate::rheap::discard_handle(h);
        }
    }
}

impl CleanupEntry {
    /// Ends this entry's ownership: a cleanup closure's reference is released through the heap.
    pub(crate) fn release(self, heap: &mut Heap) {
        if let CleanupEntry::Closure(v) = self {
            v.release(heap);
        }
    }
    fn discard(self) {
        if let CleanupEntry::Closure(v) = self {
            v.discard();
        }
    }
}

impl ExecState {
    /// Run teardown: every value the run still holds — registers, frame callees, registered and pending cleanup
    /// entries, constants — is released through the heap (storage-only if a fault is already latched). Returns whether
    /// an integrity fault was latched at any point of the run, teardown included.
    /// Test seam (defect injection): the first constant holding a heap object loses one unaccounted reference (so the
    /// teardown's own release loop later meets a stale handle).
    #[cfg(test)]
    pub(crate) fn defect_decrement_first_object(&mut self, consts: &[Value]) {
        let h = consts.iter().find_map(|v| match v {
            Value::Obj(h) => Some(h.clone_for_test()),
            _ => None,
        });
        if let Some(h) = h {
            self.heap.defect_decrement_for_test(&h);
            crate::rheap::discard_handle(h);
        }
    }

    pub(crate) fn teardown(&mut self, consts: Vec<Value>, pending: Vec<CleanupEntry>) -> bool {
        #[cfg(test)]
        crate::exec::test_hooks::teardown_hook(self, &consts);
        // Open upvalues (format v9) are closed first, while the registers still hold their values (or discarded with
        // everything else after an integrity fault).
        if self.heap.fault() {
            for (_, h) in std::mem::take(&mut self.upvals) {
                crate::rheap::discard_handle(h);
            }
        } else {
            self.close_upvals_from(0, true);
        }
        let regs = std::mem::take(&mut self.regs);
        self.stack = Vec::new();
        self.extent = 0;
        let aux = std::mem::take(&mut self.aux);
        let cleanups = std::mem::take(&mut self.cleanups);
        if self.heap.fault() {
            regs.into_iter().for_each(|s| {
                if let Slot::Value(v) = s {
                    v.discard()
                }
            });
            aux.into_iter()
                .filter_map(|e| e.callee)
                .for_each(Value::discard);
            cleanups
                .into_iter()
                .chain(pending)
                .for_each(CleanupEntry::discard);
            consts.into_iter().for_each(Value::discard);
        } else {
            for s in regs {
                if let Slot::Value(v) = s {
                    v.release(&mut self.heap);
                }
            }
            for c in aux.into_iter().filter_map(|e| e.callee) {
                c.release(&mut self.heap);
            }
            for e in cleanups.into_iter().chain(pending) {
                e.release(&mut self.heap);
            }
            for v in consts {
                v.release(&mut self.heap);
            }
        }
        // A reservation outstanding at the end of the run is a broken contract of trusted code: fail closed.
        self.heap.latch_if_reservations_outstanding();
        #[cfg(test)]
        crate::exec::test_hooks::LAST_LIVE.with(|l| l.set(Some(self.heap.live())));
        #[cfg(test)]
        crate::exec::test_hooks::LAST_STEPS.with(|l| l.set(Some(self.steps)));
        self.heap.fault()
    }

    #[must_use]
    /// A state with default limits and an unbounded heap. Panics only if the process exhausted its 2^32 heap identities
    /// (the run path uses [`ExecState::try_new`], which refuses instead).
    #[cfg(test)]
    pub(crate) fn new() -> Self {
        Self::with_handle_slots(Limits::default().max_handle_slots)
    }

    /// The run path: a state for `limits`, with a fresh heap; brand exhaustion is a controlled refusal.
    pub(crate) fn try_new(limits: &Limits) -> Result<Self, VmError> {
        let heap = crate::value::new_heap(limits.max_objects, limits.max_heap_bytes)
            .map_err(|e| VmError::from_heap(e, limits))?;
        #[cfg(test)]
        {
            // Test seam: record capacity reserved before the first frame (0: none, the production policy).
            let mut st = Self::with_parts(limits.max_handle_slots, heap);
            st.stack
                .reserve_exact(PREGROW_RECORDS.with(std::cell::Cell::get));
            Ok(st)
        }
        #[cfg(not(test))]
        Ok(Self::with_parts(limits.max_handle_slots, heap))
    }

    /// A fresh state whose handle table holds at most `max_handle_slots` slots.
    #[must_use]
    #[cfg(test)]
    pub(crate) fn with_handle_slots(max_handle_slots: u32) -> Self {
        let heap =
            crate::value::new_heap(u32::MAX, u64::MAX).expect("heap identity space exhausted");
        Self::with_parts(max_handle_slots, heap)
    }

    fn with_parts(max_handle_slots: u32, heap: Heap) -> Self {
        ExecState {
            stack: Vec::new(),
            aux: Vec::new(),
            refsets: None,
            regs: Storage::default(),
            recent_peak: 0,
            recent_depth: 0,
            shrink_floor: STORAGE_FLOOR,
            limit_regs: usize::MAX,
            limit_depth: usize::MAX,
            grows: 0,
            shrinks: 0,
            shrink_refusals: 0,
            record_shrinks: 0,
            generic_sites: Vec::new(),
            sites_unavailable: false,
            steps: 0,
            logical_active: 0,
            extent: 0,
            cleanups: Vec::new(),
            live_entries: 0,
            handles: crate::resources::HandleTable::new(max_handle_slots),
            panic_context: None,
            heap,
            tenvs: TypeEnvs::default(),
            upvals: Vec::new(),
        }
    }

    /// The number of active registers (the sum of the sizes of the active frames): the logical count admission
    /// checks against `max_total_registers`. (The physical storage in use is [`StorageStats::physical`].)
    #[must_use]
    pub fn active_registers(&self) -> u64 {
        self.logical_active
    }

    /// The register storage's active length and allocated capacity.
    #[must_use]
    pub fn storage_stats(&self) -> StorageStats {
        StorageStats {
            active: usize::try_from(self.logical_active).unwrap_or(usize::MAX),
            capacity: self.regs.capacity(),
            physical: self.regs.len(),
            grows: self.grows,
            shrinks: self.shrinks,
            shrink_refusals: self.shrink_refusals,
            record_capacity: self.stack.capacity(),
            record_shrinks: self.record_shrinks,
        }
    }

    /// The number of active frames.
    #[must_use]
    pub fn depth(&self) -> usize {
        self.stack.len()
    }

    /// The top frame with shared access to its window.
    ///
    /// # Panics
    /// If there is no frame (the interpreter only asks while a frame runs).
    #[inline(always)]
    /// The top frame (read-only, with the heap), the type environments and the step counter, borrowed together
    /// (comparisons read operands through the heap and charge steps).
    pub(crate) fn top_cmp(&mut self) -> (FrameRef<'_>, &TypeEnvs, &mut u64) {
        let rec = self.stack.last().expect("non-empty stack while running");
        let regs = &self.regs[rec.base..rec.base + rec.size as usize];
        (
            FrameRef {
                rec,
                regs,
                aux: &self.aux,
                heap: &self.heap,
            },
            &self.tenvs,
            &mut self.steps,
        )
    }

    pub(crate) fn top(&self) -> FrameRef<'_> {
        let rec = self.stack.last().expect("non-empty stack while running");
        let regs = &self.regs[rec.base..rec.base + rec.size as usize];
        FrameRef {
            rec,
            regs,
            aux: &self.aux,
            heap: &self.heap,
        }
    }

    /// The top frame with exclusive access to its window.
    ///
    /// # Panics
    /// If there is no frame.
    #[inline(always)]
    pub(crate) fn top_mut(&mut self) -> FrameMut<'_> {
        let rec = self
            .stack
            .last_mut()
            .expect("non-empty stack while running");
        let (below, rest) = self.regs.split_at_mut(rec.base);
        let regs = &mut rest[..rec.size as usize];
        FrameMut {
            rec,
            regs,
            below,
            aux: &self.aux,
            heap: &mut self.heap,
        }
    }

    /// The top frame (exclusive) and the step counter, borrowed together.
    #[inline(always)]
    pub(crate) fn top_mut_and_steps(&mut self) -> (FrameMut<'_>, &mut u64) {
        let rec = self
            .stack
            .last_mut()
            .expect("non-empty stack while running");
        let (below, rest) = self.regs.split_at_mut(rec.base);
        let regs = &mut rest[..rec.size as usize];
        (
            FrameMut {
                rec,
                regs,
                below,
                aux: &self.aux,
                heap: &mut self.heap,
            },
            &mut self.steps,
        )
    }

    /// The simple loop's view of the top frame and the step counter, chosen by the frame's size with one read of the
    /// frame record: [`TopView::Hot`] for at most [`WIN`] registers, [`TopView::Big`] otherwise.
    ///
    /// # Panics
    /// If there is no frame or the storage's tail is missing.
    #[inline(always)]
    pub(crate) fn top_view_and_steps(&mut self) -> (TopView<'_>, &mut u64) {
        let rec = self
            .stack
            .last_mut()
            .expect("non-empty stack while running");
        let size = rec.size as usize;
        let (below, rest) = self.regs.phys_mut().split_at_mut(rec.base);
        let view = if size <= WIN {
            let (lo, _) = rest
                .split_first_chunk_mut::<WIN>()
                .expect("the storage keeps WIN slots past its logical end");
            TopView::Hot(HotFrame {
                rec,
                lo,
                size,
                below,
                aux: &self.aux,
                heap: &mut self.heap,
            })
        } else {
            TopView::Big(FrameMut {
                rec,
                regs: &mut rest[..size],
                below,
                aux: &self.aux,
                heap: &mut self.heap,
            })
        };
        (view, &mut self.steps)
    }

    /// The size of the top frame (the switch window runs only frames of at most [`WIN`] registers).
    #[inline(always)]
    pub(crate) fn top_size(&self) -> usize {
        self.stack
            .last()
            .expect("non-empty stack while running")
            .size as usize
    }

    /// The top frame's function and pc (read after a window exit that switched function; debug-build checks only).
    #[cfg(debug_assertions)]
    pub(crate) fn top_func_pc(&self) -> (u32, usize) {
        let rec = self.stack.last().expect("non-empty stack while running");
        (rec.func.0, rec.pc)
    }

    /// The run's state split into the disjoint parts the simple loop needs to run the top frame and to switch
    /// frames on a load-time-proven call or return without leaving the loop (see [`HotSwitch`]), and the step counter.
    /// Requires a top frame of at most [`WIN`] registers.
    #[inline(always)]
    /// With the self-call admission bound of the window (`admit`, see [`HotSwitch::call_plan`]), computed here
    /// once: `min(record capacity, max_call_depth)` if the facts the in-loop commit relies on hold for the whole window —
    /// the cleanup stack's length and `max(extent, logical length)` fit a `u32` (the cleanup stack is constant while the
    /// loop runs; the storage never grows there and the extent stays within that maximum), and `logical_active <=
    /// max_total_registers <= u64::MAX / 2` (so the plan's sum cannot overflow) — else 0: nothing is switched.
    pub(crate) fn hot_switch(&mut self, limits: &Limits) -> (HotSwitch<'_>, &mut u64) {
        let rlen = self.regs.logical_len();
        let reg_max = limits.max_total_registers;
        let admit = if self.cleanups.len() <= u32::MAX as usize
            && self.extent.max(rlen) <= u32::MAX as usize
            && reg_max <= u64::MAX / 2
            && self.logical_active <= reg_max
        {
            self.stack.capacity().min(limits.max_call_depth as usize)
        } else {
            0
        };
        #[cfg(test)]
        ENTRY_RECORD_CAP.with(|c| c.set(c.get().max(self.stack.capacity())));
        #[cfg(test)]
        let admit = if SELF_CALL_ADMIT_OFF.with(std::cell::Cell::get) {
            0
        } else {
            admit
        };
        let size = self
            .stack
            .last()
            .expect("non-empty stack while running")
            .size as usize;
        debug_assert_eq!(self.regs.logical_len() + WIN, self.regs.phys_mut().len());
        // Built only in the typed window's switch arms (a top frame of at most `WIN` registers); the switch
        // state itself builds no view, so the size is not a safety condition here.
        debug_assert!(size <= WIN);
        (
            HotSwitch {
                phys: self.regs.phys_mut(),
                stack: &mut self.stack,
                aux: &self.aux,
                heap: &mut self.heap,
                logical_active: &mut self.logical_active,
                extent: &mut self.extent,
                cleanups: &self.cleanups,
                upvals: &self.upvals,
                admit,
                reg_max,
            },
            &mut self.steps,
        )
    }

    /// The simple loop's view of the top frame and the step counter (see [`HotFrame`]). Requires a top frame of at most
    /// [`WIN`] registers (checked: a larger frame takes [`Self::top_mut_and_steps`]).
    ///
    /// # Panics
    /// If there is no frame, the top frame exceeds `WIN` registers, or the storage's tail is missing.
    #[cfg(test)]
    pub(crate) fn top_hot_and_steps(&mut self) -> (HotFrame<'_>, &mut u64) {
        let rec = self
            .stack
            .last_mut()
            .expect("non-empty stack while running");
        let size = rec.size as usize;
        assert!(
            size <= WIN,
            "the typed view takes frames of at most WIN registers"
        );
        let (below, rest) = self.regs.phys_mut().split_at_mut(rec.base);
        let (lo, _) = rest
            .split_first_chunk_mut::<WIN>()
            .expect("the storage keeps WIN slots past its logical end");
        (
            HotFrame {
                rec,
                lo,
                size,
                below,
                aux: &self.aux,
                heap: &mut self.heap,
            },
            &mut self.steps,
        )
    }

    /// Admits a new frame of `num_registers` registers for `func`, **before** any storage is reserved or changed: the
    /// frame size (`max_frame_registers`), then the call depth, then the aggregate of active registers, with checked
    /// arithmetic. Returns the aggregate after the frame.
    ///
    /// # Errors
    /// [`VmError::FrameTooLarge`], [`VmError::CallDepthExceeded`] or [`VmError::TotalFrameRegistersExceeded`].
    pub fn admit_frame(
        &self,
        func: FuncIdx,
        num_registers: u32,
        limits: &Limits,
    ) -> Result<u64, VmError> {
        if num_registers > limits.max_frame_registers {
            return Err(VmError::FrameTooLarge {
                func: func.0,
                requested: num_registers,
                max: limits.max_frame_registers,
            });
        }
        if self.stack.len() as u64 >= u64::from(limits.max_call_depth) {
            return Err(VmError::CallDepthExceeded {
                max: limits.max_call_depth,
            });
        }
        self.active_registers()
            .checked_add(u64::from(num_registers))
            .filter(|t| *t <= limits.max_total_registers)
            .ok_or(VmError::TotalFrameRegistersExceeded {
                max: limits.max_total_registers,
            })
    }

    /// Makes room for `total` active registers (already admitted: `total <= max_total_registers`), growing the
    /// storage by the policy above.
    ///
    /// # Errors
    /// [`VmError::RegisterStorageUnavailable`] if the reservation fails (the storage is unchanged).
    #[inline(always)]
    fn reserve_for(&mut self, total: u64, limits: &Limits) -> Result<(), VmError> {
        // Fast path: the admitted total fits the current capacity (no growth).
        if total <= self.regs.capacity() as u64 {
            return Ok(());
        }
        self.grow_for(total, limits)
    }

    /// The growth path of [`ExecState::reserve_for`] (rare): see the policy on [`ExecState`].
    #[cold]
    #[inline(never)]
    fn grow_for(&mut self, total: u64, limits: &Limits) -> Result<(), VmError> {
        let need = usize::try_from(total).map_err(|_| VmError::RegisterStorageUnavailable {
            requested_slots: total,
        })?;
        let cap = self.regs.capacity();
        let limit = usize::try_from(limits.max_total_registers).unwrap_or(usize::MAX);
        let mut target = cap.saturating_mul(2).max(STORAGE_INITIAL).max(need);
        if target > limit / 2 {
            target = limit.max(need);
        }
        let target = target.min(limit.max(need));
        let len = self.regs.len();
        self.regs.try_reserve_logical(target - len).map_err(|()| {
            VmError::RegisterStorageUnavailable {
                requested_slots: target as u64,
            }
        })?;
        self.grows += 1;
        // Leaving the floor: the peak starts at the use this growth admits (see `note_peaks`).
        let peak = (need as u64) << PEAK_FRACTION;
        self.recent_peak = if cap > self.shrink_floor {
            self.recent_peak.max(peak)
        } else {
            peak
        };
        Ok(())
    }

    /// Shrinks the storage after a window is released, by the hysteresis policy above (fallible: a failed shrink keeps
    /// the storage).
    #[inline(always)]
    fn maybe_shrink(&mut self) {
        // Cheap, on every release, and only for a buffer above its floor (at the floor there is nothing to reclaim and
        // its peak is neither read nor maintained: see `note_peaks`). The decay is in fixed point (16
        // fractional bits): the same fraction at every size, reaching zero. The shrink itself (rare) is out of line.
        // The active extent is at most the logical total (overlapping windows); the storage itself may be longer
        // (high-water retention of the fast return path, owning nothing, trimmed by `shrink` when one is due).
        let mut keep = usize::try_from(self.logical_active).unwrap_or(usize::MAX);
        let mut keep_depth = self.stack.len();
        let mut due = false;
        if self.regs.capacity() > self.shrink_floor {
            self.recent_peak -= self.recent_peak / PEAK_DECAY;
            keep =
                keep.max(usize::try_from(self.recent_peak >> PEAK_FRACTION).unwrap_or(usize::MAX));
            due |= keep < self.regs.capacity() / 4;
        }
        if self.stack.capacity() > RECORD_FLOOR {
            self.recent_depth -= self.recent_depth / PEAK_DECAY;
            keep_depth = keep_depth
                .max(usize::try_from(self.recent_depth >> PEAK_FRACTION).unwrap_or(usize::MAX));
            due |= keep_depth < self.stack.capacity() / 4;
        }
        if due {
            self.shrink(keep, keep_depth);
        }
    }

    /// Truncates the storage to the active frames' extent (`max(base + size)`; at most the logical total because
    /// windows overlap). Every slot above it owns nothing (released with its frame). O(1) plus the dropped tail (each
    /// tail slot was appended once by a growth, so the drop is amortized against it).
    fn trim_to_extent(&mut self) {
        let extent = self.extent;
        debug_assert_eq!(
            extent,
            self.stack
                .iter()
                .map(|r| r.base + r.size as usize)
                .max()
                .unwrap_or(0),
            "incremental extent"
        );
        if extent < self.regs.len() {
            debug_assert!(self.regs[extent..].iter().all(Slot::owns_nothing));
            self.regs.truncate(extent);
        }
        debug_assert!(
            self.regs.len() as u64 <= self.logical_active.max(1) || self.stack.is_empty()
        );
    }

    #[cold]
    #[inline(never)]
    fn shrink(&mut self, keep: usize, keep_depth: usize) {
        // Quiescent reclamation: trim the high-water storage to the active frames'
        // extent first (every slot above it owns nothing). O(1) plus the dropped tail, only when a shrink is due.
        self.trim_to_extent();
        // The new buffer always holds the whole storage (no reallocation inside `append`).
        let keep = keep.max(self.regs.len());
        let cap = self.regs.capacity();
        if cap > self.shrink_floor && keep < cap / 4 {
            if self
                .regs
                .try_shrink_to(keep.saturating_mul(2).max(self.shrink_floor))
                .is_ok()
            {
                self.shrinks += 1;
            } else {
                // Refused: keep the storage, and do not try again before a full decay horizon (the peak is reset
                // to the capacity), so a persistent refusal costs one attempt per horizon, not one per release.
                self.shrink_refusals += 1;
                self.recent_peak = (cap as u64) << PEAK_FRACTION;
            }
        }
        let records = self.stack.capacity();
        if records > RECORD_FLOOR && keep_depth < records / 4 {
            let mut fewer: Vec<Frame> = Vec::new();
            if try_reserve(&mut fewer, keep_depth.saturating_mul(2).max(RECORD_FLOOR)).is_ok() {
                fewer.append(&mut self.stack);
                self.stack = fewer;
                self.record_shrinks += 1;
                // The auxiliary table follows the records (it never holds more entries than there are frames).
                if self.aux.capacity() > self.stack.capacity() {
                    let mut less: Vec<FrameExt> = Vec::new();
                    if try_reserve(&mut less, self.stack.capacity()).is_ok() {
                        less.append(&mut self.aux);
                        self.aux = less;
                    }
                }
            } else {
                self.shrink_refusals += 1;
                self.recent_depth = (records as u64) << PEAK_FRACTION;
            }
        }
    }

    /// Records a resolved generic site, if the table can be allocated (fallibly, at most once per run — it is kept until
    /// the run's state is dropped; after a refused allocation every site is resolved afresh for the rest of the run)
    /// and the entry is small enough to cache.
    pub(crate) fn remember_site(&mut self, slot: usize, entry: GenericSite) {
        if !GenericSite::cacheable(
            entry.env.as_ref(),
            entry.callee_env.as_ref(),
            entry.params.len(),
        ) {
            return;
        }
        #[cfg(test)]
        if NO_SITE_CACHE.with(std::cell::Cell::get) {
            return;
        }
        if self.generic_sites.is_empty() {
            if self.sites_unavailable {
                return;
            }
            if try_reserve(&mut self.generic_sites, GENERIC_SITES).is_err() {
                self.sites_unavailable = true;
                return;
            }
            self.generic_sites.resize_with(GENERIC_SITES, || None);
        }
        if let Some(e) = self.generic_sites.get_mut(slot) {
            *e = Some(entry);
        }
    }

    /// Reserves room for one more frame record (fallible, before anything is changed).
    ///
    /// # Errors
    /// [`VmError::CallStackUnavailable`] if the allocator refuses the growth.
    #[inline(always)]
    fn reserve_record(&mut self) -> Result<(), VmError> {
        if self.stack.len() < self.stack.capacity() {
            return Ok(());
        }
        let len = self.stack.len();
        // Doubling, at least the floor, never above the call-depth limit (an admitted push needs at most that many).
        let target = self
            .stack
            .capacity()
            .saturating_mul(2)
            .max(RECORD_INITIAL)
            .min(self.limit_depth.max(len + 1));
        let records = self.stack.capacity();
        try_reserve(&mut self.stack, target - len).map_err(|()| VmError::CallStackUnavailable {
            requested_frames: target as u64,
        })?;
        // Leaving the floor: the depth peak starts at the depth this growth admits (see `note_peaks`).
        let depth = (len as u64 + 1) << PEAK_FRACTION;
        self.recent_depth = if records > RECORD_FLOOR {
            self.recent_depth.max(depth)
        } else {
            depth
        };
        Ok(())
    }

    /// Raises the recent peaks to the present use after a push, for each buffer above its floor. A buffer at its floor
    /// has nothing to reclaim, so its peak is neither read nor maintained there (no per-call store for small
    /// programs); the growth that takes a buffer above its floor sets the peak to the use it admits. That is the value
    /// the peak would hold if it were maintained at the floor (reset on every release, raised by every push): since the
    /// last release only pushes happened, and the present use is their maximum.
    #[inline(always)]
    fn note_peaks(&mut self) {
        if self.regs.capacity() > self.shrink_floor {
            self.recent_peak = self
                .recent_peak
                .max((self.regs.len() as u64) << PEAK_FRACTION);
        }
        if self.stack.capacity() > RECORD_FLOOR {
            self.recent_depth = self
                .recent_depth
                .max((self.stack.len() as u64 + 1) << PEAK_FRACTION);
        }
    }

    /// Releases storage the run no longer needs while it is quiescent: shrinks the register storage and the frame
    /// records to twice their present use (at least the floors), without waiting for the decay horizon. Intended for a
    /// host that knows the context is idle (an event loop between events); the interpreter never calls it, and the CLI
    /// has no such host, so ordinary execution keeps the return-driven policy. The register storage is shrunk only to
    /// a capacity of at most half the register limit (so a later growth back to the limit still holds at most 1.5 times
    /// the limit); a refused shrink keeps the storage.
    #[allow(dead_code)] // no host integrates idle notification yet (see the module documentation)
    pub(crate) fn reclaim_idle(&mut self) {
        self.recent_peak = 0;
        self.recent_depth = 0;
        // High-water storage left by fast returns is reclaimed here too.
        self.trim_to_extent();
        let (keep, keep_depth) = (self.regs.len(), self.stack.len());
        let cap = self.regs.capacity();
        let target = keep.saturating_mul(2).max(self.shrink_floor);
        if cap > self.shrink_floor && target < cap && target <= self.limit_regs / 2 {
            if self.regs.try_shrink_to(target).is_ok() {
                self.shrinks += 1;
            } else {
                self.shrink_refusals += 1;
            }
        }
        let records = self.stack.capacity();
        let rtarget = keep_depth.saturating_mul(2).max(RECORD_FLOOR);
        if records > RECORD_FLOOR && rtarget < records {
            let mut fewer: Vec<Frame> = Vec::new();
            if try_reserve(&mut fewer, rtarget).is_ok() {
                fewer.append(&mut self.stack);
                self.stack = fewer;
                self.record_shrinks += 1;
            } else {
                self.shrink_refusals += 1;
            }
        }
    }

    /// Admits and pushes a frame whose first registers receive `args` (as many as it has registers; the rest start
    /// uninitialized): admission first, then the storage reservation, then the frame-record reservation, then the
    /// window and the record. A refused or failed push leaves the frames, their registers and the active count
    /// unchanged; capacity reserved before a later refusal may remain, and an owning-nothing high-water tail above the
    /// active extent may have been trimmed, so [`StorageStats::physical`] can change (the run then ends).
    ///
    /// # Errors
    /// The admission errors, [`VmError::RegisterStorageUnavailable`] or [`VmError::CallStackUnavailable`].
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn push_frame(
        &mut self,
        func: FuncIdx,
        num_registers: u32,
        return_dst: Reg,
        args: impl IntoIterator<Item = Value>,
        tenv: Option<Rc<Vec<ClosedArg>>>,
        callee: Option<Value>,
        kind: FrameKind,
        limits: &Limits,
    ) -> Result<(), VmError> {
        let ext = FrameExt::new(tenv, callee, kind);
        macro_rules! fail_ext {
            ($e:expr) => {
                match $e {
                    Ok(v) => v,
                    Err(e) => {
                        self.release_ext(ext);
                        return Err(e);
                    }
                }
            };
        }
        let total = fail_ext!(self.admit_frame(func, num_registers, limits));
        self.shrink_floor = STORAGE_FLOOR
            .min(usize::try_from(limits.max_total_registers / 2).unwrap_or(usize::MAX));
        self.limit_regs = usize::try_from(limits.max_total_registers).unwrap_or(usize::MAX);
        self.limit_depth = usize::try_from(limits.max_call_depth).unwrap_or(usize::MAX);
        // The fast return keeps the storage at its high-water length; an appended frame goes at the active frames'
        // extent (at most the logical total: windows overlap), never above a stale gap.
        self.trim_to_extent();
        let base = self.regs.len();
        let n = num_registers as usize;
        // This frame is appended at the storage's end: its physical need is the storage length plus its size (at most
        // the admitted logical total).
        let prev_len = fail_ext!(Self::storage_len_u32(base));
        fail_ext!(self.reserve_for((base + n) as u64, limits));
        fail_ext!(self.reserve_record());
        let cleanup_base = fail_ext!(self.cleanup_base_u32());
        if ext.is_some() {
            fail_ext!(self.reserve_ext());
        }
        for (i, v) in args.into_iter().enumerate() {
            if i < n {
                self.regs.push(Slot::Value(v));
            } else {
                v.release(&mut self.heap); // surplus arguments are released, never dropped unaccounted
            }
        }
        self.regs.resize_with(base + n, || Slot::Uninitialized);
        self.note_peaks();
        self.logical_active = total;
        // The frame was appended at the trimmed extent, so the storage now ends at `base + n`, at most the logical
        // total admitted against `max_total_registers`.
        let ext = self.push_ext(ext);
        self.stack.push(Frame {
            func,
            size: num_registers,
            return_dst,
            prev_len,
            cleanup_base,
            ext,
            base,
            pc: 0,
        });
        // Appended at the (trimmed) extent: the new extent is its end.
        self.extent = base + n;
        Ok(())
    }

    /// Admits and pushes the frame of a call made by the top frame, with **overlapping register windows** (v7): the
    /// callee's window starts at the caller's argument window `[arg_base, arg_base + argc)`, so the callee's first
    /// registers ARE the argument registers (no copy: ownership of the argument values passes to the callee); dead caller
    /// references in its other registers are released, dead inline values stay in place unobservable (shadow mode
    /// resets them to uninitialized) (by the verified v7 rule every caller register at or above `arg_base` is dead
    /// across the call except the call's result, which is written only after the return); the storage is extended if the
    /// callee ends past it.
    ///
    /// Order (failure atomicity): admission of the **logical** frame size (unchanged from v6), then the argument window
    /// is checked initialized, then the **physical** storage need (`max(len, callee end)`; the callee's end is at most
    /// the logical total, the length at most `max_total_registers`) is reserved and the frame record reserved — all
    /// before any change. A refused or failed call leaves the frames, their registers, the storage length and the
    /// active count unchanged (register capacity reserved before a refused frame-record growth may remain, visible in
    /// [`ExecState::storage_stats`]; the run then ends). `pc` locates a read failure in the caller.
    ///
    /// # Errors
    /// The admission errors, [`VmError::UninitializedRegister`] for an uninitialized argument register, or
    /// [`VmError::RegisterStorageUnavailable`] or [`VmError::CallStackUnavailable`].
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn enter_call(
        &mut self,
        func: FuncIdx,
        num_registers: u32,
        return_dst: Reg,
        arg_base: Reg,
        argc: u16,
        pc: u32,
        tenv: Option<Rc<Vec<ClosedArg>>>,
        callee: Option<Value>,
        limits: &Limits,
    ) -> Result<(), VmError> {
        let ext = FrameExt::new(tenv, callee, FrameKind::Ordinary);
        let total = match self.admit_frame(func, num_registers, limits) {
            Ok(t) => t,
            Err(e) => {
                self.release_ext(ext);
                return Err(e);
            }
        };
        let k = u32::from(argc).min(num_registers);
        {
            let caller = self.top();
            for i in 0..k {
                if let Err(e) = caller.read(Reg(arg_base.0 + i), pc) {
                    self.release_ext(ext);
                    return Err(e);
                }
            }
        }
        self.enter_admitted(
            func,
            num_registers,
            return_dst,
            arg_base,
            argc,
            total,
            ext,
            limits,
        )
    }

    /// [`ExecState::enter_call`] for a caller that has already checked, in this instruction and with no change in
    /// between, that every argument register is initialized (the interpreter's call paths do so first, for error
    /// precedence): admission, then the same reservation and push, without reading the arguments again.
    ///
    /// # Errors
    /// The admission errors, [`VmError::RegisterStorageUnavailable`] or [`VmError::CallStackUnavailable`].
    #[allow(clippy::too_many_arguments)]
    #[inline]
    pub(crate) fn enter_call_args_checked(
        &mut self,
        func: FuncIdx,
        num_registers: u32,
        return_dst: Reg,
        arg_base: Reg,
        argc: u16,
        tenv: Option<Rc<Vec<ClosedArg>>>,
        callee: Option<Value>,
        limits: &Limits,
    ) -> Result<(), VmError> {
        let ext = FrameExt::new(tenv, callee, FrameKind::Ordinary);
        let total = match self.admit_frame(func, num_registers, limits) {
            Ok(t) => t,
            Err(e) => {
                self.release_ext(ext);
                return Err(e);
            }
        };
        self.enter_admitted(
            func,
            num_registers,
            return_dst,
            arg_base,
            argc,
            total,
            ext,
            limits,
        )
    }

    /// [`ExecState::enter_call`] for a call through a value held in the caller's register `callee`, with no type
    /// environment, when that register lies below the argument window: the activation borrows the value
    /// (see [`BORROWED`]) — no count change and no auxiliary entry. Same order, checks and errors as `enter_call`.
    /// Returns `Ok(false)` (nothing done) when the register is not borrowable; the caller then takes the owned path.
    ///
    /// # Errors
    /// As [`ExecState::enter_call`].
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn enter_call_borrowing(
        &mut self,
        func: FuncIdx,
        num_registers: u32,
        arg_base: Reg,
        argc: u16,
        pc: u32,
        callee: Reg,
        limits: &Limits,
    ) -> Result<bool, VmError> {
        if callee.0 >= arg_base.0 {
            return Ok(false);
        }
        let caller = self.stack.last().expect("a caller frame");
        let Some(slot) = u32::try_from(caller.base + callee.0 as usize)
            .ok()
            .filter(|s| s & BORROWED == 0)
        else {
            return Ok(false);
        };
        self.enter_call(
            func,
            num_registers,
            arg_base,
            arg_base,
            argc,
            pc,
            None,
            None,
            limits,
        )?;
        let rec = self.stack.last_mut().expect("the frame just pushed");
        debug_assert_eq!(rec.ext, NO_EXT);
        rec.ext = BORROWED | slot;
        Ok(true)
    }

    /// [`ExecState::enter_call_args_checked`] for an ordinary direct call of a non-generic function (the integrated call
    /// path): no type environment and no callee value, so no auxiliary entry — the same order, checks and
    /// errors, specialized at compile time.
    ///
    /// # Errors
    /// The admission errors, [`VmError::RegisterStorageUnavailable`] or [`VmError::CallStackUnavailable`].
    #[inline]
    pub(crate) fn enter_call_plain(
        &mut self,
        func: FuncIdx,
        num_registers: u32,
        return_dst: Reg,
        arg_base: Reg,
        argc: u16,
        limits: &Limits,
    ) -> Result<(), VmError> {
        let total = self.admit_frame(func, num_registers, limits)?;
        self.enter_admitted(
            func,
            num_registers,
            return_dst,
            arg_base,
            argc,
            total,
            None,
            limits,
        )
    }

    /// The call protocol after admission (`total` = the admitted logical aggregate) and after the arguments were
    /// checked initialized: reservations first (nothing changed on failure), then the window and the record.
    #[allow(clippy::too_many_arguments)]
    #[inline(always)]
    fn enter_admitted(
        &mut self,
        func: FuncIdx,
        num_registers: u32,
        return_dst: Reg,
        arg_base: Reg,
        argc: u16,
        total: u64,
        ext: Option<FrameExt>,
        limits: &Limits,
    ) -> Result<(), VmError> {
        macro_rules! fail_ext {
            ($e:expr) => {
                match $e {
                    Ok(v) => v,
                    Err(e) => {
                        self.release_ext(ext);
                        return Err(e);
                    }
                }
            };
        }
        let k = u32::from(argc).min(num_registers) as usize;
        // The verifier keeps the argument window inside the caller's window.
        let base = self.stack.last().expect("a caller frame").base + arg_base.0 as usize;
        let prev_len = self.regs.len();
        let prev_len_u32 = fail_ext!(Self::storage_len_u32(self.extent));
        let end = base + num_registers as usize;
        fail_ext!(self.reserve_for(end.max(prev_len) as u64, limits));
        fail_ext!(self.reserve_record());
        let cleanup_base = fail_ext!(self.cleanup_base_u32());
        if ext.is_some() {
            fail_ext!(self.reserve_ext());
        }
        // Nothing has changed so far. Caller residues in the callee's non-parameter registers inside the existing
        // storage are released if they own a reference: an inline residue is left in place —
        // the verifier proves the callee writes each of these registers before reading it
        // (`UseOfUninitializedRegister`), so the stale scalar is unobservable; past the storage's end registers are
        // appended uninitialized.
        // Shadow mode (debug / `shadow-evidence`) resets them to uninitialized, so a verifier gap in the initialization
        // rules is still caught as a controlled `UninitializedRegister` by debug tests and fuzzing.
        let reset = crate::exec::shadow_evidence();
        for slot in &mut self.regs[base + k..end.min(prev_len)] {
            if !slot.owns_nothing() {
                release_owned(&mut self.heap, std::mem::replace(slot, Slot::Uninitialized));
            } else if reset {
                *slot = Slot::Uninitialized;
            }
        }
        if end > prev_len {
            self.regs.resize_with(end, || Slot::Uninitialized);
        }
        self.note_peaks();
        self.logical_active = total;
        // Every frame's window starts at or below the sum of the sizes of the frames under it, so the callee's end and
        // the active extent stay within the logical total; the storage may keep an owning-nothing tail left by fast
        // returns above the extent, never beyond `max_total_registers`.
        let ext = self.push_ext(ext);
        self.stack.push(Frame {
            func,
            size: num_registers,
            return_dst,
            prev_len: prev_len_u32,
            cleanup_base,
            ext,
            base,
            pc: 0,
        });
        self.extent = self.extent.max(end);
        Ok(())
    }

    /// The lean entry of a load-time-proven direct call ([`crate::compact::CInstr::CallFast`]).
    /// The frame size and the argument count/types/initialization were proven at load time; the hard logical limits
    /// (call depth, aggregate registers) are checked here with the same errors and before any effect, exactly as
    /// [`Self::admit_frame`]. No per-call peak bookkeeping: storage reclamation happens at quiescent points (general
    /// returns and run end), with retention bounded by the peak admitted storage.
    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn fast_enter(
        &mut self,
        func: FuncIdx,
        num_registers: u32,
        return_dst: Reg,
        arg_base: Reg,
        argc: u16,
        residues: bool,
        limits: &Limits,
    ) -> Result<(), VmError> {
        if self.stack.len() as u64 >= u64::from(limits.max_call_depth) {
            return Err(VmError::CallDepthExceeded {
                max: limits.max_call_depth,
            });
        }
        let total = self
            .logical_active
            .checked_add(u64::from(num_registers))
            .filter(|t| *t <= limits.max_total_registers)
            .ok_or(VmError::TotalFrameRegistersExceeded {
                max: limits.max_total_registers,
            })?;
        let (base, caller_end) = {
            let caller = self.stack.last().expect("a caller frame");
            (
                caller.base + arg_base.0 as usize,
                caller.base + caller.size as usize,
            )
        };
        let end = base + num_registers as usize;
        let prev_len = self.regs.len();
        let prev_len_u32 = Self::storage_len_u32(self.extent)?;
        if end > prev_len {
            self.reserve_for(end as u64, limits)?;
        }
        if self.stack.len() == self.stack.capacity() {
            self.reserve_record()?;
        }
        let cleanup_base = self.cleanup_base_u32()?;
        // Nothing has changed so far. Residue references are released here, eagerly (deferring their release would
        // change heap-limit outcomes and differ between shadow and release builds).
        // `residues == false` (load time) — the residue range inside the caller's window misses
        // the caller's reference-register set, so nothing is visited there; the part past the caller's window is walked
        // below exactly when an ancestor's window extends past it. Release stays eager and identical in effect.
        let k = usize::from(argc).min(num_registers as usize);
        let reset = crate::exec::shadow_evidence();
        let range = base + k..end.min(prev_len);
        // Past the caller's own window, only an ancestor whose window extends further can have left dead
        // references; that is the case exactly when the active extent exceeds the caller's end (O(1)). Then that part
        // is walked (references released); every slot at or above the extent owns nothing.
        if !residues && self.extent > caller_end {
            let lo = (base + k).max(caller_end);
            let hi = end.min(self.extent).max(lo);
            for slot in &mut self.regs[lo..hi] {
                if !slot.owns_nothing() {
                    release_owned(&mut self.heap, std::mem::replace(slot, Slot::Uninitialized));
                }
            }
        }
        if residues {
            for slot in &mut self.regs[range] {
                if !slot.owns_nothing() {
                    release_owned(&mut self.heap, std::mem::replace(slot, Slot::Uninitialized));
                } else if reset {
                    *slot = Slot::Uninitialized;
                }
            }
        } else if reset {
            // Shadow mode checks the load-time claim instead of walking over it.
            for slot in &mut self.regs[range] {
                assert!(
                    slot.owns_nothing(),
                    "residue flag contradicted: a reference in a skipped residue range (an analysis defect)"
                );
                *slot = Slot::Uninitialized;
            }
        }
        if end > prev_len {
            self.regs.resize_with(end, || Slot::Uninitialized);
        }
        self.logical_active = total;
        self.stack.push(Frame {
            func,
            size: num_registers,
            return_dst,
            prev_len: prev_len_u32,
            cleanup_base,
            ext: NO_EXT,
            base,
            pc: 0,
        });
        self.extent = self.extent.max(end);
        Ok(())
    }

    /// [`Self::fast_enter`] for an evidence-proven indirect call whose callee register lies below the
    /// argument window (it outlives the activation, so the callee is borrowed, as [`Self::enter_call_borrowing`]).
    /// `Ok(false)`: not borrowable (nothing done).
    #[inline]
    pub(crate) fn fast_enter_borrowing(
        &mut self,
        func: FuncIdx,
        num_registers: u32,
        arg_base: Reg,
        argc: u16,
        callee: Reg,
        limits: &Limits,
    ) -> Result<bool, VmError> {
        let caller = self.stack.last().expect("a caller frame");
        let Some(slot) = u32::try_from(caller.base + callee.0 as usize)
            .ok()
            .filter(|s| s & BORROWED == 0)
        else {
            return Ok(false);
        };
        self.fast_enter(func, num_registers, arg_base, arg_base, argc, true, limits)?;
        let rec = self.stack.last_mut().expect("the frame just pushed");
        rec.ext = BORROWED | slot;
        Ok(true)
    }

    /// Whether the top frame can take [`Self::fast_return`]: it has a caller, no auxiliary entry (an ordinary
    /// activation: plain, or an indirect call borrowing its callee) and no registered cleanup entries (otherwise the general path reports).
    #[inline(always)]
    pub(crate) fn fast_return_eligible(&self) -> bool {
        let n = self.stack.len();
        n >= 2 && {
            let rec = &self.stack[n - 1];
            // An ordinary activation: no auxiliary entry, or a borrowed callee (no entry either).
            (rec.ext == NO_EXT || rec.ext & BORROWED != 0)
                && self.cleanups.len() <= rec.cleanup_base as usize
        }
    }

    /// The lean return of a load-time-proven return (the result type was proven at load time). Same effects as
    /// [`Self::return_to_caller`] except the per-return shrink policy (deferred to quiescent points: the storage keeps
    /// its high-water length, owning nothing above the extent).
    #[inline(always)]
    pub(crate) fn fast_return(&mut self, src: Option<Reg>, refs: bool) {
        debug_assert!(self.fast_return_eligible());
        // Format v9: a function that opens an upvalue never takes this path (`CompactCode::build` lowers its returns to
        // the general dispatch, which closes them); a frame's open upvalues are all its own.
        debug_assert!(!self.top_has_open_upvals());
        let n = self.stack.len();
        let rec = &self.stack[n - 1];
        let dst = rec.return_dst;
        // The common case: a register result, a window with no reference to visit, and a destination that owns
        // nothing. The result then moves by exchanging the two whole slots (`slice::swap`: one 16-byte copy each way)
        // instead of being moved out and back in, which LLVM lowered as the tag plus the slot's other 15 bytes copied
        // through a stack temporary in two overlapping 8-byte halves (a reload that cannot be store-forwarded). Same
        // effects as the general path below, whose order matters only when the window is visited: the callee's
        // register is left uninitialized, the destination holds the result, the destination's previous content (it
        // owns nothing) is discarded without a release, and the frame's accounting is released and the frame popped.
        if let Some(r) = src {
            if !(refs || crate::exec::shadow_evidence()) {
                let from = rec.base + r.0 as usize;
                let to = self.stack[n - 2].base + dst.0 as usize;
                if self.regs[to].owns_nothing() {
                    debug_assert!(matches!(self.regs[from], Slot::Value(_)));
                    // `from == to`: the result is already in place (taking it and storing it back changes nothing).
                    if from != to {
                        self.regs.swap(from, to);
                        self.regs[from] = Slot::Uninitialized;
                    }
                    let rec = &self.stack[n - 1];
                    self.logical_active -= u64::from(rec.size);
                    self.extent = rec.prev_len as usize;
                    self.stack.truncate(n - 1);
                    return;
                }
            }
        }
        let result = match src {
            Some(r) => {
                std::mem::replace(&mut self.regs[rec.base + r.0 as usize], Slot::Uninitialized)
            }
            None => Slot::Value(Value::Unit),
        };
        debug_assert!(matches!(result, Slot::Value(_)));
        // A function whose reference-register set is empty (load time) wrote no reference in
        // its window; visiting an empty set releases nothing, so only its accounting is released (shadow mode still
        // visits and checks the window). An ancestor's dead reference lying in the window stays owned by that active
        // ancestor's frame and is released with it.
        let prev_len = if refs || crate::exec::shadow_evidence() {
            self.release_window_refs()
        } else {
            let rec = &self.stack[n - 1];
            self.logical_active -= u64::from(rec.size);
            rec.prev_len as usize
        };
        self.extent = prev_len;
        self.stack.truncate(n - 1);
        let caller = &self.stack[n - 2];
        let slot = &mut self.regs[caller.base + dst.0 as usize];
        if slot.owns_nothing() {
            *slot = result;
        } else {
            let old = std::mem::replace(slot, result);
            release_owned(&mut self.heap, old);
        }
    }

    /// The storage length as stored in a frame record (`u32`). The storage never exceeds `max_total_registers`
    /// (`<= 2^27`, a supported ceiling), so this cannot fail for an admitted frame; it is checked anyway, before any
    /// change, and reported as a storage refusal.
    fn storage_len_u32(len: usize) -> Result<u32, VmError> {
        u32::try_from(len).map_err(|_| VmError::RegisterStorageUnavailable {
            requested_slots: len as u64,
        })
    }

    /// The cleanup stack's length as stored in a frame record (`u32`): at most `max_cleanup_entries` (a `u32`), so this
    /// cannot fail; it is checked anyway, before any change.
    fn cleanup_base_u32(&self) -> Result<u32, VmError> {
        u32::try_from(self.cleanups.len()).map_err(|_| VmError::CallStackUnavailable {
            requested_frames: self.stack.len() as u64 + 1,
        })
    }

    /// Room for one more auxiliary entry, reserved before any change (same growth policy and refusal as the frame
    /// records: the table never holds more entries than there are frames).
    #[inline]
    fn reserve_ext(&mut self) -> Result<(), VmError> {
        if self.aux.len() < self.aux.capacity() {
            return Ok(());
        }
        self.grow_ext()
    }

    /// The growth path of [`ExecState::reserve_ext`] (out of line).
    #[cold]
    #[inline(never)]
    fn grow_ext(&mut self) -> Result<(), VmError> {
        let len = self.aux.len();
        let target = self
            .aux
            .capacity()
            .saturating_mul(2)
            .max(RECORD_INITIAL)
            .min(self.limit_depth.max(len + 1));
        try_reserve(&mut self.aux, target - len).map_err(|()| VmError::CallStackUnavailable {
            requested_frames: target as u64,
        })
    }

    /// Installs the run's reference-register sets before the first instruction.
    pub(crate) fn set_refsets(&mut self, sets: crate::compact::RefSets) {
        self.refsets = Some(sets);
    }

    /// The kind of frame `i` (bottom = 0).
    #[must_use]
    pub(crate) fn kind_at(&self, i: usize) -> &FrameKind {
        ext_of(&self.stack[i], &self.aux).map_or(ORDINARY, |e| &e.kind)
    }

    /// The type environment of the top frame (`None`: no frame or a non-generic function).
    #[must_use]
    pub(crate) fn top_tenv(&self) -> Option<&Rc<Vec<ClosedArg>>> {
        self.stack
            .last()
            .and_then(|r| ext_of(r, &self.aux))
            .and_then(|e| e.tenv.as_ref())
    }

    /// The top frame's type environment (empty for a non-generic function or no frame) and the step counter, borrowed
    /// together (type-argument resolution reads the one and charges the other).
    pub(crate) fn top_tenv_and_steps(&mut self) -> (&[ClosedArg], &mut u64) {
        let tenv = self
            .stack
            .last()
            .and_then(|r| ext_of(r, &self.aux))
            .and_then(|e| e.tenv.as_deref())
            .map_or(&[][..], Vec::as_slice);
        (tenv, &mut self.steps)
    }

    /// The top frame's first cleanup index.
    #[must_use]
    pub(crate) fn cleanup_base_at(&self, i: usize) -> usize {
        self.stack[i].cleanup_base as usize
    }

    /// Pushes an activation's auxiliary entry (room reserved by [`ExecState::reserve_ext`]); returns its index or
    /// [`NO_EXT`].
    #[inline]
    fn push_ext(&mut self, ext: Option<FrameExt>) -> u32 {
        match ext {
            None => NO_EXT,
            Some(e) => {
                debug_assert!(self.aux.len() < self.aux.capacity());
                // At most one entry per frame, and frames are bounded by `max_call_depth` (<= 2^22).
                let i = self.aux.len() as u32;
                self.aux.push(e);
                i
            }
        }
    }

    /// Ends a refused activation's auxiliary state: its callee reference is released.
    fn release_ext(&mut self, ext: Option<FrameExt>) {
        if let Some(FrameExt {
            callee: Some(c), ..
        }) = ext
        {
            c.release(&mut self.heap);
        }
    }

    /// Removes the auxiliary entry of `rec` (the top frame being released), if any.
    #[inline]
    fn pop_ext(&mut self, rec: &Frame) -> Option<FrameExt> {
        if rec.ext & BORROWED != 0 {
            return None;
        }
        debug_assert_eq!(
            rec.ext as usize + 1,
            self.aux.len(),
            "auxiliary entries are LIFO"
        );
        self.aux.pop()
    }

    /// Releases the top frame's window and record (v7): the part of its window inside the storage as it was when the
    /// frame was pushed (`[base, min(end, prev_len))`, possibly overlapping its caller's registers at and above the
    /// call's argument window) is reset to uninitialized, dropping the frame's values in index order; then the storage
    /// returns to `prev_len` (dropping anything the frame or its callees appended). The caller's registers in
    /// `[callee end, prev_len)` are not touched: they hold the caller's own dead values (or were reset by a deeper
    /// frame's release) and the verifier rejects reading them.
    /// `UpvalOpen` (format v9): a new reference to the top frame's open upvalue for its register `src` — the existing
    /// one if the variable is already open, else a new `OpenCell` object (charged to the heap limits, the list's
    /// capacity reserved first) recorded in the open list. The register must hold a value.
    ///
    /// # Errors
    /// [`VmError::UninitializedRegister`], a heap limit or storage error, or [`VmError::HeapIntegrity`].
    pub(crate) fn upval_open(
        &mut self,
        src: Reg,
        pc: u32,
        limits: &Limits,
    ) -> Result<Value, VmError> {
        let rec = self.stack.last().expect("non-empty stack while running");
        let (func, base) = (rec.func, rec.base);
        let regs = &self.regs[base..base + rec.size as usize];
        read_slot(func, regs, src, pc)?;
        let abs = base + src.0 as usize;
        let abs32 = u32::try_from(abs).map_err(|_| VmError::HeapIntegrity)?;
        for (i, h) in self.upvals.iter().rev() {
            if (*i as usize) < base {
                break;
            }
            if *i == abs32 {
                return self
                    .heap
                    .dup(h)
                    .map(Value::Obj)
                    .map_err(|e| VmError::from_heap(e, limits));
            }
        }
        self.upvals
            .try_reserve(1)
            .map_err(|_| VmError::HeapStorageUnavailable)?;
        let v = crate::value::alloc_or_release(&mut self.heap, HObj::OpenCell(abs32))
            .map_err(|e| VmError::from_heap(e, limits))?;
        let Value::Obj(h) = &v else {
            return Err(VmError::HeapIntegrity);
        };
        let listed = match self.heap.dup(h) {
            Ok(l) => l,
            Err(e) => {
                v.release(&mut self.heap);
                return Err(VmError::from_heap(e, limits));
            }
        };
        self.upvals.push((abs32, listed));
        Ok(v)
    }

    /// `UpvalClose` (format v9): closes the top frame's open upvalue for its register `reg`, if any — the object's
    /// content becomes a new reference to the register's value (the register keeps its own), and the list's reference
    /// is released. Nothing happens when the variable is not open.
    ///
    /// # Errors
    /// A count overflow ([`VmError::from_heap`]) or [`VmError::HeapIntegrity`]; nothing is changed then.
    pub(crate) fn upval_close(&mut self, reg: Reg, limits: &Limits) -> Result<(), VmError> {
        if self.close_reg(reg, limits)? {
            #[cfg(test)]
            UPVAL_CLOSES.with(|c| c.set((c.get().0 + 1, c.get().1, c.get().2)));
        }
        Ok(())
    }

    /// Closes the top frame's open upvalue for `reg` with a new reference to its value; whether one was open.
    fn close_reg(&mut self, reg: Reg, limits: &Limits) -> Result<bool, VmError> {
        let base = self.stack.last().map_or(0, |r| r.base);
        let abs = base + reg.0 as usize;
        let mut at = None;
        for (k, (i, _)) in self.upvals.iter().enumerate().rev() {
            if (*i as usize) < base {
                break;
            }
            if *i as usize == abs {
                at = Some(k);
                break;
            }
        }
        let Some(k) = at else { return Ok(false) };
        let v = match self.regs.get(abs) {
            Some(Slot::Value(v)) => v
                .dup(&mut self.heap)
                .map_err(|e| VmError::from_heap(e, limits))?,
            _ => return Err(VmError::HeapIntegrity),
        };
        let (_, h) = self.upvals.remove(k);
        self.close_one(h, abs, v);
        Ok(true)
    }

    /// Closes every open upvalue at or above the absolute register index `from` (a frame's base, or 0 at teardown),
    /// before those registers are released: each object's content becomes the register's value, **moved** out of the
    /// register (the register is released right after by the caller; no count changes), and the list's reference is
    /// released. Infallible: a register that is not a value (a broken invariant) latches a heap integrity fault, so the
    /// run ends with [`VmError::HeapIntegrity`].
    pub(crate) fn close_upvals_from(&mut self, from: usize, at_teardown: bool) {
        let _ = at_teardown; // path evidence only (tests)
        while let Some(&(i, _)) = self.upvals.last() {
            let i = i as usize;
            if i < from {
                break;
            }
            let (_, h) = self.upvals.pop().expect("checked non-empty");
            #[cfg(test)]
            UPVAL_CLOSES.with(|c| {
                let (a, b, t) = c.get();
                c.set(if at_teardown {
                    (a, b, t + 1)
                } else {
                    (a, b + 1, t)
                });
            });
            let v = match self
                .regs
                .get_mut(i)
                .map(|s| std::mem::replace(s, Slot::Uninitialized))
            {
                Some(Slot::Value(v)) => v,
                _ => {
                    self.heap.latch_fault();
                    Value::Unit
                }
            };
            self.close_one(h, i, v);
        }
    }

    /// The general return's closing (format v9): [`Self::close_upvals_from`] for the top frame, except that the
    /// returned register `keep` (if open) is closed with a new reference (the return still moves its value out).
    ///
    /// # Errors
    /// A count overflow ([`VmError::from_heap`]); the upvalues not yet closed stay open (closed by the unwinding).
    #[inline(never)]
    pub(crate) fn close_top_upvals(
        &mut self,
        keep: Option<Reg>,
        limits: &Limits,
    ) -> Result<(), VmError> {
        let base = self.stack.last().map_or(0, |r| r.base);
        if let Some(r) = keep {
            if self.close_reg(r, limits)? {
                #[cfg(test)]
                UPVAL_CLOSES.with(|c| c.set((c.get().0, c.get().1 + 1, c.get().2)));
            }
        }
        self.close_upvals_from(base, false);
        Ok(())
    }

    /// Whether any upvalue is open (format v9): one load and compare, so that the general return of a program that never
    /// opens one pays nothing more (the closing itself is out of line).
    #[inline]
    #[must_use]
    pub(crate) fn has_open_upvals(&self) -> bool {
        !self.upvals.is_empty()
    }

    /// Whether the top frame has an open upvalue (format v9; a frame exit path closes them first).
    #[must_use]
    pub(crate) fn top_has_open_upvals(&self) -> bool {
        let base = self.stack.last().map_or(0, |r| r.base);
        self.upvals.last().is_some_and(|(i, _)| *i as usize >= base)
    }

    /// The number of open upvalues (test evidence).
    #[cfg(test)]
    #[must_use]
    pub(crate) fn open_upval_count(&self) -> usize {
        self.upvals.len()
    }

    /// Replaces the open object `h` (for register `abs`) by a closed cell holding `v` and releases the list's
    /// reference `h`. An object that is not this register's open upvalue latches an integrity fault (`v` released).
    fn close_one(&mut self, h: crate::rheap::Handle, abs: usize, v: Value) {
        match self.heap.get_mut_shared(&h) {
            Ok(p) if matches!(&*p, HObj::OpenCell(i) if *i as usize == abs) => *p = HObj::Cell(v),
            _ => {
                self.heap.latch_fault();
                v.release(&mut self.heap);
            }
        }
        self.heap.release(h);
    }

    fn release_top(&mut self) -> Option<Frame> {
        if self.stack.is_empty() {
            return None;
        }
        let base = self.stack.last().map_or(0, |r| r.base);
        self.close_upvals_from(base, false);
        self.release_top_window();
        let frame = self.stack.pop().expect("checked non-empty");
        if let Some(FrameExt {
            callee: Some(c), ..
        }) = self.pop_ext(&frame)
        {
            c.release(&mut self.heap);
        }
        self.after_release();
        Some(frame)
    }

    /// Resets the top frame's window inside the storage as it was at its call and truncates the storage back to that
    /// length (see [`ExecState::release_top`]); the record stays. Requires a frame.
    #[inline]
    fn release_top_window(&mut self) {
        // `prev_len` is the extent before the frame was pushed: the storage returns to it (the frame's part and any
        // high-water tail own nothing after the release).
        let prev_len = self.release_window_refs();
        debug_assert!(self.regs[prev_len.min(self.regs.len())..]
            .iter()
            .all(Slot::owns_nothing));
        self.regs.truncate(prev_len);
        self.extent = prev_len;
    }

    /// The top frame's window release without the storage truncation (the fast return keeps the storage at its
    /// high-water length; every slot above the active frames owns nothing). Returns the
    /// frame's `prev_len`.
    #[inline(always)]
    fn release_window_refs(&mut self) -> usize {
        let rec = self.stack.last().expect("a frame to release");
        let (func, base, end, prev_len) = (
            rec.func.0,
            rec.base,
            rec.base + rec.size as usize,
            rec.prev_len as usize,
        );
        self.logical_active -= u64::from(rec.size);
        // The whole window inside the storage is released (also the part above `prev_len`, which the truncation
        // below discards): no slot holding a heap reference is ever dropped without its release. With the function's
        // reference-register set, the part above `prev_len` visits only the set's registers: every other slot
        // provably holds no reference and is discarded by the truncation (slot order is unchanged: ascending).
        // Only the window's reference-register set members are visited — those holding a
        // reference are released (ascending order, as before); every other slot provably holds an inline value or
        // nothing. Inline values at or below the call-time storage length are left in place: the caller never reads a
        // register at or above its call base before redefining it (`ReadAfterCallWindow`), and a later callee writes
        // before reading (`UseOfUninitializedRegister`). Above that length the truncation discards them.
        let upto = end.min(self.regs.len());
        if base < upto {
            match self.refsets.as_ref().map(|r| r.of(func)) {
                Some(set) => {
                    if crate::exec::shadow_evidence() {
                        for (k, slot) in self.regs[base..upto].iter().enumerate() {
                            assert!(
                                set.contains(k as u32) || slot.owns_nothing(),
                                "reference-register set contradicted: function {func} register {k} holds a heap \
                                 reference outside its set (an analysis defect)"
                            );
                        }
                    }
                    // Shadow mode resets the part kept in storage to uninitialized.
                    if crate::exec::shadow_evidence() {
                        let mid = prev_len.clamp(base, upto);
                        for slot in &mut self.regs[base..mid] {
                            if slot.owns_nothing() {
                                *slot = Slot::Uninitialized;
                            }
                        }
                    }
                    // Window offsets fit u32 (frames are at most `max_frame_registers`, a u32).
                    for r in set.members_in(0, (upto - base) as u32) {
                        let slot = &mut self.regs[base + r as usize];
                        if !slot.owns_nothing() {
                            release_owned(
                                &mut self.heap,
                                std::mem::replace(slot, Slot::Uninitialized),
                            );
                        }
                    }
                }
                // No set (a state built directly, e.g. by a test): every slot; shadow mode also resets the part kept
                // in storage, as with a set.
                _ => {
                    if crate::exec::shadow_evidence() {
                        let mid = prev_len.clamp(base, upto);
                        for slot in &mut self.regs[base..mid] {
                            if slot.owns_nothing() {
                                *slot = Slot::Uninitialized;
                            }
                        }
                    }
                    for slot in &mut self.regs[base..upto] {
                        if !slot.owns_nothing() {
                            release_owned(
                                &mut self.heap,
                                std::mem::replace(slot, Slot::Uninitialized),
                            );
                        }
                    }
                }
            }
        }
        prev_len
    }

    /// After a record was removed: releases everything when no frame is left, otherwise applies the shrink policy.
    #[inline]
    fn after_release(&mut self) {
        if self.stack.is_empty() {
            // Nothing is active any more: release the storage entirely.
            self.regs = Storage::default();
            self.stack = Vec::new();
            self.aux = Vec::new();
            self.recent_peak = 0;
            self.recent_depth = 0;
            self.logical_active = 0;
            self.extent = 0;
        } else {
            self.maybe_shrink();
        }
    }

    /// An ordinary return to a caller (v7, the interpreter's integrated path): moves the result out of the top frame's
    /// register `src` (`Unit` for `None`; the caller checked it initialized and typed), releases the frame's window and
    /// record in place (no copy of the record), then moves the result into the caller's return destination — slot to
    /// slot, never through a temporary returned by value. Drop order is the general path's: the callee's other values
    /// (index order), then the record, then the destination's previous value.
    ///
    /// # Panics
    /// If the top frame has no caller or `src` is not an initialized register of it (both excluded by the caller).
    #[inline]
    pub(crate) fn return_to_caller(&mut self, src: Option<Reg>) {
        debug_assert!(!self.top_has_open_upvals(), "format v9: see `fast_return`");
        let n = self.stack.len();
        debug_assert!(n >= 2, "an integrated return has a caller");
        let rec = &self.stack[n - 1];
        debug_assert!(matches!(
            ext_of(rec, &self.aux).map_or(ORDINARY, |e| &e.kind),
            FrameKind::Ordinary
        ));
        let dst = rec.return_dst;
        let result = match src {
            Some(r) => {
                std::mem::replace(&mut self.regs[rec.base + r.0 as usize], Slot::Uninitialized)
            }
            None => Slot::Value(Value::Unit),
        };
        debug_assert!(matches!(result, Slot::Value(_)));
        self.release_top_window();
        let rec = self.stack[n - 1];
        if let Some(FrameExt {
            callee: Some(c), ..
        }) = self.pop_ext(&rec)
        {
            c.release(&mut self.heap);
        }
        self.stack.truncate(n - 1);
        self.after_release();
        let caller = &self.stack[n - 2];
        let slot = &mut self.regs[caller.base + dst.0 as usize];
        if slot.owns_nothing() {
            *slot = result; // no reference held: a plain store
        } else {
            let old = std::mem::replace(slot, result);
            release_owned(&mut self.heap, old);
        }
    }

    /// Releases the top frame for a return: moves its result out of register `src` (the caller checked it initialized;
    /// `Unit` for `None`), releases the frame's window (dropping its registers' values in index order) and then its
    /// record, and applies the shrink policy. Returns the result, the return destination and the frame kind.
    ///
    /// # Panics
    /// If there is no frame, or `src` is not an initialized register of it (both excluded by the caller's checks).
    pub(crate) fn finish_return(&mut self, src: Option<Reg>) -> (Value, Reg, FrameKind) {
        debug_assert!(
            !self.top_has_open_upvals(),
            "format v9: closed by `close_top_upvals` first"
        );
        let rec = self.stack.last_mut().expect("returning frame");
        let result = match src {
            Some(r) => {
                let slot = self.regs[rec.base..rec.base + rec.size as usize]
                    .get_mut(r.0 as usize)
                    .expect("the returned register is in the frame's window");
                match std::mem::replace(slot, Slot::Uninitialized) {
                    Slot::Value(v) => v,
                    Slot::Uninitialized => {
                        unreachable!("the returned register was checked initialized")
                    }
                }
            }
            None => Value::Unit,
        };
        let return_dst = rec.return_dst;
        let kind = match ext_of(rec, &self.aux) {
            None => FrameKind::Ordinary,
            Some(_) => {
                let i = rec.ext as usize;
                std::mem::replace(&mut self.aux[i].kind, FrameKind::Ordinary)
            }
        };
        // The auxiliary entry (now holding no frame kind payload) is dropped by the release; the record is plain data.
        let _ = self.release_top();
        (result, return_dst, kind)
    }

    /// Pops the top frame, releasing its window (its registers' values dropped in index order) before its record, and
    /// applying the shrink policy. Returns the record.
    pub fn pop(&mut self) -> Option<Frame> {
        self.release_top()
    }
}

/// Shadow re-checks of the frames the switch window creates and releases ([`HotSwitch::call_commit_base`],
/// [`HotSwitch::return_commit`]): the same load-time claims that the driver's shadow mode checks at
/// [`ExecState::fast_enter`] (`residues == false`) and at [`ExecState::release_window_refs`] (with an empty
/// reference-register set), checked and reset in the same way, so that a frame entered or released inside the window
/// is re-checked at its own site rather than only when a later driver release happens to reach the same slots.
/// Shadow builds only (debug and `shadow-evidence`); release builds contain none of it.
#[cfg(any(debug_assertions, feature = "shadow-evidence"))]
impl HotSwitch<'_> {
    /// An eligible in-window self call (arguments at `arg_base` of the top frame, `argc` of them, a callee of `nregs`
    /// registers), before its commit: the callee's residue range `[base + min(argc, nregs), base + nregs)` holds no
    /// reference — `residues == false` (the range misses the caller's reference-register set inside the caller's
    /// window) and the active extent ends at the caller's window (`call_plan`), so nothing past it owns a reference —
    /// and is reset to uninitialized, as the driver's shadow entry does. The plan admitted only a window inside the
    /// storage's logical length.
    pub(crate) fn shadow_window_entry(&mut self, arg_base: Reg, argc: u16, nregs: u32) {
        #[cfg(test)]
        crate::exec::WINDOW_FRAME_RECHECKS.with(|c| c.set((c.get().0 + 1, c.get().1)));
        let base = self.stack.last().expect("a running frame").base + arg_base.0 as usize;
        let end = (base + nregs as usize).min(self.rlen());
        let lo = (base + usize::from(argc).min(nregs as usize)).min(end);
        for slot in &mut self.phys[lo..end] {
            assert!(
                slot.owns_nothing(),
                "residue flag contradicted: a reference in a skipped residue range at a switch-window call \
                 (an analysis defect)"
            );
            *slot = Slot::Uninitialized;
        }
    }

    /// An eligible in-window return (`refs == false`: the callee's reference-register set is empty) of the top frame,
    /// after its result moved to `p.to`: every other slot of the callee's window inside the storage holds no
    /// reference, and the part at or below the call-time storage length (`prev_len`) is reset to uninitialized, as the
    /// driver's shadow release does (where the result reaches its destination only after the release).
    fn shadow_window_return(&mut self, p: &RetPlan) {
        #[cfg(test)]
        {
            if crate::exec::WINDOW_RETURN_RECHECK_OFF.with(std::cell::Cell::get) {
                return;
            }
            crate::exec::WINDOW_FRAME_RECHECKS.with(|c| c.set((c.get().0, c.get().1 + 1)));
        }
        let rec = self.stack.last().expect("the returning frame");
        let (func, base) = (rec.func.0, rec.base);
        let upto = (base + p.size as usize).min(self.rlen());
        if base >= upto {
            return;
        }
        let mid = (p.prev_len as usize).clamp(base, upto);
        for (k, slot) in self.phys[base..upto].iter_mut().enumerate() {
            if base + k == p.to {
                continue;
            }
            assert!(
                slot.owns_nothing(),
                "reference-register set contradicted: function {func} register {k} holds a heap reference outside \
                 its set at a switch-window return (an analysis defect)"
            );
            if base + k < mid {
                *slot = Slot::Uninitialized;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A test string in the state's heap: the test keeps one reference (a "witness"), so `rc(&st, &w)` reads the
    /// object's exact reference count.
    struct Witness(Option<Value>);
    fn witness(st: &mut ExecState, s: &str) -> Witness {
        Witness(Some(
            crate::value::alloc_or_release(&mut st.heap, crate::value::HObj::Str(Rc::from(s)))
                .unwrap(),
        ))
    }
    impl Witness {
        /// A new owned reference to the witnessed object.
        fn val(&self, st: &mut ExecState) -> Value {
            self.0.as_ref().unwrap().dup(&mut st.heap).unwrap()
        }
        fn rc(&self, st: &ExecState) -> u32 {
            match self.0.as_ref().unwrap() {
                Value::Obj(h) => st.heap.rc(h).unwrap(),
                _ => unreachable!(),
            }
        }
        fn end(mut self, st: &mut ExecState) {
            self.0.take().unwrap().release(&mut st.heap);
        }
    }
    impl Drop for Witness {
        fn drop(&mut self) {
            if let Some(v) = self.0.take() {
                v.discard();
            }
        }
    }
    fn is_str(st: &ExecState, v: Result<&Value, VmError>, want: Option<&str>) -> bool {
        matches!(v, Ok(v) if v.as_str(&st.heap).is_some_and(|s| want.is_none_or(|w| &**s == w)))
    }
    use std::rc::Rc;

    fn lim(frame: u32, total: u64, depth: u32) -> Limits {
        Limits {
            max_frame_registers: frame,
            max_total_registers: total,
            max_call_depth: depth,
            ..Limits::default()
        }
    }

    /// Regression: a dead ancestor reference lying past the immediate caller's window is released when a deeper fast
    /// callee's window covers it, even when the call site's load-time residue flag is false — exactly as the general
    /// entry releases it (eager, no timing change).
    #[test]
    fn a_fast_return_restores_the_active_frames_extent() {
        // Both modes. `main` (2 registers) fast-enters G (6 registers) at its r1: G's window [1, 7) grows the storage
        // past `main`'s end. After G's fast return (no references), the extent is again the active frames' maximum end,
        // `main`'s 2 — not G's 7 — so a later trim, call-time length or ancestor-tail check sees only live windows.
        for shadow_off in [true, false] {
            crate::exec::NO_SHADOW.with(|c| c.set(shadow_off));
            let limits = Limits::default();
            let mut st = ExecState::with_handle_slots(0);
            push(&mut st, 2, &limits).unwrap();
            st.top_mut().write(Reg(1), Value::Int(5));
            st.fast_enter(FuncIdx(1), 6, Reg(0), Reg(1), 1, false, &limits)
                .unwrap();
            assert_eq!(st.extent, 7, "G's window end (shadow off: {shadow_off})");
            st.fast_return(Some(Reg(0)), false);
            assert_eq!(
                st.extent, 2,
                "the active frames' extent after the return (shadow off: {shadow_off})"
            );
            assert_eq!(st.top().read(Reg(0), 0), Ok(&Value::Int(5)));
        }
        crate::exec::NO_SHADOW.with(|c| c.set(false));
    }

    #[test]
    fn an_ancestor_reference_past_the_callers_window_is_released_at_fast_entry() {
        // Both modes: shadow off (as release builds run — the residue walk is skipped by the flag, so only the ancestor
        // walk can release the reference) and shadow on (debug).
        for shadow_off in [true, false] {
            crate::exec::NO_SHADOW.with(|c| c.set(shadow_off));
            let limits = Limits::default();
            let mut st = ExecState::with_handle_slots(0);
            let w = witness(&mut st, "dead");
            push(&mut st, 8, &limits).unwrap(); // `main`: 8 registers
            let v = w.val(&mut st);
            st.top_mut().write(Reg(4), v); // a dead `main` reference at r4
            st.top_mut().write(Reg(0), Value::Int(1));
            assert_eq!(w.rc(&st), 2, "held by the witness and by r4");
            // F: window [0, 2) (one argument), ends before `main`'s r4.
            st.fast_enter(FuncIdx(1), 2, Reg(0), Reg(0), 1, false, &limits)
                .unwrap();
            assert_eq!(w.rc(&st), 2, "F's window does not cover r4");
            // G from F: window [0, 8) covers `main`'s r4, past F's own window; the site's residue flag is false.
            st.fast_enter(FuncIdx(2), 8, Reg(0), Reg(0), 1, false, &limits)
                .unwrap();
            assert_eq!(
                w.rc(&st),
                1,
                "the ancestor reference is released at G's entry (shadow off: {shadow_off})"
            );
        }
        crate::exec::NO_SHADOW.with(|c| c.set(false));
    }

    /// No-walk boundary: when no ancestor extends past the caller (`extent == caller end`), a flag-false entry visits
    /// nothing — a reference the caller still holds below its window end, outside the residue range, is untouched.
    #[test]
    fn a_flag_false_entry_with_no_ancestor_past_the_caller_visits_nothing() {
        crate::exec::NO_SHADOW.with(|c| c.set(true));
        let limits = Limits::default();
        let mut st = ExecState::with_handle_slots(0);
        let w = witness(&mut st, "live");
        push(&mut st, 8, &limits).unwrap();
        let v = w.val(&mut st);
        st.top_mut().write(Reg(1), v); // the caller's reference at r1, below the call window
        st.top_mut().write(Reg(4), Value::Int(1));
        // Callee window [4, 8) ends exactly at the caller's end: extent == caller end, no ancestor past it.
        st.fast_enter(FuncIdx(1), 4, Reg(0), Reg(4), 1, false, &limits)
            .unwrap();
        assert_eq!(w.rc(&st), 2, "nothing released");
        crate::exec::NO_SHADOW.with(|c| c.set(false));
    }

    /// Regression: fast recursion leaves the storage at its high-water length; a frame appended afterwards
    /// (a cleanup frame) goes at the active extent, so the physical storage never exceeds the logical hard limit.
    #[test]
    fn an_appended_frame_after_fast_returns_stays_within_the_logical_limit() {
        let limits = Limits {
            max_total_registers: 64,
            ..Limits::default()
        };
        let mut st = ExecState::new();
        push(&mut st, 4, &limits).unwrap();
        // Fast recursion to the logical limit: each callee window starts at its caller's r2 (size 4).
        while st.active_registers() + 4 <= 64 {
            st.fast_enter(FuncIdx(0), 4, Reg(0), Reg(2), 0, true, &limits)
                .unwrap();
        }
        assert_eq!(
            st.fast_enter(FuncIdx(0), 4, Reg(0), Reg(2), 0, true, &limits)
                .unwrap_err(),
            VmError::TotalFrameRegistersExceeded { max: 64 }
        );
        let high = st.storage_stats().physical;
        while st.stack.len() > 1 {
            st.fast_return(None, true);
        }
        assert_eq!(
            st.storage_stats().physical,
            high,
            "high-water storage kept by fast returns"
        );
        // Appending 60 registers (the logical total allows 4 + 60): placed at the extent (4), not above the gap.
        push(&mut st, 60, &limits).unwrap();
        assert_eq!(st.active_registers(), 64);
        assert!(
            st.storage_stats().physical <= 64,
            "physical {} > logical limit",
            st.storage_stats().physical
        );
    }

    /// A state holding one frame of `n` registers (default limits).
    fn one(n: u32) -> ExecState {
        let mut st = ExecState::new();
        st.push_frame(
            FuncIdx(0),
            n,
            Reg(0),
            std::iter::empty(),
            None,
            None,
            FrameKind::Ordinary,
            &Limits::default(),
        )
        .expect("frame");
        st
    }

    fn push(st: &mut ExecState, n: u32, limits: &Limits) -> Result<(), VmError> {
        st.push_frame(
            FuncIdx(0),
            n,
            Reg(0),
            std::iter::empty(),
            None,
            None,
            FrameKind::Ordinary,
            limits,
        )
    }

    /// The interpreter's integrated entry (`enter_call_args_checked`) and return (`return_to_caller`) move values exactly
    /// as the general ones: the argument is passed in place (no clone), the callee's other values are dropped with its
    /// window, the result moves slot to slot into the caller's destination (the destination's previous value dropped).
    #[test]
    fn the_integrated_entry_and_return_move_and_drop_exactly() {
        let limits = Limits::default();
        let mut st = ExecState::with_handle_slots(0);
        let arg = witness(&mut st, "arg");
        let res = witness(&mut st, "res");
        let old = witness(&mut st, "old");
        push(&mut st, 4, &limits).unwrap();
        let v__ = old.val(&mut st);
        st.top_mut().write(Reg(0), v__);
        let v__ = arg.val(&mut st);
        st.top_mut().write(Reg(2), v__);
        st.enter_call_args_checked(FuncIdx(1), 3, Reg(0), Reg(2), 1, None, None, &limits)
            .unwrap();
        assert_eq!(arg.rc(&st), 2, "moved, not cloned");
        let v__ = res.val(&mut st);
        st.top_mut().write(Reg(1), v__);
        assert_eq!((st.storage_stats().physical, st.active_registers()), (5, 7));
        st.return_to_caller(Some(Reg(1)));
        assert_eq!(
            arg.rc(&st),
            1,
            "the argument dropped with the callee's window"
        );
        assert_eq!(
            res.rc(&st),
            2,
            "the result moved into the caller (no clone)"
        );
        assert_eq!(old.rc(&st), 1, "the destination's previous value dropped");
        assert!(is_str(&st, st.top().read(Reg(0), 0), Some("res")));
        assert!(st.top().read(Reg(2), 0).is_err() && st.top().read(Reg(3), 0).is_err());
        assert_eq!((st.storage_stats().physical, st.active_registers()), (4, 4));
    }

    /// Compact records: an ordinary direct call of a non-generic function pushes no auxiliary entry; an
    /// activation with a callee value, a type environment or a cleanup kind pushes exactly one, LIFO with its frame; the
    /// callee reference is released when its frame ends (normal return, pop, or a refused entry), and a refused entry
    /// leaves the table unchanged.
    /// An inline value left by a released or entered window stays in place in release builds; shadow mode (every test
    /// build) resets it, so the register reads as uninitialized there.
    fn assert_inline_kept(st: &ExecState, r: u32, v: i64) {
        let top = st.top();
        let got = top.read(Reg(r), 0);
        if crate::exec::shadow_evidence() {
            assert!(got.is_err(), "shadow mode resets r{r}");
        } else {
            assert!(
                matches!(got, Ok(Value::Int(x)) if *x == v),
                "r{r} keeps {v}"
            );
        }
    }

    #[test]
    fn auxiliary_entries_exist_only_for_rare_activations_and_follow_their_frames() {
        let limits = Limits::default();
        let mut st = ExecState::with_handle_slots(0);
        let callee = witness(&mut st, "callee");
        push(&mut st, 4, &limits).unwrap();
        assert_eq!(
            st.aux.len(),
            0,
            "an ordinary activation has no auxiliary entry"
        );
        st.top_mut().write(Reg(2), Value::Int(1));
        st.enter_call_args_checked(FuncIdx(1), 2, Reg(0), Reg(2), 1, None, None, &limits)
            .unwrap();
        assert_eq!(st.aux.len(), 0, "an ordinary direct call pushes nothing");
        assert!(matches!(st.top().kind(), FrameKind::Ordinary));
        assert!(st.top().tenv().is_none());
        // A call through a value: one entry, holding one owned reference.
        let c = callee.val(&mut st);
        st.top_mut().write(Reg(1), Value::Int(2));
        st.enter_call_args_checked(FuncIdx(2), 2, Reg(0), Reg(1), 1, None, Some(c), &limits)
            .unwrap();
        assert_eq!((st.aux.len(), st.stack.last().unwrap().ext), (1, 0));
        assert_eq!(callee.rc(&st), 2, "the activation holds one reference");
        // A generic activation above it: a second entry, LIFO.
        let env = Rc::new(Vec::new());
        st.push_frame(
            FuncIdx(3),
            1,
            Reg(0),
            std::iter::empty(),
            Some(env),
            None,
            FrameKind::Ordinary,
            &limits,
        )
        .unwrap();
        assert_eq!((st.aux.len(), st.stack.last().unwrap().ext), (2, 1));
        assert!(st.top().tenv().is_some());
        // A refused entry (depth) leaves the table unchanged and releases the callee it was given.
        let c = callee.val(&mut st);
        let tight = Limits {
            max_call_depth: 4,
            ..limits
        };
        assert!(st
            .push_frame(
                FuncIdx(4),
                1,
                Reg(0),
                std::iter::empty(),
                None,
                Some(c),
                FrameKind::CleanupUnwind,
                &tight,
            )
            .is_err());
        assert_eq!(st.aux.len(), 2);
        assert_eq!(
            callee.rc(&st),
            2,
            "the refused entry's reference was released"
        );
        st.pop();
        assert_eq!(st.aux.len(), 1);
        st.return_to_caller(None);
        assert_eq!(st.aux.len(), 0);
        assert_eq!(
            callee.rc(&st),
            1,
            "the callee reference ended with its frame"
        );
        st.return_to_caller(None);
        assert_eq!((st.stack.len(), st.aux.len()), (1, 0));
        st.pop();
        callee.end(&mut st);
        assert_eq!(st.heap.live(), 0);
    }

    /// A call through a value in a caller register below the argument window borrows it — no count
    /// change and no auxiliary entry while the activation runs; the callee is still reachable (`dup_callee`), and ending
    /// the activation releases nothing. A register at or above the argument window is not borrowed (nothing done), and
    /// a refused borrowed entry leaves everything unchanged.
    #[test]
    fn a_callee_below_the_argument_window_is_borrowed_not_counted() {
        let limits = Limits::default();
        let mut st = ExecState::with_handle_slots(0);
        let callee = witness(&mut st, "callee");
        push(&mut st, 4, &limits).unwrap();
        let c = callee.val(&mut st);
        st.top_mut().write(Reg(0), c);
        st.top_mut().write(Reg(2), Value::Int(7));
        assert_eq!(
            callee.rc(&st),
            2,
            "the caller's register holds one reference"
        );
        // At or above the argument window: not borrowable, nothing pushed.
        assert_eq!(
            st.enter_call_borrowing(FuncIdx(1), 2, Reg(2), 1, 0, Reg(2), &limits),
            Ok(false)
        );
        assert_eq!(st.stack.len(), 1);
        // Refused (depth): nothing changes.
        let tight = Limits {
            max_call_depth: 1,
            ..limits
        };
        assert!(st
            .enter_call_borrowing(FuncIdx(1), 2, Reg(2), 1, 0, Reg(0), &tight)
            .is_err());
        assert_eq!((st.stack.len(), st.aux.len(), callee.rc(&st)), (1, 0, 2));
        // Borrowed.
        assert_eq!(
            st.enter_call_borrowing(FuncIdx(1), 2, Reg(2), 1, 0, Reg(0), &limits),
            Ok(true)
        );
        assert_eq!(st.aux.len(), 0, "no auxiliary entry");
        assert_eq!(
            callee.rc(&st),
            2,
            "no count change while the activation runs"
        );
        assert!(matches!(st.top().kind(), FrameKind::Ordinary));
        assert!(st.top().tenv().is_none());
        let me = st
            .top_mut()
            .dup_callee()
            .unwrap()
            .expect("the callee is reachable");
        assert_eq!(callee.rc(&st), 3);
        me.release(&mut st.heap);
        assert_eq!(
            st.top().read(Reg(0), 0).ok(),
            Some(&Value::Int(7)),
            "argument moved"
        );
        st.return_to_caller(None);
        assert_eq!(
            callee.rc(&st),
            2,
            "ending a borrowing activation releases nothing"
        );
        st.pop();
        callee.end(&mut st);
        assert_eq!(st.heap.live(), 0);
    }

    /// More arguments than the callee has registers (arity is not bounded by `num_registers` in the format): only the
    /// first `num_registers` arguments enter the callee's window; the rest stay in the caller's storage, invalidated by
    /// the call and released with the caller.
    #[test]
    fn arguments_beyond_the_callee_window_stay_with_the_caller() {
        let limits = Limits::default();
        let mut st = ExecState::with_handle_slots(0);
        let extra = witness(&mut st, "extra");
        push(&mut st, 4, &limits).unwrap();
        st.top_mut().write(Reg(1), Value::Int(1));
        let v__ = extra.val(&mut st);
        st.top_mut().write(Reg(2), v__);
        st.enter_call(FuncIdx(1), 1, Reg(0), Reg(1), 2, 0, None, None, &limits)
            .unwrap();
        assert!(matches!(st.top().read(Reg(0), 0), Ok(Value::Int(1))));
        assert_eq!(extra.rc(&st), 2, "the second argument was not moved");
        st.pop();
        assert_eq!(
            extra.rc(&st),
            2,
            "outside the callee's window: kept by the caller's storage"
        );
        st.pop();
        assert_eq!(extra.rc(&st), 1);
    }

    /// v7 interleavings (overlapping windows + frames appended at the storage end): a callee whose window ends inside its
    /// caller's storage, a cleanup frame appended on top of it, a deeper callee extending past its caller's end into the
    /// grandcaller's dead registers, and multi-frame unwinding (pops) — the physical length, the logical count and every
    /// slot state are checked after each step; nothing of a callee survives in its callers' registers.
    #[test]
    fn overlapped_and_appended_frames_interleave_and_unwind_exactly() {
        let limits = Limits::default();
        let mut st = ExecState::with_handle_slots(0);
        let tag = witness(&mut st, "caller-dead");
        // F0: 10 registers; r0..r4 live, r8 holds a dead value (above the later argument window base 6).
        push(&mut st, 10, &limits).unwrap();
        for r in 0..5 {
            st.top_mut().write(Reg(r), Value::Int(i64::from(r)));
        }
        st.top_mut().write(Reg(6), Value::Int(60));
        let v__ = tag.val(&mut st);
        st.top_mut().write(Reg(8), v__);
        let phys = |st: &ExecState| st.storage_stats().physical;
        assert_eq!((phys(&st), st.active_registers()), (10, 10));
        // F1: window at F0.r6, 2 registers (ends at 8 < F0's end 10): physical unchanged, logical 12; the dead r8 untouched.
        st.enter_call(FuncIdx(1), 2, Reg(0), Reg(6), 1, 0, None, None, &limits)
            .unwrap();
        assert_eq!((phys(&st), st.active_registers()), (10, 12));
        assert_eq!(
            tag.rc(&st),
            2,
            "a caller register past the callee's end is not touched"
        );
        // A cleanup frame (appended at the storage's end, after F0's r9): physical 13, logical 15.
        st.push_frame(
            FuncIdx(2),
            3,
            Reg(0),
            std::iter::once(Value::Int(7)),
            None,
            None,
            FrameKind::CleanupUnwind,
            &limits,
        )
        .unwrap();
        assert_eq!((phys(&st), st.active_registers()), (13, 15));
        assert_eq!(st.top().rec.base, 10);
        // F3: a call from the cleanup frame at its r1, 5 registers: extends past the storage's end (11 + 5 = 16).
        st.top_mut().write(Reg(1), Value::Int(1));
        st.enter_call(FuncIdx(3), 5, Reg(0), Reg(1), 1, 0, None, None, &limits)
            .unwrap();
        assert_eq!((phys(&st), st.active_registers()), (16, 20));
        // Unwind three frames, checking after each pop.
        st.pop();
        assert_eq!((phys(&st), st.active_registers()), (13, 15));
        // The popped callee's inline argument is left in place (the verifier rejects any caller
        // read of it before a redefinition — `ReadAfterCallWindow`); only references are released.
        assert_inline_kept(&st, 1, 1);
        assert!(matches!(st.top().read(Reg(0), 0), Ok(Value::Int(7))));
        st.pop();
        assert_eq!((phys(&st), st.active_registers()), (10, 12));
        st.pop();
        assert_eq!((phys(&st), st.active_registers()), (10, 10));
        for r in 0..5 {
            assert!(
                matches!(st.top().read(Reg(r), 0), Ok(Value::Int(x)) if *x == i64::from(r)),
                "r{r}"
            );
        }
        // F1's inline argument stays (unobservable to verified code); r7 was never written.
        assert_inline_kept(&st, 6, 60);
        assert!(st.top().read(Reg(7), 0).is_err());
        assert!(
            is_str(&st, st.top().read(Reg(8), 0), None),
            "past F1's end: the caller's own value"
        );
        assert_eq!(tag.rc(&st), 2);
        // A deeper frame past its caller's end into the grandcaller's dead registers: G0 (10) -> G1 at r8 (2 regs, ends
        // at 10 = G0's end) -> G2 at G1.r1 = storage 9 (4 regs, ends at 13): G2's entry resets storage 10..13 only
        // (appended), and the grandcaller's r9 is part of G1's window; after both returns G0.r8 and r9 are invalid.
        st.enter_call(FuncIdx(1), 2, Reg(0), Reg(8), 1, 0, None, None, &limits)
            .unwrap();
        assert_eq!(
            tag.rc(&st),
            2,
            "the argument moved into the callee (no clone)"
        );
        st.top_mut().write(Reg(1), Value::Int(11));
        st.enter_call(FuncIdx(2), 4, Reg(0), Reg(1), 1, 0, None, None, &limits)
            .unwrap();
        assert_eq!((phys(&st), st.active_registers()), (13, 16));
        st.pop();
        st.pop();
        assert_eq!((phys(&st), st.active_registers()), (10, 10));
        // The moved reference (r8) was released with G1's window; G2's inline argument at r9 stays.
        assert!(st.top().read(Reg(8), 0).is_err());
        assert_inline_kept(&st, 9, 11);
        assert_eq!(
            tag.rc(&st),
            1,
            "the moved value was dropped with the callee's window"
        );
    }

    /// `write` forgets a replaced scalar instead of dropping it and drops anything else: replacing a scalar keeps every
    /// reference count exact, and replacing a reference-counted value releases exactly its reference.
    #[test]
    fn writes_release_exactly_the_replaced_reference() {
        // Each value is created just before its write, so the counts are exact: 1 (witness) + the registers holding
        // the string.
        let mut st = one(3);
        let s = witness(&mut st, "held");
        let v = s.val(&mut st);
        st.top_mut().write(Reg(0), v);
        let v = s.val(&mut st);
        st.top_mut().write(Reg(1), v);
        assert_eq!(s.rc(&st), 3);
        st.top_mut().write(Reg(0), Value::Int(1));
        assert_eq!(s.rc(&st), 2);
        st.top_mut().write(Reg(0), Value::Float(2.0));
        st.top_mut().write(Reg(0), Value::Bool(true));
        st.top_mut().write(Reg(0), Value::Unit);
        assert_eq!(s.rc(&st), 2);
        st.top_mut().write(Reg(2), Value::Int(7));
        let v = s.val(&mut st);
        st.top_mut().write(Reg(1), v);
        assert_eq!(s.rc(&st), 2);
        let v = s.val(&mut st);
        st.top_mut().write(Reg(0), v);
        assert_eq!(s.rc(&st), 3);
        st.pop();
        assert_eq!(s.rc(&st), 1);
        s.end(&mut st);
        assert_eq!(st.heap.live(), 0);
    }

    /// The typed scalar writes store only the payload when the register already holds the same scalar type, and
    /// otherwise behave exactly as `write`.
    #[test]
    fn typed_scalar_writes_match_the_general_write() {
        let mut st = one(4);
        let s = witness(&mut st, "held");
        let pre1__ = s.val(&mut st);
        let mut f = st.top_mut();
        f.write_int(Reg(0), 5);
        f.write_int(Reg(0), -7);
        assert!(matches!(f.read(Reg(0), 0), Ok(Value::Int(-7))));
        f.write_float(Reg(0), 1.5);
        assert!(matches!(f.read(Reg(0), 0), Ok(Value::Float(x)) if *x == 1.5));
        f.write_float(Reg(0), -0.0);
        assert!(
            matches!(f.read(Reg(0), 0), Ok(Value::Float(x)) if x.to_bits() == (-0.0f64).to_bits())
        );
        f.write_bool(Reg(0), true);
        f.write_bool(Reg(0), false);
        assert!(matches!(f.read(Reg(0), 0), Ok(Value::Bool(false))));
        f.write(Reg(1), pre1__);
        assert_eq!(s.rc(&st), 2);
        st.top_mut().write_int(Reg(1), 3);
        assert_eq!(s.rc(&st), 1);
        let mut f = st.top_mut();
        assert!(matches!(f.read(Reg(1), 0), Ok(Value::Int(3))));
        f.write(Reg(2), Value::Unit);
        f.write_bool(Reg(2), true);
        assert!(matches!(f.read(Reg(2), 0), Ok(Value::Bool(true))));
        assert!(f.read(Reg(3), 0).is_err());
    }

    /// Every transition between the register states (uninitialized, each scalar type, an owning value) through every
    /// write path, against a reference model: the register then holds exactly the written value (bit-exact payloads,
    /// including NaN payloads, signed zeros, infinities and integer extremes) and every owned reference is released
    /// exactly when it is replaced (reference counts checked after each step), never leaked or released twice.
    #[test]
    fn every_register_transition_stores_exactly_and_releases_exactly() {
        let ints = [0i64, 1, -1, i64::MIN, i64::MAX];
        let floats = [
            0.0f64,
            -0.0,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::MIN_POSITIVE,
            f64::from_bits(0x7ff8_0000_0000_0001), // quiet NaN with a payload
            f64::from_bits(0xfff4_0000_0000_dead), // signalling-pattern NaN, sign set
        ];
        #[derive(Clone, Debug)]
        enum W {
            Int(i64),
            Float(f64),
            Bool(bool),
            Unit,
            Str,
            Obj,
        }
        let mut writes: Vec<W> = Vec::new();
        writes.extend(ints.iter().map(|&i| W::Int(i)));
        writes.extend(floats.iter().map(|&x| W::Float(x)));
        writes.extend([W::Bool(true), W::Bool(false), W::Unit, W::Str, W::Obj]);
        // Every ordered pair (from, to), through each applicable write path, starting from an uninitialized register.
        for from in &writes {
            for to in &writes {
                for path in 0..2 {
                    let mut st = one(1);
                    let s = witness(&mut st, "owned");
                    let obj = Witness(Some(
                        crate::value::alloc_or_release(
                            &mut st.heap,
                            crate::value::HObj::Comp {
                                type_idx: 0,
                                variant: 0,
                                fields: vec![Value::Int(1)],
                            },
                        )
                        .unwrap(),
                    ));
                    let value = |w: &W, st: &mut ExecState| match w {
                        W::Int(i) => Value::Int(*i),
                        W::Float(x) => Value::Float(*x),
                        W::Bool(b) => Value::Bool(*b),
                        W::Unit => Value::Unit,
                        W::Str => s.val(st),
                        W::Obj => obj.val(st),
                    };
                    let (s0, o0) = (s.rc(&st), obj.rc(&st));
                    let (vf, vt) = (value(from, &mut st), value(to, &mut st));
                    let typed = path == 1;
                    {
                        let mut f = st.top_mut();
                        f.write(Reg(0), vf);
                        match (to, typed) {
                            (W::Int(i), true) => {
                                f.write_int(Reg(0), *i);
                                vt.release(f.heap);
                            }
                            (W::Float(x), true) => {
                                f.write_float(Reg(0), *x);
                                vt.release(f.heap);
                            }
                            (W::Bool(b), true) => {
                                f.write_bool(Reg(0), *b);
                                vt.release(f.heap);
                            }
                            _ => f.write(Reg(0), vt),
                        }
                        let v = f.read(Reg(0), 0).unwrap();
                        let ok = match (v, to) {
                            (Value::Int(a), W::Int(b)) => a == b,
                            (Value::Float(a), W::Float(b)) => a.to_bits() == b.to_bits(),
                            (Value::Bool(a), W::Bool(b)) => a == b,
                            (Value::Unit, W::Unit) => true,
                            (v, W::Str) => v == s.0.as_ref().unwrap(),
                            (v, W::Obj) => v == obj.0.as_ref().unwrap(),
                            _ => false,
                        };
                        assert!(ok, "{from:?} -> {to:?} (typed {typed}): {v:?}");
                    }
                    let held_s = u32::from(matches!(to, W::Str));
                    let held_o = u32::from(matches!(to, W::Obj));
                    assert_eq!(s.rc(&st), s0 + held_s, "{from:?} -> {to:?}: string count");
                    assert_eq!(obj.rc(&st), o0 + held_o, "{from:?} -> {to:?}: object count");
                    st.pop();
                    assert_eq!(
                        (s.rc(&st), obj.rc(&st)),
                        (s0, o0),
                        "released with the frame"
                    );
                    s.end(&mut st);
                    obj.end(&mut st);
                    assert_eq!(st.heap.live(), 0);
                }
            }
        }
    }

    #[test]
    fn frames_are_admitted_at_their_exact_limits_before_allocation() {
        let limits = lim(8, 10, 2);
        let f = FuncIdx(0);
        let mut state = ExecState::with_handle_slots(0);
        assert_eq!(state.admit_frame(f, 8, &limits), Ok(8));
        assert!(matches!(
            state.admit_frame(f, 9, &limits),
            Err(VmError::FrameTooLarge {
                requested: 9,
                max: 8,
                ..
            })
        ));
        push(&mut state, 8, &limits).unwrap();
        assert_eq!(state.admit_frame(f, 2, &limits), Ok(10));
        assert_eq!(
            state.admit_frame(f, 3, &limits),
            Err(VmError::TotalFrameRegistersExceeded { max: 10 })
        );
        push(&mut state, 2, &limits).unwrap();
        assert_eq!(
            state.admit_frame(f, 0, &limits),
            Err(VmError::CallDepthExceeded { max: 2 })
        );
        assert!(matches!(
            state.admit_frame(f, 9, &limits),
            Err(VmError::FrameTooLarge { .. })
        ));
    }

    #[test]
    fn a_refused_frame_allocates_nothing_and_changes_nothing() {
        // A frame larger than the frame limit, a huge one included, is refused before any storage is reserved.
        let limits = lim(8, 1 << 27, 16);
        let mut st = ExecState::with_handle_slots(0);
        assert!(matches!(
            push(&mut st, u32::MAX, &limits),
            Err(VmError::FrameTooLarge { .. })
        ));
        let z = st.storage_stats();
        assert_eq!((z.active, z.capacity), (0, 0));
        assert_eq!(st.depth(), 0);
        // Within the limit, the window starts uninitialized.
        push(&mut st, 3, &limits).unwrap();
        assert_eq!(st.active_registers(), 3);
        assert!((0..3).all(|r| st.top().read(Reg(r), 0).is_err()));
        // An aggregate refusal leaves the storage as it was.
        let tight = lim(8, 5, 16);
        let before = st.storage_stats();
        assert_eq!(
            push(&mut st, 3, &tight),
            Err(VmError::TotalFrameRegistersExceeded { max: 5 })
        );
        assert_eq!((st.storage_stats(), st.depth()), (before, 1));
    }

    #[test]
    fn read_uninitialized_or_outside_the_window_is_a_controlled_error() {
        let mut st = one(2);
        push(&mut st, 2, &Limits::default()).unwrap();
        st.top_mut().write(Reg(1), Value::Int(9));
        let caller_reg = VmError::UninitializedRegister {
            func: 0,
            pc: 5,
            reg: 0,
        };
        assert_eq!(st.top().read(Reg(0), 5).unwrap_err(), caller_reg);
        // Register 2 lies beyond this frame's window (it would be the next frame's first slot, or nothing): never
        // reached through this frame.
        assert!(st.top().read(Reg(2), 0).is_err());
        st.top_mut().write(Reg(2), Value::Int(1)); // ignored, as before
        assert_eq!(st.active_registers(), 4);
    }

    #[test]
    fn windows_are_disjoint_and_released_in_order() {
        let mut st = one(2);
        let s = witness(&mut st, "x");
        let v__ = s.val(&mut st);
        st.top_mut().write(Reg(0), v__);
        push(&mut st, 2, &Limits::default()).unwrap();
        // The callee's register 0 is a different slot from the caller's register 0.
        assert!(st.top().read(Reg(0), 0).is_err());
        let v__ = s.val(&mut st);
        st.top_mut().write(Reg(0), v__);
        assert_eq!(s.rc(&st), 3);
        st.pop();
        assert_eq!(s.rc(&st), 2, "the callee's window was released");
        assert!(is_str(&st, st.top().read(Reg(0), 0), None));
        st.pop();
        assert_eq!(s.rc(&st), 1);
        let z = st.storage_stats();
        assert_eq!((z.active, z.capacity), (0, 0));
    }

    #[test]
    fn call_depth_and_aggregate_registers_are_bounded_exactly() {
        let mut st = ExecState::new();
        let d = lim(4096, 1 << 20, 2);
        push(&mut st, 0, &d).unwrap();
        push(&mut st, 0, &d).unwrap();
        assert_eq!(
            push(&mut st, 0, &d),
            Err(VmError::CallDepthExceeded { max: 2 })
        );
        let limits = lim(4, 6, 16);
        let mut st = ExecState::new();
        for _ in 0..2 {
            push(&mut st, 3, &limits).unwrap();
        }
        assert_eq!(st.active_registers(), 6);
        assert_eq!(
            push(&mut st, 1, &limits),
            Err(VmError::TotalFrameRegistersExceeded { max: 6 })
        );
        st.pop();
        assert_eq!(st.active_registers(), 3, "pop decrements the aggregate");
    }

    #[test]
    fn storage_capacity_never_exceeds_the_limit_and_growth_jumps_to_it() {
        // Limit 5,000, frames of 100: capacities 100 (the first need, above the 64-slot minimum) → 200 → 400 → 800 →
        // 1,600 → (3,200 > 2,500) 5,000; never above the limit.
        let limits = lim(100, 5_000, 1_000);
        let mut st = ExecState::with_handle_slots(0);
        let mut caps = vec![];
        for _ in 0..50 {
            push(&mut st, 100, &limits).unwrap();
            let c = st.storage_stats().capacity;
            if caps.last() != Some(&c) {
                caps.push(c);
            }
        }
        assert_eq!(caps, vec![100, 200, 400, 800, 1600, 5000]);
        assert_eq!(st.active_registers(), 5_000);
        assert_eq!(
            push(&mut st, 1, &limits),
            Err(VmError::TotalFrameRegistersExceeded { max: 5_000 })
        );
        assert_eq!(st.storage_stats().capacity, 5_000);
    }

    #[test]
    fn storage_is_reclaimed_after_a_deep_recursion_and_released_when_the_run_ends() {
        let limits = lim(100, 1 << 20, 10_000);
        let unwind = |depth: usize| {
            let mut st = ExecState::with_handle_slots(0);
            push(&mut st, 10, &limits).unwrap(); // the entry frame
            for _ in 0..depth {
                push(&mut st, 100, &limits).unwrap();
            }
            let peak = st.storage_stats();
            assert!(peak.capacity >= 10 + 100 * depth && peak.capacity <= 1 << 20);
            for _ in 0..depth {
                st.pop();
                assert!(st.storage_stats().capacity <= peak.capacity);
            }
            st
        };
        // A short burst (100 returns, under the decay horizon) keeps its capacity: the next burst reuses it.
        let st = unwind(100);
        let s = st.storage_stats();
        assert_eq!((s.active, s.shrinks), (10, 0), "{s:?}");
        // A recursion unwinding through 1,000 returns is reclaimed while it unwinds (to within a small factor of its
        // last frames), in a bounded number of shrinks; later small calls finish the reclamation down to the floor.
        let mut st = unwind(1_000);
        let s = st.storage_stats();
        assert!(s.capacity * 8 <= 10 + 100 * 1_000, "{s:?}");
        assert!(s.shrinks >= 1 && s.shrinks <= 10, "{s:?}");
        for _ in 0..1_000 {
            push(&mut st, 3, &limits).unwrap();
            st.pop();
        }
        let s = st.storage_stats();
        assert_eq!((s.active, s.capacity), (10, STORAGE_FLOOR), "{s:?}");
        st.pop();
        let end = st.storage_stats();
        assert_eq!((end.active, end.capacity), (0, 0));
        assert_eq!(
            st.stack.capacity(),
            0,
            "frame records released with the run"
        );
    }

    #[test]
    fn a_large_call_among_small_ones_does_not_reallocate_on_every_call() {
        // The pattern that defeated a plain shrink-below-a-quarter rule: an entry frame of 10 registers calling a
        // 1,020-register function (1,024 → 2,048 on the call, back on the return), alternating with small calls.
        let limits = Limits::default();
        let mut st = ExecState::with_handle_slots(0);
        push(&mut st, 10, &limits).unwrap();
        for _ in 0..1_000 {
            push(&mut st, 1_020, &limits).unwrap();
            st.pop();
            push(&mut st, 3, &limits).unwrap();
            st.pop();
        }
        let s = st.storage_stats();
        assert_eq!((s.grows, s.shrinks), (2, 0), "{s:?}");
        // A large call once in a while (every 400 releases, longer than the decay horizon) is reclaimed in between: at
        // most one shrink and one growth per period, never one per call.
        let mut st = ExecState::with_handle_slots(0);
        push(&mut st, 10, &limits).unwrap();
        for _ in 0..50 {
            push(&mut st, 1_020, &limits).unwrap();
            st.pop();
            for _ in 0..399 {
                push(&mut st, 3, &limits).unwrap();
                st.pop();
            }
        }
        let s = st.storage_stats();
        assert!(s.grows <= 51 && s.shrinks <= 50, "{s:?}");
    }

    #[test]
    fn a_refused_call_changes_nothing() {
        let limits = lim(64, 1 << 20, 3);
        let mut st = ExecState::with_handle_slots(0);
        push(&mut st, 4, &limits).unwrap();
        st.top_mut().write(Reg(0), Value::Int(1)); // r1 stays uninitialized
        let before = (st.storage_stats(), st.depth(), st.cleanups.len());
        // An uninitialized argument register: UninitializedRegister, after admission, before any storage change.
        assert_eq!(
            st.enter_call(FuncIdx(1), 8, Reg(2), Reg(0), 2, 7, None, None, &limits),
            Err(VmError::UninitializedRegister {
                func: 0,
                pc: 7,
                reg: 1
            })
        );
        assert_eq!((st.storage_stats(), st.depth(), st.cleanups.len()), before);
        // A frame too large and a call too deep are refused before the arguments are read.
        assert!(matches!(
            st.enter_call(FuncIdx(1), 65, Reg(2), Reg(0), 2, 7, None, None, &limits),
            Err(VmError::FrameTooLarge { .. })
        ));
        push(&mut st, 1, &limits).unwrap();
        push(&mut st, 1, &limits).unwrap();
        let before = (st.storage_stats(), st.depth());
        assert_eq!(
            st.enter_call(FuncIdx(1), 1, Reg(0), Reg(0), 0, 7, None, None, &limits),
            Err(VmError::CallDepthExceeded { max: 3 })
        );
        assert_eq!((st.storage_stats(), st.depth()), before);
    }

    #[test]
    fn a_call_passes_its_arguments_in_place_and_releases_window_references() {
        // v7 (replaces the v6 "copies its arguments into the callee window only"): the callee's window starts at the
        // argument window, so the arguments are passed **in place** (ownership moves; no clone), the callee's other
        // registers start uninitialized, and the caller's registers below the window are untouched. After the return
        // the window registers are invalidated (their values dropped), the registers below it keep their values.
        let limits = Limits::default();
        let mut st = ExecState::with_handle_slots(0);
        let s = witness(&mut st, "arg");
        let below = witness(&mut st, "below");
        push(&mut st, 4, &limits).unwrap();
        let v__ = below.val(&mut st);
        st.top_mut().write(Reg(0), v__);
        st.top_mut().write(Reg(1), Value::Int(5));
        let v__ = s.val(&mut st);
        st.top_mut().write(Reg(2), v__);
        st.top_mut().write(Reg(3), Value::Int(7)); // a dead caller value above the arguments, inside the callee window
        st.enter_call(FuncIdx(1), 3, Reg(0), Reg(1), 2, 0, None, None, &limits)
            .unwrap();
        assert_eq!(s.rc(&st), 2, "the argument was moved, not cloned");
        assert!(matches!(st.top().read(Reg(0), 0), Ok(Value::Int(5))));
        assert!(is_str(&st, st.top().read(Reg(1), 0), None));
        // A non-parameter register inside the existing storage keeps the caller's dead inline
        // value (the verifier proves the callee writes it before any read); a reference residue would be released.
        assert_inline_kept(&st, 2, 7);
        // Logical admission counts both windows in full; the physical storage holds the overlap once.
        assert_eq!(st.active_registers(), 7);
        assert_eq!(st.storage_stats().physical, 4);
        st.top_mut().write(Reg(0), Value::Int(9));
        st.pop();
        assert!(
            is_str(&st, st.top().read(Reg(0), 0), None),
            "below the window: untouched"
        );
        // The window's reference (the moved string argument) is released and its slot emptied;
        // inline values in the window stay in place — unobservable to verified code (`ReadAfterCallWindow`).
        assert_inline_kept(&st, 1, 9);
        assert!(
            st.top().read(Reg(2), 0).is_err(),
            "the released reference slot is empty"
        );
        assert_inline_kept(&st, 3, 7);
        assert_eq!(
            s.rc(&st),
            1,
            "the argument was dropped with the callee's window"
        );
        assert_eq!(below.rc(&st), 2);
        assert_eq!(st.active_registers(), 4);
        assert_eq!(st.storage_stats().physical, 4);
    }

    fn fail_next(n: u32) {
        FAIL_RESERVATIONS.with(|c| c.set(n));
    }

    fn site(func: u32, env: usize, callee_env: usize, params: usize) -> GenericSite {
        let mk = |n: usize| (n > 0).then(|| Rc::new(vec![ClosedArg::Ref(0); n]));
        GenericSite {
            func,
            pc: 0,
            env: mk(env),
            units: 3,
            callee_env: mk(callee_env),
            params: Rc::from(vec![ValTy::Int; params]),
            ret: None,
        }
    }

    fn cached(st: &ExecState) -> usize {
        st.generic_sites.iter().filter(|e| e.is_some()).count()
    }

    #[test]
    fn generic_site_entries_are_bounded_in_size() {
        let mut st = ExecState::with_handle_slots(0);
        // Each of the three lengths at the limit is cached; one more than the limit is not.
        for (i, (e, c, p)) in [(16, 0, 0), (0, 16, 0), (0, 0, 16), (16, 16, 16)]
            .into_iter()
            .enumerate()
        {
            st.remember_site(i, site(1, e, c, p));
            assert_eq!(cached(&st), i + 1, "({e}, {c}, {p}) is cacheable");
        }
        for (e, c, p) in [(17, 0, 0), (0, 17, 0), (0, 0, 17)] {
            st.remember_site(10, site(2, e, c, p));
            assert!(
                st.generic_sites[10].is_none(),
                "({e}, {c}, {p}) is not cached"
            );
        }
        assert_eq!(st.generic_sites.len(), GENERIC_SITES);
        // The retained-memory bound the documentation states (64-bit layout).
        #[cfg(target_pointer_width = "64")]
        assert_eq!(GENERIC_SITES_MAX_BYTES, 34_304);
    }

    #[test]
    fn a_refused_generic_site_table_only_disables_caching() {
        let mut st = ExecState::with_handle_slots(0);
        fail_next(1);
        st.remember_site(0, site(1, 0, 0, 1));
        assert!(st.generic_sites.is_empty());
        // No further attempt in this run, even when the allocator would now succeed.
        fail_next(0);
        st.remember_site(0, site(1, 0, 0, 1));
        assert!(st.generic_sites.is_empty() && st.generic_sites.capacity() == 0);
        // A new run (new state) has its table again.
        let mut st = ExecState::with_handle_slots(0);
        st.remember_site(0, site(1, 0, 0, 1));
        assert_eq!(cached(&st), 1);
    }

    #[test]
    fn a_refused_frame_record_growth_after_a_register_growth_keeps_frames_and_registers() {
        let limits = Limits::default();
        let mut st = ExecState::with_handle_slots(0);
        for _ in 0..RECORD_INITIAL {
            push(&mut st, 1, &limits).unwrap();
        }
        let before = st.storage_stats();
        assert_eq!(
            (before.capacity, before.record_capacity),
            (STORAGE_INITIAL, RECORD_INITIAL)
        );
        // The register growth (64 → 128) is allowed, the record growth (8 → 16) that follows is refused.
        ALLOW_RESERVATIONS.with(|a| a.set(1));
        fail_next(1);
        assert_eq!(
            push(&mut st, 100, &limits),
            Err(VmError::CallStackUnavailable {
                requested_frames: 16
            })
        );
        fail_next(0);
        let after = st.storage_stats();
        assert_eq!(st.depth(), RECORD_INITIAL);
        assert_eq!(st.active_registers(), RECORD_INITIAL as u64);
        assert_eq!(after.record_capacity, RECORD_INITIAL);
        // As documented, register capacity reserved before the refusal remains.
        assert_eq!(after.capacity, 128);
    }

    #[test]
    fn generic_site_entries_match_their_kind_and_environment() {
        let e = site(1, 2, 0, 1);
        let env = e.env.clone();
        assert!(e.matches(1, 0, false, env.as_ref()));
        assert!(
            !e.matches(1, 0, true, env.as_ref()),
            "a call entry is not a return entry"
        );
        let other = Rc::new(vec![ClosedArg::Ref(0); 2]);
        assert!(
            !e.matches(1, 0, false, Some(&other)),
            "equal contents, different identity"
        );
        assert!(!e.matches(1, 0, false, None));
        assert!(!e.matches(1, 1, false, env.as_ref()));
        assert!(!e.matches(2, 0, false, env.as_ref()));
    }

    #[test]
    fn the_generic_site_table_survives_depth_zero_within_a_run() {
        // It is not released when the last frame leaves (cleanups may still run frames during unwinding, and would
        // allocate it again): it is allocated at most once per run. Freeing at the end of the run is structural (the
        // run's `ExecState` is a local of the executor, dropped on every exit path), not tested here.
        let limits = Limits::default();
        let mut st = ExecState::with_handle_slots(0);
        push(&mut st, 4, &limits).unwrap();
        st.remember_site(0, site(1, 1, 1, 1));
        let table = st.generic_sites.as_ptr();
        st.finish_return(None);
        push(&mut st, 4, &limits).unwrap();
        st.pop();
        push(&mut st, 4, &limits).unwrap();
        st.remember_site(1, site(2, 1, 1, 1));
        assert_eq!(cached(&st), 2);
        assert_eq!(
            st.generic_sites.as_ptr(),
            table,
            "the same allocation for the whole run"
        );
        assert_eq!(st.generic_sites.capacity(), GENERIC_SITES);
    }

    #[test]
    fn a_refused_storage_growth_changes_nothing() {
        let limits = Limits::default();
        let mut st = ExecState::with_handle_slots(0);
        push(&mut st, 10, &limits).unwrap();
        st.top_mut().write(Reg(0), Value::Int(1));
        let before = (st.storage_stats(), st.depth());
        fail_next(1);
        // A call that needs the storage to grow (64 → 2,000 physical slots: the callee's window starts at the argument
        // window r0 and ends at 2,000; logically 2,010 are active): refused, nothing changed.
        assert_eq!(st.storage_stats().capacity, STORAGE_INITIAL);
        assert_eq!(
            st.enter_call(FuncIdx(1), 2_000, Reg(0), Reg(0), 1, 0, None, None, &limits),
            Err(VmError::RegisterStorageUnavailable {
                requested_slots: 2_000
            })
        );
        assert_eq!((st.storage_stats(), st.depth()), before);
        assert!(matches!(st.top().read(Reg(0), 0), Ok(Value::Int(1))));
        // The same call succeeds once the allocator accepts.
        st.enter_call(FuncIdx(1), 2_000, Reg(0), Reg(0), 1, 0, None, None, &limits)
            .unwrap();
        assert_eq!(st.active_registers(), 2_010);
        assert_eq!(st.storage_stats().physical, 2_000);
        fail_next(0);
    }

    #[test]
    fn a_refused_frame_record_growth_changes_nothing() {
        let limits = Limits::default();
        let mut st = ExecState::with_handle_slots(0);
        // Register capacity first (a frame of 4,096 pushed and released), so only the frame records need to grow.
        push(&mut st, 64, &limits).unwrap();
        push(&mut st, 4_096, &limits).unwrap();
        st.pop();
        for _ in 1..RECORD_FLOOR {
            push(&mut st, 1, &limits).unwrap();
        }
        assert_eq!(st.storage_stats().record_capacity, RECORD_FLOOR);
        let before = (st.active_registers(), st.depth());
        fail_next(1);
        assert_eq!(
            push(&mut st, 1, &limits),
            Err(VmError::CallStackUnavailable {
                requested_frames: 2 * RECORD_FLOOR as u64
            })
        );
        assert_eq!((st.active_registers(), st.depth()), before);
        fail_next(0);
        push(&mut st, 1, &limits).unwrap();
        assert_eq!(st.depth(), RECORD_FLOOR + 1);
    }

    #[test]
    fn a_refused_shrink_is_retried_at_most_once_per_horizon() {
        let limits = lim(100, 1 << 20, 10_000);
        let mut st = ExecState::with_handle_slots(0);
        push(&mut st, 10, &limits).unwrap();
        for _ in 0..1_000 {
            push(&mut st, 100, &limits).unwrap();
        }
        // Every shrink attempt from now on is refused.
        fail_next(u32::MAX);
        for _ in 0..1_000 {
            st.pop();
        }
        for _ in 0..2_000 {
            push(&mut st, 3, &limits).unwrap();
            st.pop();
        }
        let s = st.storage_stats();
        fail_next(0);
        // 3,000 releases, horizon about 355: a handful of attempts, not one per release.
        assert!(s.shrink_refusals >= 1 && s.shrink_refusals <= 30, "{s:?}");
        assert_eq!(s.shrinks, 0);
        // When the allocator accepts again, the storage is reclaimed.
        for _ in 0..2_000 {
            push(&mut st, 3, &limits).unwrap();
            st.pop();
        }
        let s = st.storage_stats();
        assert_eq!(s.capacity, STORAGE_FLOOR, "{s:?}");
    }

    #[test]
    fn frame_records_are_reclaimed_without_oscillating_per_call() {
        let limits = lim(4, 1 << 20, 100_000);
        let mut st = ExecState::with_handle_slots(0);
        push(&mut st, 1, &limits).unwrap();
        // Bursts shorter than the decay horizon (depth 150, then 20, repeatedly): the records keep their capacity.
        for round in 0..200 {
            let depth = if round % 2 == 0 { 150 } else { 20 };
            for _ in 0..depth {
                push(&mut st, 1, &limits).unwrap();
            }
            for _ in 0..depth {
                st.pop();
            }
        }
        let s = st.storage_stats();
        assert_eq!(s.record_shrinks, 0, "{s:?}");
        // A deep burst whose unwinding outlasts the horizon is reclaimed while it unwinds: a few shrinks per burst
        // (one per halving), never one per call.
        let before = st.storage_stats().record_shrinks;
        for _ in 0..50 {
            for _ in 0..2_000 {
                push(&mut st, 1, &limits).unwrap();
            }
            for _ in 0..2_000 {
                st.pop();
            }
        }
        let s = st.storage_stats();
        assert!(s.record_shrinks - before <= 50 * 6, "{s:?}");
        // After the bursts stop, the records are reclaimed down to the floor by later shallow activity.
        for _ in 0..2_000 {
            push(&mut st, 1, &limits).unwrap();
            st.pop();
        }
        assert_eq!(st.storage_stats().record_capacity, RECORD_FLOOR);
    }

    #[test]
    fn frame_record_capacity_never_exceeds_the_depth_limit() {
        let limits = lim(4, 1 << 20, 1_025);
        let mut st = ExecState::with_handle_slots(0);
        for _ in 0..1_025 {
            push(&mut st, 1, &limits).unwrap();
        }
        assert_eq!(st.storage_stats().record_capacity, 1_025);
    }

    #[test]
    fn small_limits_keep_the_transient_bound() {
        // L = 1,500 (between 1,024 and 2,048): the storage never sits above L/2 before a growth, so growing back to
        // L holds at most 1.5 L of requested capacity.
        let limits = lim(1_500, 1_500, 100);
        let mut st = ExecState::with_handle_slots(0);
        push(&mut st, 1, &limits).unwrap();
        for _ in 0..3 {
            push(&mut st, 1_400, &limits).unwrap();
            assert_eq!(st.storage_stats().capacity, 1_500);
            st.pop();
            for _ in 0..1_000 {
                push(&mut st, 1, &limits).unwrap();
                st.pop();
            }
            let c = st.storage_stats().capacity;
            assert!(c == 1_500 || c <= 750, "{c}");
        }
    }

    #[test]
    fn an_idle_context_can_release_its_storage_on_request() {
        let limits = lim(100, 1 << 20, 10_000);
        let mut st = ExecState::with_handle_slots(0);
        push(&mut st, 10, &limits).unwrap();
        st.top_mut().write(Reg(3), Value::Int(42));
        for _ in 0..100 {
            push(&mut st, 100, &limits).unwrap();
        }
        for _ in 0..100 {
            st.pop();
        }
        assert!(st.storage_stats().capacity > STORAGE_FLOOR);
        st.reclaim_idle();
        let s = st.storage_stats();
        assert_eq!((s.active, s.capacity), (10, STORAGE_FLOOR), "{s:?}");
        assert!(matches!(st.top().read(Reg(3), 0), Ok(Value::Int(42))));
    }

    #[test]
    fn idle_reclamation_keeps_the_transient_bound() {
        // L = 4,096 at capacity with 1,500 in use: shrinking to 3,000 (> L/2) would let a later growth to L hold more
        // than 1.5 L, so the register storage is left as it is.
        let limits = lim(4_096, 4_096, 100);
        let mut st = ExecState::with_handle_slots(0);
        push(&mut st, 100, &limits).unwrap();
        push(&mut st, 1_400, &limits).unwrap();
        push(&mut st, 2_596, &limits).unwrap();
        assert_eq!(st.storage_stats().capacity, 4_096);
        st.pop();
        st.reclaim_idle();
        assert_eq!(st.storage_stats().capacity, 4_096);
        // With 400 in use the target (1,024) is under L/2: reclaimed.
        st.pop();
        push(&mut st, 300, &limits).unwrap();
        st.reclaim_idle();
        assert_eq!(st.storage_stats().capacity, 1_024);
    }

    #[test]
    fn typed_reads_check_the_tag() {
        let mut st = one(2);
        st.top_mut().write(Reg(0), Value::Int(7));
        st.top_mut().write(Reg(1), Value::Bool(true));
        assert_eq!(st.top().read_int(Reg(0), 0).unwrap(), 7);
        assert_eq!(
            st.top().read_bool(Reg(0), 3).unwrap_err(),
            VmError::TypeError {
                func: 0,
                pc: 3,
                expected: ValTy::Bool,
                found: ValTy::Int
            }
        );
        assert!(st.top().read_bool(Reg(1), 0).unwrap());
    }

    /// The typed window spans `WIN` physical slots past the frame's base, but each frame's checked accessors still
    /// reach exactly its own registers: a callee of 2 registers above a caller of 5 cannot read or write register 2 or 4
    /// (the caller's register 4 lies below the callee's base; the callee's slots 2.. are its window's padding), the
    /// caller's value survives the callee, the storage's tail owns nothing after the callee returns, and a growth over
    /// the tail yields fresh slots.
    /// The typed view of a frame reaches exactly the frame's registers, above a caller: for frame sizes 1, 2, 255 and
    /// 256 over a caller of 3 registers, each register `r < size` written through the typed accessor is the frame's own
    /// register `r` (read back through the checked view, and the caller's registers are untouched), and the view's
    /// checked side (`plain`) refuses every register `size ..< size + 300`. A frame of 257 registers is refused by the
    /// typed view (it takes the checked loop).
    #[test]
    fn the_typed_view_reaches_exactly_the_frame() {
        for size in [1u32, 2, 255, 256] {
            let mut st = one(3);
            for k in 0..3 {
                st.top_mut().write_int(Reg(k), 100 + i64::from(k));
            }
            st.push_frame(
                FuncIdx(0),
                size,
                Reg(0),
                std::iter::empty(),
                None,
                None,
                FrameKind::Ordinary,
                &Limits::default(),
            )
            .unwrap();
            {
                let (mut f, _) = st.top_hot_and_steps();
                for r in 0..size {
                    f.w_write_int(Reg(r), i64::from(r));
                }
                for r in size..size + 300 {
                    assert!(
                        f.plain().read(Reg(r), 0).is_err(),
                        "size {size}: register {r} refused"
                    );
                }
            }
            for r in 0..size {
                assert_eq!(
                    st.top().read_int(Reg(r), 0).unwrap(),
                    i64::from(r),
                    "size {size} register {r}"
                );
            }
            st.pop();
            for k in 0..3 {
                assert_eq!(
                    st.top().read_int(Reg(k), 0).unwrap(),
                    100 + i64::from(k),
                    "caller register {k}"
                );
            }
        }
        let mut st = one(257);
        let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = st.top_hot_and_steps();
        }));
        assert!(
            refused.is_err(),
            "a frame above WIN is refused by the typed view"
        );
    }

    #[test]
    fn the_typed_window_keeps_each_frame_bound() {
        let mut st = one(5);
        st.top_mut().write(Reg(4), Value::Int(9));
        st.push_frame(
            FuncIdx(0),
            2,
            Reg(0),
            std::iter::empty(),
            None,
            None,
            FrameKind::Ordinary,
            &Limits::default(),
        )
        .unwrap();
        st.top_mut().write_int(Reg(2), 1);
        st.top_mut().write(Reg(4), Value::Int(3));
        assert!(st.top().read(Reg(2), 0).is_err());
        assert!(st.top().read(Reg(4), 0).is_err());
        st.top_mut().write_int(Reg(1), 5);
        assert_eq!(st.top().read_int(Reg(1), 0).unwrap(), 5);
        st.pop();
        assert_eq!(st.top().read_int(Reg(4), 0).unwrap(), 9);
        // The tail owns nothing (an inline value left by the callee is allowed: it is never read before a logical
        // growth re-initializes it), and it is exactly `WIN` slots.
        assert!(st.regs.v[st.regs.len()..].iter().all(Slot::owns_nothing));
        assert_eq!(st.regs.v.len(), st.regs.len() + WIN);
        // A logical growth over the tail re-initializes the slots it takes.
        let n = st.regs.len();
        st.regs.resize_with(n + 3, || Slot::Uninitialized);
        assert!(st.regs[n..n + 3]
            .iter()
            .all(|s| matches!(s, Slot::Uninitialized)));
    }

    #[test]
    fn record_size_is_as_documented() {
        // The documented frame-record size (x86-64): kept in step with `vm-runtime.md` and `limits.rs`.
        if cfg!(target_pointer_width = "64") {
            assert_eq!(std::mem::size_of::<Frame>(), FRAME_RECORD_BYTES_64);
        }
    }

    /// Representation adversarial tests: every old register kind x every
    /// writer x boundary payloads; out-of-window writes; exact layout; iterative release of deep chains. Ported to
    /// the compact representation: every heap kind is built in the state's own heap and "released" means the heap's
    /// live-object count returns to its value before the old kind was built.
    mod representation {
        use super::*;
        use crate::resources::{ErrorObj, Handle};
        use crate::value::{alloc_or_release, HObj, PlainFunc};

        // Old kinds: 0 Uninit, 1 Int, 2 Float, 3 Bool, 4 Unit, 5 Str, 6 Composite, 7 Func(plain,targs), 8 Func(closure),
        // 9 Cell, 10 Error, 11 Handle
        const OLD: usize = 12;
        fn make_old(k: usize, st: &mut ExecState) -> Option<Value> {
            let h = &mut st.heap;
            let a = |h: &mut Heap, p: HObj| alloc_or_release(h, p).unwrap();
            Some(match k {
                0 => return None,
                1 => Value::Int(i64::MIN),
                2 => Value::Float(f64::from_bits(0x7ff0_0000_0000_0001)),
                3 => Value::Bool(true),
                4 => Value::Unit,
                5 => a(h, HObj::Str(Rc::from("s"))),
                6 => {
                    let inner = a(h, HObj::Str(Rc::from("s")));
                    a(
                        h,
                        HObj::Comp {
                            type_idx: 1,
                            variant: 0,
                            fields: vec![inner],
                        },
                    )
                }
                7 => {
                    let tenv = st.tenvs.intern(Some(&Rc::new(Vec::new()))).unwrap();
                    Value::Func(PlainFunc {
                        func: 0,
                        sig: 0,
                        tenv,
                    })
                }
                8 => {
                    let inner = a(h, HObj::Str(Rc::from("s")));
                    a(
                        h,
                        HObj::Closure {
                            func: 0,
                            sig: 0,
                            tenv: 0,
                            caps: vec![inner],
                        },
                    )
                }
                9 => a(h, HObj::Cell(Value::Int(3))),
                10 => a(h, HObj::Error(Rc::new(ErrorObj::new(Rc::from("e"))))),
                11 => Value::Handle(Handle {
                    ty: 7,
                    slot: 9,
                    generation: 11,
                }),
                _ => unreachable!(),
            })
        }
        const FBITS: [u64; 9] = [
            0x7ff8_dead_beef_0001,
            0x7ff0_0000_0000_0001,
            0xfff8_0000_0000_0000,
            0x8000_0000_0000_0000,
            0,
            0x0000_0000_0000_0001,
            0x7ff0_0000_0000_0000,
            0xfff0_0000_0000_0000,
            0x7fef_ffff_ffff_ffff,
        ];
        const IVALS: [i64; 6] = [i64::MIN, i64::MAX, 0, -1, 1, 0x5555_5555_5555_5555];

        fn check_read(f: &FrameMut<'_>, r: Reg, want: &Value) {
            let got = f.read(r, 0).expect("initialized");
            match (got, want) {
                (Value::Float(a), Value::Float(b)) => assert_eq!(a.to_bits(), b.to_bits()),
                (g, w) => assert!(g == w, "got {g:?}, want {w:?}"),
            }
        }

        /// Every old kind x every writer x every boundary payload: exact read-back bits, exact release of the old value.
        #[test]
        fn transition_matrix_bits_and_release() {
            for old in 0..OLD {
                // writer 0: write_int, 1: write_float, 2: write_bool, 3: write(Value::Int), 4: write(Value::Float),
                // 5: write(owning new: Str), 6: write(Unit), 7: write(Composite)
                for w in 0..8 {
                    let n = if w == 0 || w == 3 {
                        IVALS.len()
                    } else if w == 1 || w == 4 {
                        FBITS.len()
                    } else {
                        2
                    };
                    for i in 0..n {
                        let mut st = one(3);
                        let base = st.heap.live();
                        let old_v = make_old(old, &mut st);
                        let new_s = witness(&mut st, "new");
                        let after_new = st.heap.live();
                        let new_obj = if w == 7 {
                            Some(
                                alloc_or_release(
                                    &mut st.heap,
                                    HObj::Comp {
                                        type_idx: 2,
                                        variant: 1,
                                        fields: vec![],
                                    },
                                )
                                .unwrap(),
                            )
                        } else {
                            None
                        };
                        let new_sv = if w == 5 {
                            Some(new_s.val(&mut st))
                        } else {
                            None
                        };
                        let built = st.heap.live();
                        let mut f = st.top_mut();
                        if let Some(v) = old_v {
                            f.write(Reg(1), v);
                        }
                        // neighbours must be untouched
                        f.write_int(Reg(0), 42);
                        f.write_float(Reg(2), f64::from_bits(0x7ff8_0000_0000_0abc));
                        let want = match w {
                            0 => {
                                f.write_int(Reg(1), IVALS[i]);
                                Value::Int(IVALS[i])
                            }
                            1 => {
                                let x = f64::from_bits(FBITS[i]);
                                f.write_float(Reg(1), x);
                                Value::Float(x)
                            }
                            2 => {
                                f.write_bool(Reg(1), i == 1);
                                Value::Bool(i == 1)
                            }
                            3 => {
                                f.write(Reg(1), Value::Int(IVALS[i]));
                                Value::Int(IVALS[i])
                            }
                            4 => {
                                let x = f64::from_bits(FBITS[i]);
                                f.write(Reg(1), Value::Float(x));
                                Value::Float(x)
                            }
                            5 => {
                                let v = new_sv.unwrap();
                                let want = v.dup(f.heap).unwrap();
                                f.write(Reg(1), v);
                                want
                            }
                            6 => {
                                f.write(Reg(1), Value::Unit);
                                Value::Unit
                            }
                            _ => {
                                let v = new_obj.unwrap();
                                let want = v.dup(f.heap).unwrap();
                                f.write(Reg(1), v);
                                want
                            }
                        };
                        // the old value is released right at the overwrite: only the new objects remain live
                        let old_objects = after_new - base - 1; // objects built for the old kind
                        let live = f.heap.live();
                        assert_eq!(
                            live,
                            built - old_objects,
                            "old {old} writer {w}: old value not released exactly"
                        );
                        check_read(&f, Reg(1), &want);
                        want.release(f.heap);
                        assert!(matches!(f.read(Reg(0), 0), Ok(Value::Int(42))));
                        assert!(
                            matches!(f.read(Reg(2), 0), Ok(Value::Float(x)) if x.to_bits() == 0x7ff8_0000_0000_0abc)
                        );
                        // second write of same type (payload-only path) after a transition
                        f.write_int(Reg(1), 5);
                        assert!(matches!(f.read(Reg(1), 0), Ok(Value::Int(5))));
                        st.pop();
                        assert_eq!(
                            new_s.rc(&st),
                            1,
                            "new string retained exactly once, released with its register"
                        );
                        new_s.end(&mut st);
                        assert_eq!(
                            st.heap.live(),
                            base,
                            "old {old} writer {w}: leak or over-release"
                        );
                    }
                }
            }
        }

        /// Writes outside the window are ignored by every writer (no panic, no effect on the window); an ignored owning
        /// write releases its value immediately.
        #[test]
        fn out_of_window_writes_are_ignored() {
            let mut st = one(1);
            let s = witness(&mut st, "x");
            let (v0, v3) = (s.val(&mut st), s.val(&mut st));
            let mut f = st.top_mut();
            f.write(Reg(0), v0);
            f.write_int(Reg(1), 1);
            f.write_float(Reg(7), 1.0);
            f.write_bool(Reg(u16::MAX as _), true);
            f.write(Reg(3), v3);
            assert!(f.read(Reg(1), 0).is_err());
            assert_eq!(
                s.rc(&st),
                2,
                "an ignored owning write releases its value immediately"
            );
            assert!(is_str(&st, st.top().read(Reg(0), 0), Some("x")));
            st.pop();
            s.end(&mut st);
            assert_eq!(st.heap.live(), 0);
        }

        #[test]
        #[cfg(target_pointer_width = "64")]
        fn layout_size_and_alignment_exact() {
            assert_eq!(std::mem::size_of::<Value>(), 16);
            assert_eq!(std::mem::size_of::<Slot>(), 16);
            assert_eq!(std::mem::align_of::<Value>(), 8);
            assert_eq!(std::mem::align_of::<Slot>(), 8);
            assert_eq!(std::mem::size_of::<Option<Value>>(), 16);
        }

        /// Overwriting a deep composite chain releases it iteratively (no native-stack recursion on the store path).
        #[test]
        fn overwrite_deep_chain_is_iterative() {
            let mut st = one(1);
            let mut v = Value::Unit;
            for i in 0..200_000u32 {
                v = alloc_or_release(
                    &mut st.heap,
                    HObj::Comp {
                        type_idx: 1,
                        variant: i & 1,
                        fields: vec![v],
                    },
                )
                .unwrap();
            }
            let mut f = st.top_mut();
            f.write(Reg(0), v);
            f.write_int(Reg(0), 1);
            assert!(matches!(f.read(Reg(0), 0), Ok(Value::Int(1))));
            assert_eq!(st.heap.live(), 0, "the whole chain was released");
        }
    }
}
