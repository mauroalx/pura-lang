//! Call frames and execution state (M0.4 Batch 1, step 3).
//!
//! A [`Frame`] is one function activation: its register window, program counter, and the caller
//! register that will receive its result. The register window is allocated **only after** its size is
//! validated against [`Limits`] (no allocation proportional to an unchecked `num_registers`). Frame
//! destruction and reference release are deterministic (RAII): dropping a `Frame` drops its `Slot`s,
//! and any `Rc<str>` value decrements its count — no concurrent collector. The full call stack lives
//! in [`ExecState`]; Batch 1 uses a single (main) frame — nested calls are Batch 2.

use std::rc::Rc;

use pura_bytecode::{ClosedArg, FuncIdx, Reg, ValTy};

use crate::error::VmError;
use crate::limits::Limits;
use crate::value::{FuncValue, Slot, Value};

/// One function activation record.
#[derive(Debug)]
pub struct Frame {
    pub func: FuncIdx,
    pub registers: Vec<Slot>,
    pub pc: usize,
    /// The caller register that receives this frame's return value.
    pub return_dst: Reg,
    /// This activation's generic type environment: the concrete canonical type argument of each of the
    /// function's type parameters (`Param(k)` ↦ `tenv[k]`), resolved by the caller at the call site, or carried
    /// by the function value called (`None` for a non-generic function). Immutable and reference-counted: a plain
    /// function value made by `LoadSelf` and a frame entered through a value share it, never copy it.
    pub tenv: Option<Rc<Vec<ClosedArg>>>,
    /// The function value this activation was called through (`CallIndirect`), held by the frame — a root, never
    /// a heap edge. For a closure body it is the closure instance whose captures `GetCapture` reads and which
    /// `LoadSelf` yields; `None` for a direct call.
    pub callee: Option<FuncValue>,
    /// The index in the run's cleanup stack where this frame's cleanup entries begin (v6): the frame's entries are
    /// `cleanups[cleanup_base..]` while it is the top frame. Set when the frame is pushed.
    pub cleanup_base: usize,
    /// What kind of activation this is (v6): an ordinary call, or a cleanup closure being run.
    pub kind: FrameKind,
}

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
#[derive(Clone, Debug)]
pub enum CleanupEntry {
    /// A cleanup closure (built inside the entry; never in a register).
    Closure(FuncValue),
    /// The disposal of a native handle through its catalog disposer.
    Dispose {
        handle: crate::resources::Handle,
        disposer: u32,
        fallible: bool,
    },
}

impl Frame {
    /// This activation's type environment (empty for a non-generic function).
    #[must_use]
    pub fn tenv_slice(&self) -> &[ClosedArg] {
        self.tenv.as_deref().map_or(&[], Vec::as_slice)
    }

    /// Allocates a frame **after** validating its size against `limits` — the size check happens
    /// before the `Vec` is allocated, so a huge `num_registers` fails with a controlled error rather
    /// than an unbounded allocation.
    ///
    /// # Errors
    /// [`VmError::FrameTooLarge`] if `num_registers` exceeds `limits.max_frame_registers`.
    pub fn new(
        func: FuncIdx,
        num_registers: u32,
        return_dst: Reg,
        limits: &Limits,
    ) -> Result<Self, VmError> {
        if num_registers > limits.max_frame_registers {
            return Err(VmError::FrameTooLarge {
                func: func.0,
                requested: num_registers,
                max: limits.max_frame_registers,
            });
        }
        Ok(Frame {
            func,
            registers: vec![Slot::Uninitialized; num_registers as usize],
            pc: 0,
            return_dst,
            tenv: None,
            callee: None,
            cleanup_base: 0,
            kind: FrameKind::Ordinary,
        })
    }

    /// Reads a register, requiring it to be initialized (defense in depth).
    ///
    /// # Errors
    /// [`VmError::UninitializedRegister`] if the slot is uninitialized (the verifier forbids this on
    /// reachable paths; checked anyway).
    pub fn read(&self, reg: Reg, pc: u32) -> Result<&Value, VmError> {
        match self.registers.get(reg.0 as usize) {
            Some(Slot::Value(v)) => Ok(v),
            _ => Err(VmError::UninitializedRegister {
                func: self.func.0,
                pc,
                reg: reg.0,
            }),
        }
    }

    /// Writes (materializes / substitutes) a value into a register. Any previous value in the slot is
    /// dropped (its `Rc` released) deterministically.
    pub fn write(&mut self, reg: Reg, value: Value) {
        if let Some(slot) = self.registers.get_mut(reg.0 as usize) {
            *slot = Slot::Value(value);
        }
    }

    // ---- Typed reads: the runtime tag check that discharges the verifier's type obligations. ----

    /// Reads an `Int`, or a controlled [`VmError::TypeError`] if the tag is not `Int`.
    pub fn read_int(&self, reg: Reg, pc: u32) -> Result<i64, VmError> {
        let v = self.read(reg, pc)?;
        v.as_int()
            .ok_or_else(|| self.type_error(pc, ValTy::Int, v.ty()))
    }
    /// Reads a `Float`, or a controlled [`VmError::TypeError`].
    pub fn read_float(&self, reg: Reg, pc: u32) -> Result<f64, VmError> {
        let v = self.read(reg, pc)?;
        v.as_float()
            .ok_or_else(|| self.type_error(pc, ValTy::Float, v.ty()))
    }
    /// Reads a `Bool`, or a controlled [`VmError::TypeError`].
    pub fn read_bool(&self, reg: Reg, pc: u32) -> Result<bool, VmError> {
        let v = self.read(reg, pc)?;
        v.as_bool()
            .ok_or_else(|| self.type_error(pc, ValTy::Bool, v.ty()))
    }
    /// Reads a `Str` (cloning the cheap `Rc`), or a controlled [`VmError::TypeError`].
    pub fn read_str(&self, reg: Reg, pc: u32) -> Result<Rc<str>, VmError> {
        let v = self.read(reg, pc)?;
        v.as_str()
            .cloned()
            .ok_or_else(|| self.type_error(pc, ValTy::Str, v.ty()))
    }

    fn type_error(&self, pc: u32, expected: ValTy, found: ValTy) -> VmError {
        VmError::TypeError {
            func: self.func.0,
            pc,
            expected,
            found,
        }
    }
}

/// The VM execution state: the call stack, the **aggregate** active-register count, the cleanup and handle
/// tables, and the instruction-step counter (counted only under a finite step policy). Frames are admitted before
/// they are built and pushed and popped with `active_registers` kept consistent across every push and pop.
#[derive(Debug)]
pub struct ExecState {
    pub stack: Vec<Frame>,
    /// Sum of `registers.len()` across all active frames (kept in sync by `push`/`pop`).
    pub active_registers: u64,
    /// Global instruction counter — never reset per frame.
    pub steps: u64,
    /// The run's cleanup stack (v6): every frame's registered entries, contiguous per frame in frame order.
    pub cleanups: Vec<CleanupEntry>,
    /// Live cleanup entries (v6): registered, detached while unwinding, or being run. Incremented at registration
    /// (checked first) and decremented only at completion; detachment never resets it.
    pub live_entries: u64,
    /// The run's native handle table (v6).
    pub handles: crate::resources::HandleTable,
    /// The error in flight on the exit whose disposal just failed with a controlled panic (v6): the context of that
    /// panic. Set only between that failure and the start of the unwinding.
    pub panic_context: Option<Rc<crate::resources::ErrorObj>>,
}

impl Default for ExecState {
    fn default() -> Self {
        Self::new()
    }
}

impl ExecState {
    #[must_use]
    pub fn new() -> Self {
        Self::with_handle_slots(Limits::default().max_handle_slots)
    }

    /// A fresh state whose handle table holds at most `max_handle_slots` slots.
    #[must_use]
    pub fn with_handle_slots(max_handle_slots: u32) -> Self {
        ExecState {
            stack: Vec::new(),
            active_registers: 0,
            steps: 0,
            cleanups: Vec::new(),
            live_entries: 0,
            handles: crate::resources::HandleTable::new(max_handle_slots),
            panic_context: None,
        }
    }

    /// Admits a new frame of `num_registers` registers for `func`, **before** its registers are allocated: the frame
    /// size (`max_frame_registers`), then the call depth, then the aggregate of active registers, with checked
    /// arithmetic. The interpreter admits every frame this way before building it, so a rejected call never allocates
    /// a frame beyond the configured limits; [`ExecState::push`] repeats the depth and aggregate checks.
    ///
    /// # Errors
    /// [`VmError::FrameTooLarge`], [`VmError::CallDepthExceeded`] or [`VmError::TotalFrameRegistersExceeded`].
    pub fn admit_frame(
        &self,
        func: FuncIdx,
        num_registers: u32,
        limits: &Limits,
    ) -> Result<(), VmError> {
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
        self.active_registers
            .checked_add(u64::from(num_registers))
            .filter(|t| *t <= limits.max_total_registers)
            .map(|_| ())
            .ok_or(VmError::TotalFrameRegistersExceeded {
                max: limits.max_total_registers,
            })
    }

    /// Pushes a frame, enforcing the call-depth limit **and** the aggregate-register limit, with
    /// checked arithmetic — both are validated **before** the frame joins the stack.
    ///
    /// # Errors
    /// [`VmError::CallDepthExceeded`] or [`VmError::TotalFrameRegistersExceeded`].
    pub fn push(&mut self, mut frame: Frame, limits: &Limits) -> Result<(), VmError> {
        if self.stack.len() as u64 >= u64::from(limits.max_call_depth) {
            return Err(VmError::CallDepthExceeded {
                max: limits.max_call_depth,
            });
        }
        let frame_regs = frame.registers.len() as u64;
        let new_total = self
            .active_registers
            .checked_add(frame_regs)
            .filter(|t| *t <= limits.max_total_registers)
            .ok_or(VmError::TotalFrameRegistersExceeded {
                max: limits.max_total_registers,
            })?;
        self.active_registers = new_total;
        frame.cleanup_base = self.cleanups.len();
        self.stack.push(frame);
        Ok(())
    }

    /// Pops the top frame, deterministically releasing its registers' references and decrementing the
    /// aggregate count (kept consistent on both normal returns and failures).
    pub fn pop(&mut self) -> Option<Frame> {
        let frame = self.stack.pop()?;
        self.active_registers = self
            .active_registers
            .saturating_sub(frame.registers.len() as u64);
        Some(frame)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::rc::Rc;

    #[test]
    fn frames_are_admitted_at_their_exact_limits_before_allocation() {
        let limits = Limits {
            max_frame_registers: 8,
            max_total_registers: 10,
            max_call_depth: 2,
            ..Limits::default()
        };
        let f = FuncIdx(0);
        let mut state = ExecState::with_handle_slots(0);
        // Empty stack: a frame of exactly the frame limit fits; one register more is too large.
        assert_eq!(state.admit_frame(f, 8, &limits), Ok(()));
        assert!(matches!(
            state.admit_frame(f, 9, &limits),
            Err(VmError::FrameTooLarge {
                requested: 9,
                max: 8,
                ..
            })
        ));
        state
            .push(Frame::new(f, 8, Reg(0), &limits).unwrap(), &limits)
            .unwrap();
        // Aggregate: 8 active, so 2 more is exactly the limit and 3 is one over.
        assert_eq!(state.admit_frame(f, 2, &limits), Ok(()));
        assert_eq!(
            state.admit_frame(f, 3, &limits),
            Err(VmError::TotalFrameRegistersExceeded { max: 10 })
        );
        state
            .push(Frame::new(f, 2, Reg(0), &limits).unwrap(), &limits)
            .unwrap();
        // Depth: two frames is the limit, so a third is refused even with no registers; size is checked first.
        assert_eq!(
            state.admit_frame(f, 0, &limits),
            Err(VmError::CallDepthExceeded { max: 2 })
        );
        assert!(matches!(
            state.admit_frame(f, 9, &limits),
            Err(VmError::FrameTooLarge { .. })
        ));
        // Overflow of the aggregate count is a refusal, never a wrap.
        let wide = Limits {
            max_frame_registers: 8,
            max_total_registers: u64::MAX,
            max_call_depth: 10,
            ..Limits::default()
        };
        let mut s2 = ExecState::with_handle_slots(0);
        s2.active_registers = u64::MAX - 1;
        assert_eq!(
            s2.admit_frame(f, 2, &wide),
            Err(VmError::TotalFrameRegistersExceeded { max: u64::MAX })
        );
    }

    #[test]
    fn frame_size_validated_before_allocation() {
        let limits = Limits {
            max_frame_registers: 8,
            ..Limits::default()
        };
        // A huge window is rejected with a controlled error, NOT a huge allocation.
        let err = Frame::new(FuncIdx(0), u32::MAX, Reg(0), &limits).unwrap_err();
        assert_eq!(
            err,
            VmError::FrameTooLarge {
                func: 0,
                requested: u32::MAX,
                max: 8
            }
        );
        // Within the limit, allocation succeeds and slots start uninitialized.
        let f = Frame::new(FuncIdx(0), 3, Reg(0), &limits).unwrap();
        assert_eq!(f.registers.len(), 3);
        assert!(f.registers.iter().all(|s| !s.is_initialized()));
    }

    #[test]
    fn read_uninitialized_is_controlled_error() {
        let f = Frame::new(FuncIdx(0), 2, Reg(0), &Limits::default()).unwrap();
        assert_eq!(
            f.read(Reg(0), 5).unwrap_err(),
            VmError::UninitializedRegister {
                func: 0,
                pc: 5,
                reg: 0
            }
        );
    }

    #[test]
    fn write_then_read_roundtrips_and_releases_on_overwrite() {
        let mut f = Frame::new(FuncIdx(0), 1, Reg(0), &Limits::default()).unwrap();
        let s = Rc::from("x");
        f.write(Reg(0), Value::Str(Rc::clone(&s)));
        assert_eq!(Rc::strong_count(&s), 2);
        assert_eq!(f.read(Reg(0), 0).unwrap().ty(), pura_bytecode::ValTy::Str);
        // Overwriting drops the previous value's reference deterministically.
        f.write(Reg(0), Value::Int(1));
        assert_eq!(Rc::strong_count(&s), 1, "overwrite released the old Rc");
        assert_eq!(f.read(Reg(0), 0).unwrap(), &Value::Int(1));
    }

    #[test]
    fn frame_drop_releases_references() {
        let s = Rc::from("y");
        {
            let mut f = Frame::new(FuncIdx(0), 1, Reg(0), &Limits::default()).unwrap();
            f.write(Reg(0), Value::Str(Rc::clone(&s)));
            assert_eq!(Rc::strong_count(&s), 2);
        } // frame dropped here
        assert_eq!(Rc::strong_count(&s), 1, "frame destruction released the Rc");
    }

    #[test]
    fn call_depth_is_bounded() {
        let limits = Limits {
            max_call_depth: 2,
            ..Limits::default()
        };
        let mut st = ExecState::new();
        st.push(Frame::new(FuncIdx(0), 0, Reg(0), &limits).unwrap(), &limits)
            .unwrap();
        st.push(Frame::new(FuncIdx(0), 0, Reg(0), &limits).unwrap(), &limits)
            .unwrap();
        let err = st
            .push(Frame::new(FuncIdx(0), 0, Reg(0), &limits).unwrap(), &limits)
            .unwrap_err();
        assert_eq!(err, VmError::CallDepthExceeded { max: 2 });
    }

    #[test]
    fn aggregate_registers_are_tracked_and_bounded() {
        // Aggregate limit of 5 active registers; two frames of 3 would exceed it.
        let limits = Limits {
            max_total_registers: 5,
            ..Limits::default()
        };
        let mut st = ExecState::new();
        st.push(Frame::new(FuncIdx(0), 3, Reg(0), &limits).unwrap(), &limits)
            .unwrap();
        assert_eq!(st.active_registers, 3);
        let err = st
            .push(Frame::new(FuncIdx(0), 3, Reg(0), &limits).unwrap(), &limits)
            .unwrap_err();
        assert_eq!(err, VmError::TotalFrameRegistersExceeded { max: 5 });
        assert_eq!(
            st.active_registers, 3,
            "a rejected push does not change the total"
        );
        st.pop();
        assert_eq!(st.active_registers, 0, "pop decrements the aggregate");
    }

    #[test]
    fn frame_and_aggregate_register_limits_are_exact() {
        let limits = Limits {
            max_frame_registers: 4,
            max_total_registers: 6,
            ..Limits::default()
        };
        assert!(Frame::new(FuncIdx(0), 4, Reg(0), &limits).is_ok());
        assert!(matches!(
            Frame::new(FuncIdx(0), 5, Reg(0), &limits),
            Err(VmError::FrameTooLarge { .. })
        ));
        // Two frames of 3 fill the aggregate exactly; one more register is refused.
        let mut st = ExecState::new();
        for _ in 0..2 {
            st.push(Frame::new(FuncIdx(0), 3, Reg(0), &limits).unwrap(), &limits)
                .unwrap();
        }
        assert_eq!(st.active_registers, 6);
        assert_eq!(
            st.push(Frame::new(FuncIdx(0), 1, Reg(0), &limits).unwrap(), &limits)
                .unwrap_err(),
            VmError::TotalFrameRegistersExceeded { max: 6 }
        );
    }

    #[test]
    fn typed_reads_check_the_tag() {
        let mut f = Frame::new(FuncIdx(0), 2, Reg(0), &Limits::default()).unwrap();
        f.write(Reg(0), Value::Int(7));
        f.write(Reg(1), Value::Bool(true));
        assert_eq!(f.read_int(Reg(0), 0).unwrap(), 7);
        // Reading an Int register as a Bool is a controlled type error.
        assert_eq!(
            f.read_bool(Reg(0), 3).unwrap_err(),
            VmError::TypeError {
                func: 0,
                pc: 3,
                expected: ValTy::Bool,
                found: ValTy::Int
            }
        );
        assert!(f.read_bool(Reg(1), 0).unwrap());
    }
}
