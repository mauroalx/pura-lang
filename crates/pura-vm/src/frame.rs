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

/// The VM execution state: the call stack, the **aggregate** active-register count, and the
/// global instruction-step counter. Batch 1 held only the entry frame; Batch 2 pushes/pops
/// callee frames, keeping `active_registers` consistent across every push and pop.
#[derive(Debug, Default)]
pub struct ExecState {
    pub stack: Vec<Frame>,
    /// Sum of `registers.len()` across all active frames (kept in sync by `push`/`pop`).
    pub active_registers: u64,
    /// Global instruction counter — never reset per frame.
    pub steps: u64,
}

impl ExecState {
    #[must_use]
    pub fn new() -> Self {
        ExecState {
            stack: Vec::new(),
            active_registers: 0,
            steps: 0,
        }
    }

    /// Pushes a frame, enforcing the call-depth limit **and** the aggregate-register limit, with
    /// checked arithmetic — both are validated **before** the frame joins the stack.
    ///
    /// # Errors
    /// [`VmError::CallDepthExceeded`] or [`VmError::TotalFrameRegistersExceeded`].
    pub fn push(&mut self, frame: Frame, limits: &Limits) -> Result<(), VmError> {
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
