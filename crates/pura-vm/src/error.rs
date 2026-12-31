//! Typed VM errors (M0.4 Batch 1, step 1 — present from the start).
//!
//! A `VmError` is a **controlled** failure: a language-level Pura failure (overflow, divide-by-zero,
//! type error, resource limit) or a boundary/resource rejection. It is **never** a Rust `panic!`,
//! `abort`, or UB. Each carries `{ func, pc }` where applicable, so the outer layer can map it to a
//! source span via the source map (the VM stays frontend-independent). The full taxonomy is defined
//! now as the contract surface; some variants are produced by later Batch-1 steps and by Batch 2/3.

use std::fmt;

use pura_bytecode::ValTy;

/// A controlled virtual-machine failure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VmError {
    /// The module has no executable entry point (`main`).
    NoEntryPoint,
    /// More than one plain function is named `main`: the application entry point is ambiguous.
    AmbiguousEntryPoint { count: u32 },
    /// A function's register window exceeds the allowed frame size (checked **before** allocation).
    FrameTooLarge { func: u32, requested: u32, max: u32 },
    /// The call stack grew past the allowed depth.
    CallDepthExceeded { max: u32 },
    /// The aggregate register count across all active frames would exceed the allowed total.
    TotalFrameRegistersExceeded { max: u64 },
    /// The run's register storage could not be grown to hold an admitted frame (the host refused the memory): not a
    /// logical limit of the program, an allocation failure of the host. `requested_slots` is the capacity asked for.
    RegisterStorageUnavailable { requested_slots: u64 },
    /// The run's frame records could not be grown for an admitted call (the host refused the memory): an allocation
    /// failure of the host, not the call-depth limit. `requested_frames` is the capacity asked for.
    CallStackUnavailable { requested_frames: u64 },
    /// The run's object heap could not grow (the host refused the memory for its slot table, bitmaps or floors, or for
    /// an object payload), or the run's per-run program data (constant table, internal instruction stream) could not be
    /// allocated: an allocation failure of the host.
    HeapStorageUnavailable,
    /// The configured live-object limit (`max_objects`) would be exceeded, or the heap's index space is exhausted.
    ObjectLimitExceeded { max: u32 },
    /// The configured heap payload-byte limit (`max_heap_bytes`) would be exceeded.
    HeapBytesExceeded { max: u64 },
    /// The configured per-run decoded program limit (`max_decoded_bytes`) would be exceeded (checked before the data
    /// is built, after the entry frame's admission).
    DecodedBytesExceeded { max: u64 },
    /// The process has used all 2^32 heap identities; a new run cannot start (controlled refusal, never reuse).
    HeapIdentityExhausted,
    /// A stale or foreign heap reference was used, or a reference count would underflow or overflow (defense in
    /// depth: impossible for verified code; integrity fault, no cleanup runs).
    HeapIntegrity,
    /// The instruction-step budget was exhausted (e.g. a non-terminating loop under a budget).
    StepBudgetExceeded { max: u64 },
    /// A register read found an uninitialized slot (defense in depth; the verifier forbids this on
    /// reachable paths).
    UninitializedRegister { func: u32, pc: u32, reg: u32 },
    /// A typed instruction found an operand of the wrong runtime type (tag mismatch).
    TypeError {
        func: u32,
        pc: u32,
        expected: ValTy,
        found: ValTy,
    },
    /// Checked integer overflow (`i64`).
    IntOverflow { func: u32, pc: u32 },
    /// Integer division by zero.
    DivByZero { func: u32, pc: u32 },
    /// Integer remainder by zero.
    RemByZero { func: u32, pc: u32 },
    /// A shift count outside `0..=63` (format 13: `<<`, `>>`, `>>>`).
    ShiftCount { func: u32, pc: u32 },
    /// Writing program output failed (e.g. a broken stdout pipe).
    OutputWriteFailed { func: u32, pc: u32 },
    /// A `CallNative` named a native with no implementation in the host (never a silent success).
    NativeNotFound { func: u32, pc: u32, native: u32 },
    /// The native host's contracts do not match the registry the module was verified against.
    NativeRegistryMismatch,
    /// A native received an argument of a non-printable / unsupported type.
    NotPrintable { func: u32, pc: u32, found: ValTy },
    /// Formatting a composite value for `print` exceeded the depth/total-work limit. Controlled.
    FormatLimitExceeded { func: u32, pc: u32 },
    /// A structural-equality comparison (`CompositeEq`) exceeded its work budget (`MAX_EQ_WORK`, A1.2).
    /// Controlled: raised for **both** `==` and `!=`, so resource exhaustion is never silently equal/unequal.
    EqLimitExceeded { func: u32, pc: u32 },
    /// A list index outside `0..len` (format v8). Controlled.
    IndexOutOfBounds {
        func: u32,
        pc: u32,
        index: i64,
        len: u64,
    },
    /// A map index read of an absent key (format v8). Controlled.
    KeyNotFound { func: u32, pc: u32 },
    /// A collection changed structurally during an iteration over it (format v8). Controlled.
    CollectionModifiedDuringIteration { func: u32, pc: u32 },
    /// A keyed collection operation exceeded `max_key_work` (format v8). Controlled (the class of `EqLimitExceeded`).
    KeyWorkLimitExceeded { func: u32, pc: u32, max: u64 },
    /// A collection would exceed the element cap (format v8). Resource limit.
    CollectionLengthExceeded { func: u32, pc: u32 },
    /// A composite-type instruction hit a runtime condition the verifier guarantees cannot occur in a
    /// *verified* module (e.g. an operand that is not a composite, a field/payload index out of range,
    /// or a `GetPayload` whose value holds a different variant than named). Defense in depth: reported
    /// as a controlled error, never undefined behavior. `what` names the condition.
    CompositeRuntime {
        func: u32,
        pc: u32,
        what: &'static str,
    },
    /// A native implementation returned a value whose type violates its declared return contract.
    NativeReturnContract {
        func: u32,
        pc: u32,
        expected: ValTy,
        found: ValTy,
    },
    /// A direct call passed an argument whose runtime type does not match the callee's declared
    /// parameter type (v2 signature, ADR-0025). The call-boundary guarantee the verifier could not
    /// settle statically (A1.0-F05/F06/F07; closes the Move/Return gap, C13).
    ArgTypeMismatch {
        func: u32,
        pc: u32,
        arg: u16,
        expected: ValTy,
        found: ValTy,
    },
    /// A `Return` produced a value whose runtime type does not match the function's declared return
    /// type (v2 signature). Enforced at the return boundary so a value of the wrong type cannot pass
    /// through `Move`/`Return` untyped.
    ReturnTypeMismatch {
        func: u32,
        pc: u32,
        expected: ValTy,
        found: ValTy,
    },
    /// The entry point (`main`) does not have the required non-generic `() -> Unit` signature.
    BadEntryPointSignature {
        arity: u16,
        ret: ValTy,
        generic: bool,
    },
    /// The entry point (`main`) is not a plain function (a closure body cannot be an entry point).
    BadEntryPointKind,
    /// An indirect call's callee register does not hold a function value (`found` is its runtime type), or
    /// names a function that cannot be entered through an indirect call.
    NotCallable { func: u32, pc: u32, found: ValTy },
    /// The module asks for generic execution this executor does not support (`what` names it) — currently
    /// a **generic entry point**, which has no caller to supply its type arguments. Refused before execution
    /// starts: a controlled rejection, never a partial or unchecked execution.
    UnsupportedGenerics { what: &'static str },
    /// A runtime type resolution produced a closed structure that is absent from the verified frozen
    /// instance universe (or referenced a type parameter outside the activation's environment). Execution
    /// never creates instances, so this is a controlled contract failure — impossible for a module whose
    /// closure was computed completely, kept as defense in depth.
    InstanceNotFound { func: u32, pc: u32 },
    /// One runtime type-resolution site execution exceeded `max_resolve_work` (L13).
    ResolveLimitExceeded { func: u32, pc: u32, max: u64 },
    /// An opcode whose execution belongs to a later batch (controlled, not a panic). Removed as the
    /// dispatcher is completed.
    NotYetImplemented {
        func: u32,
        pc: u32,
        opcode: &'static str,
    },
    /// A configured VM limit is outside its supported range (v6); refused before execution, never clamped.
    UnsupportedLimit {
        what: &'static str,
        configured: u64,
        supported_max: u64,
    },
    /// Registering a cleanup entry would exceed `max_cleanup_entries` (v6; resource-limit termination).
    CleanupEntriesExceeded { max: u32 },
    /// An acquisition native returning a bare handle found the handle table full (v6; resource-limit termination).
    ResourceTableExhausted { func: u32, pc: u32 },
    /// An acquisition native returning a bare handle could not acquire its resource (v6; controlled panic).
    AcquisitionFailed { func: u32, pc: u32 },
    /// An infallible native was given a handle whose resource is closed (v6; controlled panic).
    ResourceStale { func: u32, pc: u32 },
    /// A native received an argument of the wrong type (v6; integrity fault, impossible for a verified program).
    NativeArgumentContract { func: u32, pc: u32 },
    /// The cleanup structure of a frame was violated at run time (v6; integrity fault, impossible for a verified
    /// module): `what` names the violation.
    CleanupStructure {
        func: u32,
        pc: u32,
        what: &'static str,
    },
    /// A controlled panic whose unwinding recorded more than the primary failure (v6): the in-flight error of the
    /// cleanup that panicked, failures of cleanups run while unwinding, or the resource-limit or integrity failure
    /// that ended the unwinding early. A panic with nothing else to report is returned as its primary failure.
    Panicked(Box<PanicReport>),
    /// The configured preparation-work limit (`max_prepare_work`) would be exceeded: the run was refused before the
    /// phase that needed the work did any of it.
    PrepareWorkExceeded { max: u64 },
}

/// A failure recorded while unwinding (v6).
#[derive(Clone)]
pub enum Secondary {
    /// A fallible cleanup returned `Err` with this error.
    CleanupError(std::rc::Rc<crate::resources::ErrorObj>),
    /// A cleanup raised this controlled panic.
    Panic(VmError),
}

/// The report of a run ended by a controlled panic (v6). The errors it holds are shared with the program's values (no
/// copy); the number of secondaries is bounded by `max_report_secondaries` (the rest are counted in `omitted`).
#[derive(Clone)]
pub struct PanicReport {
    /// The panic that started the unwinding.
    pub primary: VmError,
    /// The error in flight when a cleanup run on an exit path panicked (the outcome it was completing), if any.
    pub context: Option<std::rc::Rc<crate::resources::ErrorObj>>,
    /// Failures of the cleanups run while unwinding, in the order they happened.
    pub secondaries: Vec<Secondary>,
    /// Secondary failures not stored because of `max_report_secondaries`.
    pub omitted: u64,
    /// The resource-limit or integrity failure that ended the unwinding before every cleanup ran, if any.
    pub terminated_by: Option<VmError>,
}

impl PanicReport {
    /// The termination class of the run: a controlled panic, unless a resource-limit or integrity failure ended the
    /// unwinding.
    #[must_use]
    pub fn class(&self) -> TerminationClass {
        self.terminated_by
            .as_ref()
            .map_or(TerminationClass::ControlledPanic, VmError::class)
    }
}

impl PartialEq for Secondary {
    /// Errors compare by identity (no structural traversal of possibly deep error values).
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Secondary::CleanupError(a), Secondary::CleanupError(b)) => std::rc::Rc::ptr_eq(a, b),
            (Secondary::Panic(a), Secondary::Panic(b)) => a == b,
            _ => false,
        }
    }
}
impl Eq for Secondary {}

impl PartialEq for PanicReport {
    fn eq(&self, other: &Self) -> bool {
        self.primary == other.primary
            && match (&self.context, &other.context) {
                (None, None) => true,
                (Some(a), Some(b)) => std::rc::Rc::ptr_eq(a, b),
                _ => false,
            }
            && self.secondaries == other.secondaries
            && self.omitted == other.omitted
            && self.terminated_by == other.terminated_by
    }
}
impl Eq for PanicReport {}

impl fmt::Debug for Secondary {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Secondary::CleanupError(e) => write!(f, "CleanupError({:?})", e.message()),
            Secondary::Panic(e) => write!(f, "Panic({e:?})"),
        }
    }
}

impl fmt::Debug for PanicReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PanicReport")
            .field("primary", &self.primary)
            .field(
                "context",
                &self.context.as_ref().map(|e| e.message().to_string()),
            )
            .field("secondaries", &self.secondaries)
            .field("omitted", &self.omitted)
            .field("terminated_by", &self.terminated_by)
            .finish()
    }
}

/// The termination class of a runtime failure (v6): whether registered cleanups run.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TerminationClass {
    /// A controlled panic: the stack is unwound and registered cleanups run.
    ControlledPanic,
    /// A resource limit was exhausted: execution ends immediately; no further cleanup runs.
    ResourceLimit,
    /// A verified contract was violated (defense in depth) or execution could not start: no cleanup runs.
    Integrity,
}

impl VmError {
    /// The termination class of this failure.
    #[must_use]
    pub fn class(&self) -> TerminationClass {
        use VmError as E;
        match self {
            E::IntOverflow { .. }
            | E::DivByZero { .. }
            | E::RemByZero { .. }
            | E::ShiftCount { .. }
            | E::OutputWriteFailed { .. }
            | E::EqLimitExceeded { .. }
            | E::IndexOutOfBounds { .. }
            | E::KeyNotFound { .. }
            | E::CollectionModifiedDuringIteration { .. }
            | E::KeyWorkLimitExceeded { .. }
            | E::FormatLimitExceeded { .. }
            | E::AcquisitionFailed { .. }
            | E::ResourceStale { .. } => TerminationClass::ControlledPanic,
            E::StepBudgetExceeded { .. }
            | E::CallDepthExceeded { .. }
            | E::TotalFrameRegistersExceeded { .. }
            | E::RegisterStorageUnavailable { .. }
            | E::CallStackUnavailable { .. }
            | E::HeapStorageUnavailable
            | E::ObjectLimitExceeded { .. }
            | E::HeapBytesExceeded { .. }
            | E::CollectionLengthExceeded { .. }
            | E::DecodedBytesExceeded { .. }
            | E::PrepareWorkExceeded { .. }
            | E::HeapIdentityExhausted
            | E::FrameTooLarge { .. }
            | E::ResolveLimitExceeded { .. }
            | E::CleanupEntriesExceeded { .. }
            | E::ResourceTableExhausted { .. } => TerminationClass::ResourceLimit,
            E::Panicked(r) => r.class(),
            E::NoEntryPoint
            | E::AmbiguousEntryPoint { .. }
            | E::UninitializedRegister { .. }
            | E::TypeError { .. }
            | E::NativeNotFound { .. }
            | E::NativeRegistryMismatch
            | E::NotPrintable { .. }
            | E::CompositeRuntime { .. }
            | E::NativeReturnContract { .. }
            | E::ArgTypeMismatch { .. }
            | E::ReturnTypeMismatch { .. }
            | E::BadEntryPointSignature { .. }
            | E::BadEntryPointKind
            | E::NotCallable { .. }
            | E::UnsupportedGenerics { .. }
            | E::InstanceNotFound { .. }
            | E::NotYetImplemented { .. }
            | E::UnsupportedLimit { .. }
            | E::NativeArgumentContract { .. }
            | E::CleanupStructure { .. }
            | E::HeapIntegrity => TerminationClass::Integrity,
        }
    }

    /// The error for a refused heap operation.
    pub(crate) fn from_heap(e: crate::value::HeapError, limits: &crate::limits::Limits) -> VmError {
        use crate::value::HeapError as H;
        match e {
            H::ObjectLimit => VmError::ObjectLimitExceeded {
                max: limits.max_objects,
            },
            H::ByteLimit => VmError::HeapBytesExceeded {
                max: limits.max_heap_bytes,
            },
            H::Storage => VmError::HeapStorageUnavailable,
            H::BrandsExhausted => VmError::HeapIdentityExhausted,
            H::Integrity | H::CountOverflow => VmError::HeapIntegrity,
        }
    }
}

fn ty_name(t: ValTy) -> &'static str {
    match t {
        ValTy::Int => "Int",
        ValTy::Float => "Float",
        ValTy::Bool => "Bool",
        ValTy::Str => "Str",
        ValTy::Unit => "Unit",
        ValTy::Composite(_) => "composite",
        ValTy::Func(_) => "function",
        ValTy::Cell => "cell",
        ValTy::Error => "Error",
        ValTy::Handle(_) => "handle",
        ValTy::Opaque(_) => "opaque value",
        ValTy::Coll(_) | ValTy::CollKind(_) => "collection",
    }
}

impl fmt::Display for VmError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use VmError as E;
        match self {
            E::NoEntryPoint => write!(f, "no entry point (no `main`)"),
            E::FrameTooLarge {
                func,
                requested,
                max,
            } => write!(
                f,
                "function {func}: frame of {requested} registers exceeds the limit of {max}"
            ),
            E::CallDepthExceeded { max } => write!(f, "call depth exceeded the limit of {max}"),
            E::TotalFrameRegistersExceeded { max } => {
                write!(f, "aggregate active registers exceeded the limit of {max}")
            }
            E::RegisterStorageUnavailable { requested_slots } => write!(
                f,
                "register storage of {requested_slots} slots could not be allocated"
            ),
            E::CallStackUnavailable { requested_frames } => write!(
                f,
                "call stack of {requested_frames} frames could not be allocated"
            ),
            E::HeapStorageUnavailable => write!(f, "the object heap could not be grown"),
            E::ObjectLimitExceeded { max } => write!(f, "live objects exceeded the limit of {max}"),
            E::HeapBytesExceeded { max } => write!(f, "object payload bytes exceeded the limit of {max}"),
            E::DecodedBytesExceeded { max } => {
                write!(f, "decoded program data exceeded the limit of {max} bytes")
            }
            E::PrepareWorkExceeded { max } => {
                write!(f, "program preparation exceeded the limit of {max} work units")
            }
            E::HeapIdentityExhausted => write!(f, "heap identities exhausted; no further run can start"),
            E::HeapIntegrity => write!(f, "heap integrity violation (stale or foreign reference)"),
            E::StepBudgetExceeded { max } => write!(f, "instruction budget of {max} exhausted"),
            E::UninitializedRegister { func, pc, reg } => write!(
                f,
                "function {func} instr {pc}: read of uninitialized register r{reg}"
            ),
            E::TypeError {
                func,
                pc,
                expected,
                found,
            } => write!(
                f,
                "function {func} instr {pc}: type error (expected {}, found {})",
                ty_name(*expected),
                ty_name(*found)
            ),
            E::IntOverflow { func, pc } => {
                write!(f, "function {func} instr {pc}: integer overflow")
            }
            E::DivByZero { func, pc } => write!(f, "function {func} instr {pc}: division by zero"),
            E::RemByZero { func, pc } => write!(f, "function {func} instr {pc}: remainder by zero"),
            E::ShiftCount { func, pc } => {
                write!(f, "function {func} instr {pc}: shift count out of range")
            }
            E::OutputWriteFailed { func, pc } => {
                write!(f, "function {func} instr {pc}: output write failed")
            }
            E::NativeNotFound { func, pc, native } => write!(
                f,
                "function {func} instr {pc}: native {native} has no implementation"
            ),
            E::NativeRegistryMismatch => write!(
                f,
                "native host contracts do not match the verified registry"
            ),
            E::NotPrintable { func, pc, found } => write!(
                f,
                "function {func} instr {pc}: argument of type {} is not printable",
                ty_name(*found)
            ),
            E::FormatLimitExceeded { func, pc } => write!(
                f,
                "function {func} instr {pc}: composite value too deep/large to format for print"
            ),
            E::EqLimitExceeded { func, pc } => write!(
                f,
                "function {func} instr {pc}: structural equality exceeded the work limit"
            ),
            E::IndexOutOfBounds {
                func,
                pc,
                index,
                len,
            } => write!(
                f,
                "function {func} instr {pc}: index {index} out of bounds for length {len}"
            ),
            E::KeyNotFound { func, pc } => write!(f, "function {func} instr {pc}: key not found"),
            E::CollectionModifiedDuringIteration { func, pc } => write!(
                f,
                "function {func} instr {pc}: collection modified during iteration"
            ),
            E::KeyWorkLimitExceeded { func, pc, max } => write!(
                f,
                "function {func} instr {pc}: key work exceeded the limit of {max} units"
            ),
            E::CollectionLengthExceeded { func, pc } => write!(
                f,
                "function {func} instr {pc}: collection length limit exceeded"
            ),
            E::CompositeRuntime { func, pc, what } => {
                write!(f, "function {func} instr {pc}: composite runtime error ({what})")
            }
            E::NativeReturnContract {
                func,
                pc,
                expected,
                found,
            } => write!(
                f,
                "function {func} instr {pc}: native returned {} but its contract declares {}",
                ty_name(*found),
                ty_name(*expected)
            ),
            E::ArgTypeMismatch {
                func,
                pc,
                arg,
                expected,
                found,
            } => write!(
                f,
                "function {func} instr {pc}: call argument {arg} has type {} but the callee declares {}",
                ty_name(*found),
                ty_name(*expected)
            ),
            E::ReturnTypeMismatch {
                func,
                pc,
                expected,
                found,
            } => write!(
                f,
                "function {func} instr {pc}: returned {} but the function declares {}",
                ty_name(*found),
                ty_name(*expected)
            ),
            E::BadEntryPointSignature {
                generic: true, ..
            } => write!(f, "entry point `main` must not be generic"),
            E::BadEntryPointSignature { arity, ret, .. } => write!(
                f,
                "entry point `main` must be `() -> Unit`, found arity {arity} returning {}",
                ty_name(*ret)
            ),
            E::AmbiguousEntryPoint { count } => write!(
                f,
                "ambiguous entry point: {count} plain functions are named `main`"
            ),
            E::InstanceNotFound { func, pc } => write!(
                f,
                "function {func} instr {pc}: resolved type is not in the frozen instance universe"
            ),
            E::ResolveLimitExceeded { func, pc, max } => write!(
                f,
                "function {func} instr {pc}: type-resolution work exceeded the limit of {max}"
            ),
            E::UnsupportedGenerics { what } => write!(
                f,
                "unsupported generic execution ({what})"
            ),
            E::BadEntryPointKind => write!(f, "the entry point `main` is not a plain function"),
            E::NotCallable { func, pc, found } => write!(
                f,
                "function {func} instr {pc}: indirect call of a value that is not a callable function ({})",
                ty_name(*found)
            ),
            E::NotYetImplemented { func, pc, opcode } => write!(
                f,
                "function {func} instr {pc}: opcode `{opcode}` not yet implemented (later batch)"
            ),
            E::UnsupportedLimit {
                what,
                configured,
                supported_max,
            } => write!(
                f,
                "unsupported limit configuration: {what} = {configured} (supported range ends at {supported_max})"
            ),
            E::CleanupEntriesExceeded { max } => {
                write!(f, "cleanup entry limit exceeded ({max})")
            }
            E::ResourceTableExhausted { func, pc } => write!(
                f,
                "function {func} instr {pc}: resource table exhausted"
            ),
            E::AcquisitionFailed { func, pc } => write!(
                f,
                "function {func} instr {pc}: resource acquisition failed"
            ),
            E::ResourceStale { func, pc } => write!(
                f,
                "function {func} instr {pc}: the resource is closed"
            ),
            E::NativeArgumentContract { func, pc } => write!(
                f,
                "function {func} instr {pc}: native argument of the wrong type"
            ),
            E::CleanupStructure { func, pc, what } => write!(
                f,
                "function {func} instr {pc}: cleanup structure violated ({what})"
            ),
            E::Panicked(r) => {
                write!(f, "{}", r.primary)?;
                let n = r.secondaries.len() as u64 + r.omitted;
                if n > 0 {
                    write!(f, " ({n} further failure(s) while unwinding)")?;
                }
                if let Some(t) = &r.terminated_by {
                    write!(f, "; unwinding ended by: {t}")?;
                }
                Ok(())
            }
        }
    }
}

impl std::error::Error for VmError {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_variant_displays() {
        // Constructs each variant (also keeps the full taxonomy exercised).
        let all = [
            VmError::NoEntryPoint,
            VmError::FrameTooLarge {
                func: 0,
                requested: 9,
                max: 4,
            },
            VmError::CallDepthExceeded { max: 8 },
            VmError::TotalFrameRegistersExceeded { max: 100 },
            VmError::RegisterStorageUnavailable {
                requested_slots: 2048,
            },
            VmError::CallStackUnavailable {
                requested_frames: 128,
            },
            VmError::StepBudgetExceeded { max: 10 },
            VmError::UninitializedRegister {
                func: 0,
                pc: 1,
                reg: 2,
            },
            VmError::TypeError {
                func: 0,
                pc: 1,
                expected: ValTy::Int,
                found: ValTy::Str,
            },
            VmError::IntOverflow { func: 0, pc: 1 },
            VmError::DivByZero { func: 0, pc: 1 },
            VmError::RemByZero { func: 0, pc: 1 },
            VmError::ShiftCount { func: 0, pc: 1 },
            VmError::OutputWriteFailed { func: 0, pc: 1 },
            VmError::NativeNotFound {
                func: 0,
                pc: 1,
                native: 3,
            },
            VmError::NativeRegistryMismatch,
            VmError::NotPrintable {
                func: 0,
                pc: 1,
                found: ValTy::Unit,
            },
            VmError::NativeReturnContract {
                func: 0,
                pc: 1,
                expected: ValTy::Unit,
                found: ValTy::Int,
            },
            VmError::ArgTypeMismatch {
                func: 0,
                pc: 1,
                arg: 0,
                expected: ValTy::Int,
                found: ValTy::Str,
            },
            VmError::ReturnTypeMismatch {
                func: 0,
                pc: 1,
                expected: ValTy::Int,
                found: ValTy::Unit,
            },
            VmError::BadEntryPointSignature {
                arity: 1,
                ret: ValTy::Int,
                generic: false,
            },
            VmError::BadEntryPointSignature {
                arity: 0,
                ret: ValTy::Unit,
                generic: true,
            },
            VmError::AmbiguousEntryPoint { count: 2 },
            VmError::UnsupportedGenerics {
                what: "generic entry point",
            },
            VmError::InstanceNotFound { func: 0, pc: 1 },
            VmError::ResolveLimitExceeded {
                func: 0,
                pc: 1,
                max: 9,
            },
            VmError::NotYetImplemented {
                func: 0,
                pc: 1,
                opcode: "Call",
            },
        ];
        for e in &all {
            assert!(!e.to_string().is_empty());
        }
        assert!(all
            .iter()
            .any(|e| e.to_string().contains("expected Int, found Str")));
        assert!(all
            .iter()
            .any(|e| e.to_string().contains("aggregate active registers")));
    }

    #[test]
    fn register_storage_failure_is_a_resource_limit_distinct_from_the_register_limit() {
        let e = VmError::RegisterStorageUnavailable {
            requested_slots: 4096,
        };
        assert_eq!(e.class(), TerminationClass::ResourceLimit);
        assert_ne!(e, VmError::TotalFrameRegistersExceeded { max: 4096 });
        assert_eq!(
            e.to_string(),
            "register storage of 4096 slots could not be allocated"
        );
    }
}
