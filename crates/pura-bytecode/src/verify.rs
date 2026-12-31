//! Bytecode verifier (M0.3 step 7; v4 generics, A1.3).
//!
//! Given a [`BytecodeModule`](crate::BytecodeModule) — **from any source**: the decoder, the
//! compiler, or direct programmatic construction — the verifier decides whether the module is
//! *structurally sound and safe to hand to an executor*, **without executing it** and **without
//! depending on the frontend** (this crate stays `std`-only, MILESTONE_0 §12).
//!
//! It never assumes the module came through [`decode`](crate::decode): every check is performed from
//! scratch. Verification covers these layers, which must not be conflated (see
//! `docs/internals/bytecode-verification.md`):
//!
//! 1. **Structural validity** (all instructions, *including unreachable ones*): constant / function
//!    / native indices in range, registers within the frame, call argument ranges (checked with
//!    64-bit arithmetic so `base + argc` cannot overflow), call arity, jump targets in range — and, for
//!    the v4 generic model, every serialized type expression (scope, arity, base range, nesting depth,
//!    aggregate node/byte budgets) and every generic instruction operand.
//! 2. **Generic well-formedness** (v4): the type-definition graph is acyclic; every type application in a
//!    definition slot, signature, open-type table and call type-argument list entails its base's
//!    declared bounds; the parameter-level growth check rejects an unbounded instantiation closure; the
//!    frozen canonical instance universe is built from explicit roots and every instance entails its
//!    bounds. All of it is charged against aggregate budgets before the guarded work.
//! 3. **Control-flow analysis**: a minimal CFG (entry, successors, conditional/unconditional jumps,
//!    joins, backedges), reachability, and the absence of invalid fallthrough past the end of the
//!    code. Infinite-but-valid loops are **accepted** — the verifier does not prove termination.
//! 4. **Definite register initialization**: a conservative, fixpoint "must" analysis. A reachable
//!    instruction may read only registers that are initialized on **every** reachable path to it
//!    (intersection at joins); an uninitialized register is **not** `Unit`/`nil`/any value.
//! 5. **Static type safety from the signatures** (ADR-0025, v4): each instruction's operand/result
//!    types follow from its opcode, the constant pool, and the authoritative per-function signatures. A
//!    generic function's body is verified **once**, with its type parameters abstract: a
//!    capability-gated operation on a type parameter is allowed only if the parameter's declared bounds
//!    provide the capability, `ValueEq`/`ValueCmp` require the **same** static operand type, and
//!    type-agnostic moves/returns preserve the exact type. Each call to a generic function substitutes its
//!    type arguments into the callee's signature. A statically *known-wrong* type is **rejected**. In a
//!    non-generic function, what remains statically unknown (a join of two different concrete types, or a
//!    native argument whose type the registry does not pin down) is recorded as an explicit **VM
//!    obligation**, never silently assumed safe; in a generic function such a join is rejected.
//!
//! The verifier is **not** a sandbox, does not guarantee termination, and does not replace runtime
//! resource controls (those are the VM, M0.4). A successful verification is a *witness* ([`Verified`])
//! that borrows the module immutably, so the module cannot be mutated behind the witness's back.

use std::collections::{HashMap, VecDeque};
use std::fmt;

use crate::verify_generic::{
    build_closure, build_universe, check_def_graph, growth_check, instance_caps, prepass, Budget,
    CapsEval, Gen, InstSigs, Prepass, Scope, VTy,
};
use crate::{
    const_in_range, func_in_range, offset_in_range, BytecodeModule, CapabilityBits, ClosedArg,
    ClosedEntry, FuncIdx, FuncTypeEntry, FunctionChunk, InstanceEntry, Instr, TypeDef, TypeExpr,
    TypeRef, TypeTag,
};

// ---- Native registry (injected; no frontend dependency, no per-name logic) --------------

/// A value type the verifier reasons about. These mirror the constant kinds and the types implied
/// by the typed opcodes; they are **not** a runtime value representation. Only **concrete** types appear
/// here: the abstract types of a generic function body are internal to the verifier and never escape it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ValTy {
    Int,
    Float,
    Bool,
    Str,
    Unit,
    /// A composite instance type (v4), identified by its canonical `TypeInstanceId` (index into the
    /// module's frozen closed table). Two composite values are the same verifier type iff their
    /// instance ids are equal.
    Composite(u32),
    /// A structural function type (v5), identified by its canonical function-type id (index into the
    /// module's frozen closed table). Two function values have the same type iff their ids are equal.
    Func(u32),
    /// The run-time tag of a cell — an internal reference created by `CellNew`. Never the type of a value position:
    /// the verifier rejects every value use of a cell, so no signature, field or check ever has this type.
    Cell,
    /// The prelude `Error` value (v6).
    Error,
    /// An opaque native handle of the catalog's handle type `id` (v6).
    Handle(u16),
    /// An opaque value of the catalog's value type `id` (format v13); its capabilities are the registry's.
    Opaque(u16),
    /// A collection or weak-reference type (v8), identified by its canonical closed-table id.
    Coll(u32),
    /// **Runtime only** (never a static type): the identity of a collection or weak value, which carries no element
    /// types (they are established by verification). It conforms to every closed collection type of the same constructor
    /// ([`Verified::conforms`]); the element types are established by verification.
    CollKind(crate::CollCtor),
}

/// The concrete types whose values the scalar-`Move` evidence ([`Verified::scalar_move_proven`]) covers: a proven
/// `Move` reads a value of one of these kinds, an inline scalar. This is the single definition of the set: the
/// verifier records the evidence through [`InlineScalar::of`], and every executor that acts on the evidence matches on
/// this type exhaustively (no wildcard), so adding a kind here fails to compile there until it is handled. Experimental.
#[doc(hidden)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum InlineScalar {
    Int,
    Float,
    Bool,
    Unit,
}

impl InlineScalar {
    /// Every kind, in declaration order.
    pub const ALL: [InlineScalar; 4] = [
        InlineScalar::Int,
        InlineScalar::Float,
        InlineScalar::Bool,
        InlineScalar::Unit,
    ];

    /// The kind of a concrete type, or `None` when its values are not inline scalars.
    #[must_use]
    pub const fn of(t: ValTy) -> Option<InlineScalar> {
        match t {
            ValTy::Int => Some(InlineScalar::Int),
            ValTy::Float => Some(InlineScalar::Float),
            ValTy::Bool => Some(InlineScalar::Bool),
            ValTy::Unit => Some(InlineScalar::Unit),
            ValTy::Str
            | ValTy::Composite(_)
            | ValTy::Func(_)
            | ValTy::Cell
            | ValTy::Error
            | ValTy::Handle(_)
            | ValTy::Opaque(_)
            | ValTy::Coll(_)
            | ValTy::CollKind(_) => None,
        }
    }
}

impl ValTy {
    pub(crate) fn name(self) -> &'static str {
        match self {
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

    /// The verifier value type a serialized [`TypeTag`] (v2 signatures, ADR-0025) denotes. The two
    /// enums are deliberately 1:1 for the M0/A1.0 primitive subset; reserved tags do not exist as
    /// `TypeTag` values (the decoder rejects unknown tag bytes), so this is total. Public so the VM can
    /// reconcile a runtime value's type against a declared signature at the call/return boundary.
    #[must_use]
    pub fn from_tag(t: TypeTag) -> ValTy {
        match t {
            TypeTag::Unit => ValTy::Unit,
            TypeTag::Bool => ValTy::Bool,
            TypeTag::Int => ValTy::Int,
            TypeTag::Float => ValTy::Float,
            TypeTag::Str => ValTy::Str,
            TypeTag::Composite(idx) => ValTy::Composite(idx),
        }
    }
}

/// The call-arity contract of a native function. `print` is variadic (MILESTONE_0 §9.1), so the
/// contract must express "at least N", not only a fixed count.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NativeArity {
    /// Exactly `n` arguments.
    Fixed(u16),
    /// At least `min` arguments (variadic).
    AtLeast(u16),
}

/// The verifier-visible contract of one native function: its arity, its return type, and the
/// capabilities its arguments must provide. Concrete argument types are checked by the VM against the
/// native's runtime contract (a VM obligation); an argument whose static type is **abstract** (a type
/// parameter or an open generic application inside a generic function) must statically provide
/// `arg_caps` — e.g. `print` requires `Printable` — because its concrete type is only known per
/// instantiation.
///
/// This is a **shared contract type owned by `pura-bytecode`**, populated by whoever runs the
/// verifier (the compiler's tests today, the VM's native registry at M0.4). It carries **no**
/// function name and triggers **no** per-name special-casing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NativeSig {
    pub arity: NativeArity,
    pub ret: NativeRet,
    /// Capabilities every argument with an abstract static type must provide (empty = none required).
    pub arg_caps: CapabilityBits,
}

/// The return contract of a native (v6). A leaf is a module-independent value type (`Unit`, `Bool`, `Int`, `Float`,
/// `Str`, `Error` or a `Handle`); `Option`/`Result` are **module-relative**: the verifier resolves them to the unique
/// closed instance of the module's intrinsic prelude definition applied to the leaves (missing → a verification
/// error), and the VM receives that resolved type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NativeRet {
    /// A leaf value type.
    Val(ValTy),
    /// `Option<leaf>` of the module's intrinsic `Option`.
    Option(ValTy),
    /// `Result<ok, err>` of the module's intrinsic `Result`.
    Result(ValTy, ValTy),
}

/// A type pattern of a parametric native signature (format v8): a fixed leaf, a type parameter, a collection type
/// over patterns, or (return only) the module's intrinsic `Option` or `Result` over patterns.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum NTy {
    /// A fixed primitive leaf (`Int`, `Float`, `Bool`, `Str` or `Unit`).
    Leaf(ValTy),
    /// The `k`-th type parameter of the signature.
    TParam(u8),
    /// A collection or weak type over patterns (`args.len() == ctor.arity()`).
    Coll(crate::CollCtor, Vec<NTy>),
    /// `Option<pattern>` of the module's intrinsic `Option` (return position only).
    Option(Box<NTy>),
    /// `Result<ok, err>` of the module's intrinsic `Result` (return position only; the error is the prelude `Error`).
    Result(Box<NTy>, Box<NTy>),
}

/// A parametric native signature (format v8): type parameters with their capability bounds, the parameter patterns
/// (one per argument) and the return pattern. A call site's argument types bind every type parameter (first-order
/// matching: no unification of two unknowns); the return is the substitution of the return pattern, which the call
/// site declares (`CallNativeT.ret`) and the verifier checks. Host-registered and identity-checked, not encoded.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct ParamSig {
    pub tparams: Vec<CapabilityBits>,
    pub params: Vec<NTy>,
    pub ret: NTy,
}

/// The contract of one handle type of the native catalog (v6), indexed by its handle-type id: the native that
/// disposes it (`fn(Handle) -> Unit` or `fn(Handle) -> Result<Unit, Error>`), and whether that disposal is fallible.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HandleTypeSig {
    pub disposer: u32,
    pub fallible: bool,
}

/// The registry of native-function contracts, indexed by [`NativeIdx`](crate::NativeIdx). Injected
/// into [`verify`]; the verifier validates `CallNative` against it without per-name logic.
///
/// Every native and every handle type has an **identity** ([`ContractId`](crate::ContractId): a qualified name and a
/// contract version). A module's imports (format v13) are bound to these identities before any instruction is
/// verified, so a module compiled against another catalog is refused even when the contracts at the same indices are
/// equal. `PartialEq`/`Eq` compare identities, contracts and handle types, so the VM's check that its registry equals
/// the verified one also refuses a host whose natives are other operations with the same signatures.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NativeRegistry {
    sigs: Vec<NativeSig>,
    /// The catalog's handle types (v6), indexed by handle-type id.
    handles: Vec<HandleTypeSig>,
    /// The declared capabilities of the catalog's opaque value types (format v13), indexed by value-type id. A value
    /// type has exactly these capabilities; nothing about a value can add one.
    value_types: Vec<crate::CapabilityBits>,
    /// The identity of every value type (format v13), by id.
    value_type_ids: Vec<crate::ContractId>,
    /// The fixed parameter types of every native (v6), when the catalog declares them. Without them the verifier cannot
    /// check a handle argument against its parameter, so it rejects every handle-bearing native argument (fail closed).
    params: Option<Vec<Vec<ValTy>>>,
    /// The parametric signatures (format v8), by native index (`None`: an ordinary native). A parametric native is
    /// called only with `CallNativeT`; an ordinary one only with `CallNative`.
    param_sigs: Vec<Option<ParamSig>>,
    /// The identity of every native (format v13), by index.
    ids: Vec<crate::ContractId>,
    /// The identity of every handle type (format v13), by id.
    handle_ids: Vec<crate::ContractId>,
}

/// The identity a native gets when a registry is built without names: `#<index>`, version 1. A module calling it
/// must import exactly that identity, like any other.
fn anonymous_native(idx: usize) -> crate::ContractId {
    crate::ContractId::new(format!("#{idx}"), 1)
}

/// The identity a handle type gets when a registry is built without names: `#handle<id>`, version 1.
fn anonymous_handle(id: usize) -> crate::ContractId {
    crate::ContractId::new(format!("#handle{id}"), 1)
}

impl NativeRegistry {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Builds a registry from an ordered list of signatures; index = `NativeIdx`.
    #[must_use]
    pub fn from_sigs(sigs: Vec<NativeSig>) -> Self {
        Self::from_parts(sigs, Vec::new())
    }

    /// Builds a registry from ordered native signatures and handle types (v6).
    /// Every native and handle type gets an anonymous identity (`#<index>`, `#handle<id>`); see
    /// [`with_identities`](NativeRegistry::with_identities).
    #[must_use]
    pub fn from_parts(sigs: Vec<NativeSig>, handles: Vec<HandleTypeSig>) -> Self {
        NativeRegistry {
            ids: (0..sigs.len()).map(anonymous_native).collect(),
            handle_ids: (0..handles.len()).map(anonymous_handle).collect(),
            sigs,
            handles,
            value_types: Vec::new(),
            value_type_ids: Vec::new(),
            params: None,
            param_sigs: Vec::new(),
        }
    }

    /// Declares the catalog's opaque value types (format v13): the capabilities of each (id order) and its identity.
    /// The catalog check of each verification refuses lists of different lengths, a repeated identity, a reserved
    /// capability bit, and a capability the VM does not implement for opaque values (only `Equatable` and `Printable`
    /// can be declared).
    #[must_use]
    pub fn with_value_types(
        mut self,
        caps: Vec<crate::CapabilityBits>,
        ids: Vec<crate::ContractId>,
    ) -> Self {
        self.value_types = caps;
        self.value_type_ids = ids;
        self
    }

    /// The identity of value type `id` (format v13).
    #[must_use]
    pub fn value_type_identity(&self, id: u16) -> Option<&crate::ContractId> {
        self.value_type_ids.get(usize::from(id))
    }

    /// The declared capabilities of value type `id`, if the catalog declares it.
    #[must_use]
    pub fn value_type_caps(&self, id: u16) -> Option<crate::CapabilityBits> {
        self.value_types.get(usize::from(id)).copied()
    }

    /// The declared capabilities of every value type, by id.
    #[must_use]
    pub fn value_type_caps_all(&self) -> &[crate::CapabilityBits] {
        &self.value_types
    }

    /// The number of value types the catalog declares.
    #[must_use]
    pub fn value_type_count(&self) -> usize {
        self.value_types.len()
    }

    /// Declares the identity of every native (index order) and of every handle type (id order). The catalog check of
    /// each verification refuses a registry whose identity lists do not have one entry per native and per handle type,
    /// or that repeat an identity.
    #[must_use]
    pub fn with_identities(
        mut self,
        natives: Vec<crate::ContractId>,
        handles: Vec<crate::ContractId>,
    ) -> Self {
        self.ids = natives;
        self.handle_ids = handles;
        self
    }

    /// The identity of native `idx` (format v13).
    #[must_use]
    pub fn identity(&self, idx: usize) -> Option<&crate::ContractId> {
        self.ids.get(idx)
    }

    /// The identity of handle type `id` (format v13).
    #[must_use]
    pub fn handle_identity(&self, id: u16) -> Option<&crate::ContractId> {
        self.handle_ids.get(usize::from(id))
    }

    /// Declares the fixed parameter types of every native (index = `NativeIdx`; a variadic native lists its required
    /// leading parameters only). Checked with the rest of the catalog before any module-dependent work.
    #[must_use]
    pub fn with_param_types(mut self, params: Vec<Vec<ValTy>>) -> Self {
        self.params = Some(params);
        self
    }

    /// Declares the parametric signatures (format v8), by native index.
    #[must_use]
    pub fn with_param_sigs(mut self, mut sigs: Vec<Option<ParamSig>>) -> Self {
        // Canonical form (registries are compared for identity): trailing ordinary natives are not listed.
        while matches!(sigs.last(), Some(None)) {
            sigs.pop();
        }
        self.param_sigs = sigs;
        self
    }

    /// The parametric signature of native `idx`, if it is a parametric native.
    #[must_use]
    pub fn param_sig(&self, idx: usize) -> Option<&ParamSig> {
        self.param_sigs.get(idx)?.as_ref()
    }

    /// The declared fixed parameter types of native `idx`, if the catalog declares parameter types.
    #[must_use]
    pub fn param_types(&self, idx: usize) -> Option<&[ValTy]> {
        self.params.as_ref()?.get(idx).map(Vec::as_slice)
    }

    /// The contract of handle type `id`, if the catalog declares it.
    #[must_use]
    pub fn handle_type(&self, id: u16) -> Option<&HandleTypeSig> {
        self.handles.get(usize::from(id))
    }

    /// The number of handle types the catalog declares.
    #[must_use]
    pub fn handle_type_count(&self) -> usize {
        self.handles.len()
    }

    /// Appends a native with an anonymous identity (`#<index>`), returning its index.
    pub fn push(&mut self, sig: NativeSig) -> usize {
        let id = anonymous_native(self.sigs.len());
        self.push_named(id, sig)
    }

    /// Appends a native with identity `id`, returning its index.
    pub fn push_named(&mut self, id: crate::ContractId, sig: NativeSig) -> usize {
        self.ids.push(id);
        self.sigs.push(sig);
        if let Some(params) = &mut self.params {
            // A catalog that declares parameter types declares them for every native: none for the new one.
            params.push(Vec::new());
        }
        self.sigs.len() - 1
    }

    /// Appends a generic native with the parametric signature `sig` (fixed arity = its parameter count), returning
    /// its index.
    ///
    /// # Panics
    /// If the signature has more parameters than an arity can state.
    pub fn push_generic(&mut self, sig: ParamSig) -> usize {
        let id = anonymous_native(self.sigs.len());
        self.push_generic_named(id, sig)
    }

    /// Like [`push_generic`](NativeRegistry::push_generic), with identity `id`.
    ///
    /// # Panics
    /// If the signature has more parameters than an arity can state.
    pub fn push_generic_named(&mut self, id: crate::ContractId, sig: ParamSig) -> usize {
        let n = u16::try_from(sig.params.len()).expect("a native has few parameters");
        let idx = self.push_named(
            id,
            NativeSig {
                arity: NativeArity::Fixed(n),
                // The result is the call site's declared type; this leaf is never used.
                ret: NativeRet::Val(ValTy::Unit),
                arg_caps: crate::CapabilityBits::empty(),
            },
        );
        self.param_sigs.resize(idx, None);
        self.param_sigs.push(Some(sig));
        idx
    }

    /// Declares the fixed parameter types of native `idx`; `false` (and no change) when the catalog has no such
    /// native. A catalog that declared no parameter types then declares none for every other native.
    pub fn set_param_types(&mut self, idx: usize, types: Vec<ValTy>) -> bool {
        if idx >= self.sigs.len() {
            return false;
        }
        let n = self.sigs.len();
        let params = self.params.get_or_insert_with(Vec::new);
        params.resize(n, Vec::new());
        params[idx] = types;
        true
    }

    /// Makes native `disposer` the disposer of handle type `id`; `false` (and no change) when the catalog has no
    /// such handle type. The catalog check of the next verification decides whether the native is a valid disposer.
    pub fn set_handle_disposer(&mut self, id: u16, disposer: u32) -> bool {
        match self.handles.get_mut(usize::from(id)) {
            Some(h) => {
                h.disposer = disposer;
                true
            }
            None => false,
        }
    }

    /// The handle types the catalog declares, by id.
    #[must_use]
    pub fn handle_types(&self) -> &[HandleTypeSig] {
        &self.handles
    }

    #[must_use]
    pub fn get(&self, idx: usize) -> Option<&NativeSig> {
        self.sigs.get(idx)
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.sigs.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.sigs.is_empty()
    }
}

// ---- Verifier errors --------------------------------------------------------------------

/// A controlled verification failure. Each variant names the function (`func`) and, where
/// applicable, the instruction (`pc`) it was found at. Verification never panics.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum VerifyError {
    /// A function has no instructions (cannot even start).
    EmptyFunctionCode { func: u32 },
    /// A `LoadConst` constant index is out of range.
    ConstIndexOutOfRange { func: u32, pc: u32 },
    /// A `Call` function index is out of range.
    FuncIndexOutOfRange { func: u32, pc: u32 },
    /// A `CallNative` native index is not in the registry.
    NativeIndexOutOfRange { func: u32, pc: u32 },
    /// The module's imports (format v13) are malformed (named by `what`): out of order, or a name empty or too long.
    ImportsMalformed { what: &'static str },
    /// The module imports a native index the registry does not have (a required operation is missing).
    NativeImportUnbound { index: u32 },
    /// The registry's native at `index` is not the operation the module was compiled against: another name or
    /// another contract version (format v13).
    NativeIdentityMismatch {
        index: u32,
        expected: crate::ContractId,
        found: crate::ContractId,
    },
    /// An instruction calls a native index the module does not import (format v13).
    NativeNotImported { func: u32, pc: u32, index: u32 },
    /// The module imports a handle type id the registry does not have.
    HandleImportUnbound { handle: u16 },
    /// The registry's handle type `handle` is not the type the module was compiled against (format v13).
    HandleIdentityMismatch {
        handle: u16,
        expected: crate::ContractId,
        found: crate::ContractId,
    },
    /// The module disposes, or an imported native names, a handle type the module does not import (format v13).
    HandleNotImported { handle: u16 },
    /// The module imports a value type id the registry does not have (format v13).
    ValueTypeImportUnbound { ty: u16 },
    /// The registry's value type `ty` is not the type the module was compiled against (format v13).
    ValueTypeIdentityMismatch {
        ty: u16,
        expected: crate::ContractId,
        found: crate::ContractId,
    },
    /// A type position of the module, or an imported native's contract, names a value type the module does not
    /// import (format v13).
    ValueTypeNotImported { ty: u16 },
    /// A register operand lies outside `[0, num_registers)`.
    RegisterOutOfFrame {
        func: u32,
        pc: u32,
        reg: u32,
        num_registers: u32,
    },
    /// A call's argument window `[base, base + argc)` overflows or exceeds the frame.
    ArgRangeOutOfFrame { func: u32, pc: u32 },
    /// A call's argument count does not match the callee's arity.
    ArityMismatch {
        func: u32,
        pc: u32,
        expected: u32,
        found: u32,
    },
    /// A jump target is out of range.
    JumpTargetOutOfRange { func: u32, pc: u32, target: u32 },
    /// A reachable, non-terminator instruction would fall through past the end of the code.
    InvalidFallthrough { func: u32, pc: u32 },
    /// A reachable instruction reads a register not initialized on every path reaching it.
    UseOfUninitializedRegister { func: u32, pc: u32, reg: u32 },
    /// v7: a reachable instruction reads a caller register that a call on some path reaching it invalidated: after a
    /// `Call` or `CallIndirect` with argument window base `b`, every register `>= b` is dead except the call's result
    /// register, until redefined (overlapping register windows).
    ReadAfterCallWindow { func: u32, pc: u32, reg: u32 },
    /// An operand has a statically known type incompatible with the instruction.
    TypeMismatch {
        func: u32,
        pc: u32,
        expected: &'static str,
        found: &'static str,
    },
    /// A verifier **resource budget** was exceeded (named by `what`) — a controlled rejection
    ///, distinct from decoder load limits and the VM's execution limits.
    ResourceLimitExceeded { what: &'static str },
    /// A function's declared parameter-signature length (v2) does not equal its `arity`. The two are
    /// independent fields in the format and must agree (ADR-0025).
    SignatureArityMismatch {
        func: u32,
        declared_params: u32,
        arity: u32,
    },
    /// A direct call passes an argument whose **statically known** type does not match the callee's
    /// declared parameter type (v2 signature). Types not statically known become a VM obligation
    /// instead; this variant is only the *provably wrong* case.
    CallArgTypeMismatch {
        func: u32,
        pc: u32,
        arg: u32,
        expected: &'static str,
        found: &'static str,
    },
    /// A `Return` yields a value whose **statically known** type does not match the function's
    /// declared return type (v2 signature). Includes returning a value from a `Unit` function.
    ReturnTypeMismatch {
        func: u32,
        pc: u32,
        expected: &'static str,
        found: &'static str,
    },
    /// A `Return` with no value (`src: None`) in a function whose declared return type is not `Unit`.
    MissingReturnValue { func: u32, pc: u32 },
    /// A composite-type instruction (v3) violated a bytecode contract: `what` names it (e.g. the operand
    /// is not a composite of the expected kind, a type-def/field/variant/payload index is out of range,
    /// a constructor arity differs from the definition, or a field/payload value's static type differs
    /// from the declared one). This is a **bytecode-level** check only — binding mutability (`let`/`var`)
    /// is a semantic-analysis concern and is **not** represented in the format, so the verifier never
    /// presumes it.
    CompositeContract {
        func: u32,
        pc: u32,
        what: &'static str,
    },
    /// The module's type-definition section is malformed (`what` names it): a composite field/payload
    /// references a type-def index out of range, or the type-def graph is **recursive** (direct or
    /// indirect) — recursive composite definitions are rejected in this batch.
    TypeDefMalformed { what: &'static str },
    /// The module **instance table** (format v4) is malformed (`what` names it): an instance base is out of
    /// range or the wrong kind, its argument count does not equal the base's type-parameter count, an
    /// `InstanceRef` is unresolved, or a construction/field type does not resolve to a frozen instance.
    InstanceMalformed { what: &'static str },

    // ---- v4 generics verification (A1.3) --------------------------------------------------
    /// A type definition or function declares more than `max_type_params_per_decl` type parameters (L1).
    TooManyTypeParams { what: &'static str },
    /// A type application's argument count does not equal its base's type-parameter count (L2), its base
    /// is out of range, or a `Param(k)` is out of its enclosing scope (`k ≥ n_params`). `what` names it.
    TypeArityMismatch { what: &'static str },
    /// The parameter-level growth analysis found a reachable strictly-positive-weight cycle: the type
    /// instantiation closure is unbounded. `what` names it.
    ExpandingInstantiation { what: &'static str },
    /// A type application's argument does not **entail** the base parameter's declared capability bounds
    /// (derived capabilities). `what` names the site (slot / signature / instance / call).
    BoundNotSatisfied { what: &'static str },
    /// A capability-gated op (`ValueEq`/`ValueCmp`/`CompositeEq`/a native argument) is applied to an operand
    /// whose type does not provide the required capability in the current scope. `what` names the op.
    CapabilityNotAvailable { what: &'static str },
    /// Operands that must have the **same** static type do not (exact operand-type equality, not merely
    /// matching capabilities), or a generic function body reads a register whose type is a conflicting
    /// control-flow join. `what` names the op.
    OperandTypeMismatch { what: &'static str },
    /// A function without type parameters carries a non-empty open-`TypeExpr` table (v4 function layout:
    /// `n_type_exprs = 0` for a non-generic function).
    OpenTableInNonGeneric { func: u32 },
    /// The frozen instance universe exceeded `max_distinct_instantiations` (L3, verify side).
    InstantiationBudget,
    /// The aggregate type-expression node count (serialized + generated) exceeded `max_type_expr_nodes` (L5).
    TypeExprBudget,
    /// The distinct concrete generic-function instantiations exceeded `max_function_instantiations` (L6).
    FunctionInstantiationBudget,
    /// The aggregate substitution/canonicalization/growth work exceeded `max_substitution_work` (L7).
    SubstitutionBudget,
    /// The aggregate capability-derivation work exceeded `max_capability_derivation_work` (L9).
    CapabilityBudget,
    /// The aggregate generic metadata (serialized + generated) exceeded `max_generic_metadata_bytes` (L10).
    MetadataBudget,
    /// A type application's nesting depth (serialized, generated, or symbolic) exceeded
    /// `max_instantiation_depth` (L4).
    InstantiationTooDeep,
    /// The [`VerifyLimits`] configuration itself is unsupported (named by `what`): e.g. an application
    /// depth limit above [`MAX_SUPPORTED_INSTANTIATION_DEPTH`](crate::MAX_SUPPORTED_INSTANTIATION_DEPTH).
    /// Reported before any verification work.
    UnsupportedLimit {
        what: &'static str,
        configured: u64,
        supported_max: u64,
    },

    // ---- v5 functions (A2) ----------------------------------------------------------------
    /// A function's kind and capture count are not a valid combination: a plain function declares
    /// capture slots (v5).
    MalformedFunctionKind { func: u32 },
    /// A closure body declares more capture slots than `max_captures_per_closure` (L14).
    TooManyCaptures { func: u32 },
    /// A function type declares more parameters than `max_function_type_params` (L15).
    TooManyFunctionTypeParams,
    /// A `Call` targets a closure body (a closure body runs only through a closure instance).
    DirectCallToClosureBody { func: u32, pc: u32 },
    /// A `MakeFunc` targets a closure body (only a plain function becomes a plain function value).
    MakeFuncOnClosureBody { func: u32, pc: u32 },
    /// A `MakeClosure` targets a plain function (only a closure body becomes a closure instance).
    MakeClosureOnPlain { func: u32, pc: u32 },
    /// A `GetCapture` outside a closure body, or naming a capture slot out of range.
    GetCaptureInvalid { func: u32, pc: u32 },
    /// A `CellNew` element type is not function-free (a cell may hold only a value that reaches no closure and no
    /// cell).
    CellNotFunctionFree { func: u32, pc: u32 },
    /// A cell capture slot's element type is not function-free.
    CellSlotNotFunctionFree { func: u32, slot: u32 },
    /// A cell (an internal reference) used anywhere but as a `CellGet`/`CellSet` cell, a `Move` source, a cell capture
    /// operand of `MakeClosure` or a cell capture read — or a register that merges a cell with a non-cell.
    CellMisuse { func: u32, pc: u32 },
    /// Format v9 open-upvalue contract: a register named by `UpvalOpen` (an *open-capable* register) with two element
    /// types, at or above a `Call`/`CallIndirect` argument-window base of the function, written with a value of another type
    /// than its element type, or an `UpvalClose` of a register that no `UpvalOpen` names.
    UpvalContract {
        func: u32,
        pc: u32,
        reg: u32,
        what: &'static str,
    },
    /// Hidden iteration state (the `IterInit` state window) read by any instruction other than `IterNext`, or an
    /// `IterNext` whose state window does not hold one iteration's state on every incoming path (format v8).
    IterStateMisuse { func: u32, pc: u32 },
    /// A typed native call does not match the native's parametric signature (format v8).
    NativeSignatureMismatch {
        func: u32,
        pc: u32,
        what: &'static str,
    },
    /// A collection or weak-reference instruction violated its operand contract (format v8; `what` names it).
    CollectionContract {
        func: u32,
        pc: u32,
        what: &'static str,
    },
    /// A closure instruction violated its operand contract (`what` names it).
    ClosureContract {
        func: u32,
        pc: u32,
        what: &'static str,
    },
    /// A cleanup entry does not have a cleanup signature (v6): a cleanup closure body must take no parameters and
    /// return `Unit` or the intrinsic `Result<Unit, Error>`; a disposal entry must name a catalog handle type held by
    /// its operand.
    CleanupEntryType {
        func: u32,
        pc: u32,
        what: &'static str,
    },
    /// A cleanup push would exceed `max_cleanup_depth` registered entries in one frame (v6).
    CleanupDepthExceeded { func: u32, pc: u32 },
    /// A `CleanupRun` with no registered entry in the frame (v6).
    CleanupUnderflow { func: u32, pc: u32 },
    /// A `Return` while the frame still holds registered cleanup entries (v6).
    CleanupPendingAtReturn { func: u32, pc: u32 },
    /// Two control-flow paths reach one instruction with different cleanup shapes (v6).
    CleanupShapeMismatch { func: u32, pc: u32 },
    /// An intrinsic prelude definition does not have its exact shape, or a marker occurs twice (v6).
    IntrinsicMalformed { what: &'static str },
    /// A handle, or a type containing one, appears where it could leave the registers of the active frames (v6).
    HandleConfinement { what: &'static str },
    /// A native's `Option`/`Result` return shape has no matching closed instance in the module (v6).
    NativeReturnUnresolved { func: u32, pc: u32 },
    /// The injected native catalog is inconsistent (v6): a return leaf that is module-relative or names an undeclared
    /// handle type, or a handle type whose disposer is absent or does not have the disposer contract. Checked before
    /// any module-dependent work.
    NativeCatalogMalformed { what: &'static str },
    /// The dataflow analysis produced no state for a reachable instruction. The verifier's own analysis guarantees one,
    /// so this is an internal inconsistency; the module is rejected rather than checked against a default state.
    IncompleteAnalysis { func: u32, pc: u32 },
}

/// The supported ceiling of [`VerifyLimits::max_cleanup_depth`] (v6): a larger configured value is
/// [`VerifyError::UnsupportedLimit`] before any module-dependent work, never clamped.
pub const MAX_SUPPORTED_CLEANUP_DEPTH: u32 = 4096;

/// The supported ceiling of [`VerifyLimits::max_fixpoint_work`] (equal to its default): a larger configured value is
/// [`VerifyError::UnsupportedLimit`] before any work that depends on the module.
pub const MAX_SUPPORTED_FIXPOINT_WORK: u64 = 1 << 26;

/// The supported ceiling of [`VerifyLimits::max_state_entries`] (equal to its default): a larger configured value is
/// [`VerifyError::UnsupportedLimit`] before any work that depends on the module.
pub const MAX_SUPPORTED_STATE_ENTRIES: u64 = 1 << 22;

/// The supported ceiling of [`VerifyLimits::max_total_instructions`] (equal to its default): a larger configured value
/// is [`VerifyError::UnsupportedLimit`] before any work that depends on the module.
pub const MAX_SUPPORTED_TOTAL_INSTRUCTIONS: u64 = 1 << 22;

/// The supported ceiling of [`VerifyLimits::max_distinct_instantiations`] (L3, equal to its default): a larger configured
/// value is [`VerifyError::UnsupportedLimit`] before any work that depends on the module.
pub const MAX_SUPPORTED_DISTINCT_INSTANTIATIONS: u32 = 4096;

/// The supported ceiling of [`VerifyLimits::max_type_expr_nodes`] (L5, equal to its default); a larger configured value is
/// [`VerifyError::UnsupportedLimit`] before any work that depends on the module.
pub const MAX_SUPPORTED_TYPE_EXPR_NODES: u64 = 65_536;

/// The supported ceiling of [`VerifyLimits::max_function_instantiations`] (L6, equal to its default); a larger configured
/// value is [`VerifyError::UnsupportedLimit`] before any work that depends on the module.
pub const MAX_SUPPORTED_FUNCTION_INSTANTIATIONS: u32 = 4096;

/// The supported ceiling of [`VerifyLimits::max_substitution_work`] (L7, equal to its default); a larger configured value
/// is [`VerifyError::UnsupportedLimit`] before any work that depends on the module.
pub const MAX_SUPPORTED_SUBSTITUTION_WORK: u64 = 1 << 20;

/// The supported ceiling of [`VerifyLimits::max_capability_derivation_work`] (L9, equal to its default); a larger
/// configured value is [`VerifyError::UnsupportedLimit`] before any work that depends on the module.
pub const MAX_SUPPORTED_CAPABILITY_DERIVATION_WORK: u64 = 1 << 20;

/// The supported ceiling of [`VerifyLimits::max_generic_metadata_bytes`] (L10, equal to its default); a larger configured
/// value is [`VerifyError::UnsupportedLimit`] before any work that depends on the module.
pub const MAX_SUPPORTED_GENERIC_METADATA_BYTES: u64 = 1 << 24;

/// Configurable **verifier admissibility budget**: bounds the work the structural and
/// dataflow analyses may do on a module **from any source** (including a directly-constructed one),
/// so analysis cannot be driven into unbounded work. The verifier is `O(code)` with an
/// aggregate `O(I·W)` fixpoint cost (not linear); this budget bounds `I` (total instructions) and the
/// fixpoint work. The memory the analysis holds grows with the fixpoint work it is allowed, so the budget limits
/// that memory only indirectly: it is not a fixed bound on the verifier's memory. Defaults are generous (they reject
/// no realistic M0 module); tighter homologation values are proposed for ratification, not hard-coded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifyLimits {
    /// Maximum total instructions across all functions. At most [`MAX_SUPPORTED_TOTAL_INSTRUCTIONS`] (the default);
    /// a larger value is [`VerifyError::UnsupportedLimit`].
    pub max_total_instructions: u64,
    /// Maximum dataflow work units across all functions: one per block visit, instruction transfer (in the fixpoint
    /// and the read/type pass), edge and worklist insertion, plus every register entry a state operation copies,
    /// shifts, materializes or compares, each charged before it is done, and one per parameter register a join meets
    /// with its declared type, charged after the join's counting walk (paid for in advance) and before the join
    /// replaces any state or allocates its result. At most [`MAX_SUPPORTED_FIXPOINT_WORK`] (the
    /// default); a larger value is [`VerifyError::UnsupportedLimit`].
    pub max_fixpoint_work: u64,
    /// Maximum dataflow state storage per function, in units of one register entry's size (16 bytes on 64-bit
    /// targets), by allocated capacity. Retained storage is counted cumulatively (never decremented while the function
    /// is verified): the function's block tables (per instruction a state slot, three flags and a worklist position)
    /// and the block entry states (the storage a block's working state holds when its exit state is first adopted,
    /// and every state a join stores, with exactly its entries). Temporaries are checked on top of it before they are
    /// allocated: a block's working state and the next insertion's allocation, and a join's materialized states and
    /// result. The states are released, and the count starts again, with the next function. An accounting of the
    /// verifier's states, not a limit on process memory. At most [`MAX_SUPPORTED_STATE_ENTRIES`] (the default); a
    /// larger value is [`VerifyError::UnsupportedLimit`].
    pub max_state_entries: u64,

    // ---- v4 generics verify-time budgets (A1.3; ratified initial Alpha defaults) ----------------
    // Each is a controlled, charge-before-work aggregate. The decoder enforces the decode side of
    // L1/L3/L4/L5/L10; the verifier re-checks everything (it trusts no source) plus the generated side.
    /// **L1** — maximum type parameters per definition/function (default 16; at most
    /// [`MAX_SUPPORTED_TYPE_PARAMS_PER_DECL`](crate::MAX_SUPPORTED_TYPE_PARAMS_PER_DECL), otherwise
    /// [`VerifyError::UnsupportedLimit`] before any module-dependent work).
    pub max_type_params_per_decl: u32,
    /// **L3** — maximum distinct concrete instances of generic definitions in the frozen universe
    /// (serialized + closure-built). The trivial instance `App(d, [])` of a non-generic definition does not
    /// count; there is at most one per non-generic definition.
    pub max_distinct_instantiations: u32,
    /// **L4** — maximum `App` nesting depth of any type application (serialized, generated, symbolic).
    /// At most [`MAX_SUPPORTED_INSTANTIATION_DEPTH`](crate::MAX_SUPPORTED_INSTANTIATION_DEPTH); a larger
    /// value is [`VerifyError::UnsupportedLimit`].
    pub max_instantiation_depth: u32,
    /// **L5** — maximum aggregate type-expression node count (serialized + generated canonical nodes).
    pub max_type_expr_nodes: u64,
    /// **L6** — maximum distinct concrete `(FuncIdx, canonical args)` instantiations of generic functions.
    pub max_function_instantiations: u32,
    /// **L7** — maximum aggregate substitution + canonicalization + growth-analysis + closure work.
    pub max_substitution_work: u64,
    /// **L9** — maximum aggregate capability-derivation steps (memoized and bounded).
    pub max_capability_derivation_work: u64,
    /// **L10** — maximum aggregate generic-metadata bytes (serialized + generated).
    pub max_generic_metadata_bytes: u64,

    // ---- v5 functions (A2) ----------------------------------------------------------------
    /// **L14** — maximum capture slots per closure body (default 256; at most
    /// [`MAX_SUPPORTED_CAPTURES_PER_CLOSURE`](crate::MAX_SUPPORTED_CAPTURES_PER_CLOSURE), otherwise
    /// [`VerifyError::UnsupportedLimit`]).
    pub max_captures_per_closure: u16,
    /// **L15** — maximum parameters of one function type (default 255; at most
    /// [`MAX_SUPPORTED_FUNCTION_TYPE_PARAMS`](crate::MAX_SUPPORTED_FUNCTION_TYPE_PARAMS), otherwise
    /// [`VerifyError::UnsupportedLimit`]).
    pub max_function_type_params: u16,
    /// Registered cleanup entries one frame may hold at any instruction (v6; static, per function). `0` rejects every
    /// cleanup push. Supported ceiling [`MAX_SUPPORTED_CLEANUP_DEPTH`].
    pub max_cleanup_depth: u32,
}

impl Default for VerifyLimits {
    fn default() -> Self {
        // Provisional (initial proposal; awaiting final ratification). `max_fixpoint_work` counts dataflow work
        // (visits, transfers, edges, and the register entries each state operation touches);
        // `max_state_entries` bounds the dataflow state storage of one function (block tables and block entry states,
        // cumulatively, plus the temporaries in progress, by allocated capacity), in units of one register entry's size.
        VerifyLimits {
            max_total_instructions: MAX_SUPPORTED_TOTAL_INSTRUCTIONS, // 4,194,304
            max_fixpoint_work: MAX_SUPPORTED_FIXPOINT_WORK,           // 67,108,864 work units
            max_state_entries: MAX_SUPPORTED_STATE_ENTRIES, // 4,194,304 register entries per function
            // v4 generics — ratified initial Alpha defaults, matching the decoder and sema.
            max_type_params_per_decl: 16, // L1
            max_distinct_instantiations: MAX_SUPPORTED_DISTINCT_INSTANTIATIONS, // L3
            max_instantiation_depth: 32,  // L4
            max_type_expr_nodes: MAX_SUPPORTED_TYPE_EXPR_NODES, // L5
            max_function_instantiations: MAX_SUPPORTED_FUNCTION_INSTANTIATIONS, // L6
            max_substitution_work: MAX_SUPPORTED_SUBSTITUTION_WORK, // L7
            max_capability_derivation_work: MAX_SUPPORTED_CAPABILITY_DERIVATION_WORK, // L9
            max_generic_metadata_bytes: MAX_SUPPORTED_GENERIC_METADATA_BYTES, // L10
            max_captures_per_closure: crate::DEFAULT_CAPTURES_PER_CLOSURE, // L14
            max_function_type_params: crate::DEFAULT_FUNCTION_TYPE_PARAMS, // L15
            max_cleanup_depth: 256,       // v6, cleanup entries registered per frame
        }
    }
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use VerifyError as E;
        match self {
            E::EmptyFunctionCode { func } => write!(f, "function {func} has no instructions"),
            E::ConstIndexOutOfRange { func, pc } => {
                write!(f, "function {func} instr {pc}: constant index out of range")
            }
            E::FuncIndexOutOfRange { func, pc } => {
                write!(f, "function {func} instr {pc}: function index out of range")
            }
            E::NativeIndexOutOfRange { func, pc } => {
                write!(f, "function {func} instr {pc}: native index out of range")
            }
            E::ImportsMalformed { what } => write!(f, "malformed imports: {what}"),
            E::NativeImportUnbound { index } => write!(
                f,
                "the module imports native {index}, which the host's catalog does not have"
            ),
            E::NativeIdentityMismatch {
                index,
                expected,
                found,
            } => write!(
                f,
                "native {index}: the module expects `{expected}` but the host's catalog has `{found}`"
            ),
            E::NativeNotImported { func, pc, index } => write!(
                f,
                "function {func} instr {pc}: native {index} is called but not imported"
            ),
            E::HandleImportUnbound { handle } => write!(
                f,
                "the module imports handle type {handle}, which the host's catalog does not have"
            ),
            E::HandleIdentityMismatch {
                handle,
                expected,
                found,
            } => write!(
                f,
                "handle type {handle}: the module expects `{expected}` but the host's catalog has `{found}`"
            ),
            E::HandleNotImported { handle } => {
                write!(f, "handle type {handle} is used but not imported")
            }
            E::ValueTypeImportUnbound { ty } => write!(
                f,
                "the module imports value type {ty}, which the host's catalog does not have"
            ),
            E::ValueTypeIdentityMismatch {
                ty,
                expected,
                found,
            } => write!(
                f,
                "value type {ty}: the module expects `{expected}` but the host's catalog has `{found}`"
            ),
            E::ValueTypeNotImported { ty } => {
                write!(f, "value type {ty} is used but not imported")
            }
            E::RegisterOutOfFrame {
                func,
                pc,
                reg,
                num_registers,
            } => write!(
                f,
                "function {func} instr {pc}: register r{reg} outside frame of {num_registers}"
            ),
            E::ArgRangeOutOfFrame { func, pc } => write!(
                f,
                "function {func} instr {pc}: call argument range outside the frame"
            ),
            E::ArityMismatch {
                func,
                pc,
                expected,
                found,
            } => write!(
                f,
                "function {func} instr {pc}: arity mismatch (expected {expected}, found {found})"
            ),
            E::JumpTargetOutOfRange { func, pc, target } => write!(
                f,
                "function {func} instr {pc}: jump target {target} out of range"
            ),
            E::InvalidFallthrough { func, pc } => write!(
                f,
                "function {func} instr {pc}: reachable path falls through past the code"
            ),
            E::UseOfUninitializedRegister { func, pc, reg } => write!(
                f,
                "function {func} instr {pc}: read of uninitialized register r{reg}"
            ),
            E::ReadAfterCallWindow { func, pc, reg } => write!(
                f,
                "function {func} instr {pc}: read of register r{reg}, invalidated by a call's argument window"
            ),
            E::TypeMismatch {
                func,
                pc,
                expected,
                found,
            } => write!(
                f,
                "function {func} instr {pc}: type mismatch (expected {expected}, found {found})"
            ),
            E::ResourceLimitExceeded { what } => {
                write!(f, "verifier resource budget exceeded: {what}")
            }
            E::SignatureArityMismatch {
                func,
                declared_params,
                arity,
            } => write!(
                f,
                "function {func}: signature declares {declared_params} parameters but arity is {arity}"
            ),
            E::CallArgTypeMismatch {
                func,
                pc,
                arg,
                expected,
                found,
            } => write!(
                f,
                "function {func} instr {pc}: call argument {arg} type mismatch (expected {expected}, found {found})"
            ),
            E::ReturnTypeMismatch {
                func,
                pc,
                expected,
                found,
            } => write!(
                f,
                "function {func} instr {pc}: return type mismatch (expected {expected}, found {found})"
            ),
            E::MissingReturnValue { func, pc } => write!(
                f,
                "function {func} instr {pc}: missing return value for a non-Unit function"
            ),
            E::CompositeContract { func, pc, what } => {
                write!(f, "function {func} instr {pc}: composite contract violated ({what})")
            }
            E::TypeDefMalformed { what } => {
                write!(f, "malformed type-definition section ({what})")
            }
            E::InstanceMalformed { what } => {
                write!(f, "malformed instance table ({what})")
            }
            E::TooManyTypeParams { what } => {
                write!(f, "too many type parameters ({what}; L1)")
            }
            E::TypeArityMismatch { what } => {
                write!(f, "type-application arity/scope error ({what})")
            }
            E::ExpandingInstantiation { what } => {
                write!(f, "expanding (unbounded) type instantiation ({what})")
            }
            E::BoundNotSatisfied { what } => write!(f, "type bound not satisfied ({what})"),
            E::CapabilityNotAvailable { what } => {
                write!(f, "required capability not available ({what})")
            }
            E::OperandTypeMismatch { what } => {
                write!(f, "operands are not the same type ({what})")
            }
            E::OpenTableInNonGeneric { func } => {
                write!(f, "function {func}: open type-expression table in a non-generic function")
            }
            E::InstantiationBudget => write!(f, "distinct-instantiation budget exceeded (L3)"),
            E::UnsupportedLimit {
                what,
                configured,
                supported_max,
            } => write!(
                f,
                "unsupported verifier limit configuration: {what} = {configured} (supported maximum {supported_max})"
            ),
            E::TypeExprBudget => write!(f, "type-expression node budget exceeded (L5)"),
            E::FunctionInstantiationBudget => {
                write!(f, "function-instantiation budget exceeded (L6)")
            }
            E::SubstitutionBudget => {
                write!(f, "substitution/canonicalization work budget exceeded (L7)")
            }
            E::CapabilityBudget => write!(f, "capability-derivation work budget exceeded (L9)"),
            E::MetadataBudget => write!(f, "generic metadata byte budget exceeded (L10)"),
            E::InstantiationTooDeep => write!(f, "type application nesting too deep (L4)"),
            E::MalformedFunctionKind { func } => write!(
                f,
                "function {func}: invalid function kind / capture count (a plain function has captures)"
            ),
            E::TooManyCaptures { func } => {
                write!(f, "function {func}: too many capture slots (L14)")
            }
            E::TooManyFunctionTypeParams => {
                write!(f, "function type has too many parameters (L15)")
            }
            E::DirectCallToClosureBody { func, pc } => write!(
                f,
                "function {func} instr {pc}: direct call to a closure body"
            ),
            E::MakeFuncOnClosureBody { func, pc } => write!(
                f,
                "function {func} instr {pc}: plain function value of a closure body"
            ),
            E::MakeClosureOnPlain { func, pc } => write!(
                f,
                "function {func} instr {pc}: closure instance of a plain function"
            ),
            E::GetCaptureInvalid { func, pc } => write!(
                f,
                "function {func} instr {pc}: capture read outside a closure body or out of range"
            ),
            E::CellNotFunctionFree { func, pc } => write!(
                f,
                "function {func} instr {pc}: cell element type is not function-free"
            ),
            E::CellSlotNotFunctionFree { func, slot } => write!(
                f,
                "function {func} capture slot {slot}: cell element type is not function-free"
            ),
            E::CellMisuse { func, pc } => write!(
                f,
                "function {func} instr {pc}: a cell is used where only a value is allowed"
            ),
            E::UpvalContract {
                func,
                pc,
                reg,
                what,
            } => write!(
                f,
                "function {func} instr {pc}: open-capable register r{reg}: {what}"
            ),
            E::IterStateMisuse { func, pc } => write!(
                f,
                "function {func} instr {pc}: hidden iteration state is used outside its IterNext"
            ),
            E::NativeSignatureMismatch { func, pc, what } => {
                write!(f, "function {func} instr {pc}: native signature mismatch: {what}")
            }
            E::CollectionContract { func, pc, what } => {
                write!(f, "function {func} instr {pc}: collection contract: {what}")
            }
            E::ClosureContract { func, pc, what } => {
                write!(f, "function {func} instr {pc}: closure contract violated ({what})")
            }
            E::CleanupEntryType { func, pc, what } => {
                write!(f, "function {func} instr {pc}: invalid cleanup entry ({what})")
            }
            E::CleanupDepthExceeded { func, pc } => write!(
                f,
                "function {func} instr {pc}: cleanup depth limit exceeded"
            ),
            E::CleanupUnderflow { func, pc } => write!(
                f,
                "function {func} instr {pc}: cleanup run with no registered entry"
            ),
            E::CleanupPendingAtReturn { func, pc } => write!(
                f,
                "function {func} instr {pc}: return with registered cleanup entries"
            ),
            E::CleanupShapeMismatch { func, pc } => write!(
                f,
                "function {func} instr {pc}: paths reach this instruction with different cleanup shapes"
            ),
            E::IntrinsicMalformed { what } => write!(f, "malformed intrinsic definition: {what}"),
            E::HandleConfinement { what } => write!(f, "handle confinement violated: {what}"),
            E::NativeReturnUnresolved { func, pc } => write!(
                f,
                "function {func} instr {pc}: native return type has no closed instance in the module"
            ),
            E::NativeCatalogMalformed { what } => write!(f, "malformed native catalog: {what}"),
            E::IncompleteAnalysis { func, pc } => write!(
                f,
                "function {func} instr {pc}: the dataflow analysis computed no state for this reachable instruction"
            ),
        }
    }
}

impl std::error::Error for VerifyError {}

// ---- VM obligations (not errors): checks the v1 format cannot settle statically ----------

/// A check the verifier could **not** establish statically and that the VM **must**
/// perform at runtime. Recorded explicitly so no gap is left to silent assumption; it is never a
/// reason to interpret a value unsafely (definite initialization is still guaranteed).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VmObligation {
    /// A typed instruction (or a return) reads a register whose type is not statically known — under
    /// v2 (ADR-0025) this is a **join of two different concrete types**, not a parameter or call
    /// result (those are now typed from the signatures). The VM must check the runtime type.
    DynamicTypeCheck {
        func: u32,
        pc: u32,
        reg: u32,
        expected: ValTy,
    },
    /// A call has at least one argument whose type is not statically known, **or** it is a native
    /// call whose parameter types the registry does not pin down (e.g. variadic `print`, BC-05). The
    /// VM must check each argument in `[base, base + argc)` against the callee's/native's runtime
    /// contract before the call. One aggregate obligation per call (BC-04 bulk accounting).
    CallArgumentTypes {
        func: u32,
        pc: u32,
        base: u32,
        argc: u16,
    },
    /// **Reserved, no longer emitted under v2.** A call result type is now statically known from the
    /// callee's (or native's) declared return type, so no runtime obligation is recorded for it. Kept
    /// as a contract variant for stability; a future format change could reintroduce its use.
    CallReturnType { func: u32, pc: u32 },
}

// ---- Verification witness ---------------------------------------------------------------

/// The concrete signature (parameter types, return type) of each function, indexed by function: `Some` for a
/// non-generic function (resolved in the frozen universe), `None` for a generic one.
type ClosedSignatures = Vec<Option<(Vec<ValTy>, ValTy)>>;

/// The resolved parameter and return types of every frozen function-type entry, indexed by closed id
/// (`None` for an instance entry).
type FuncTypes = Vec<Option<(Vec<ValTy>, ValTy)>>;

/// What a successful verification hands to the witness: the frozen universe, the non-generic functions'
/// concrete signatures and signature identities, and the resolved function types.
type VerifiedParts = (
    Vec<ClosedEntry>,
    ClosedSignatures,
    Vec<Option<u32>>,
    FuncTypes,
    InstSigs,
    Vec<Option<ValTy>>,
);

/// Positive per-instruction verifier evidence (experimental): two flat bitsets, one bit per instruction each. `bits`
/// marks a proved call/return boundary; `scalar_moves` marks a `Move` proved to read a concrete inline scalar. They are
/// kept apart so that the boundary query, run on every indirect call, stays a single bit test.
#[derive(Default, Debug)]
struct InstructionEvidence {
    /// Bit index of each function's first instruction (prefix sums of the code lengths), plus the total at the end:
    /// function `f`'s bits are `starts[f]..starts[f + 1]`.
    starts: Vec<u64>,
    /// One bit per instruction of the module: a proved call/return boundary.
    bits: Vec<u64>,
    /// One bit per instruction of the module: a proved concrete-scalar `Move`. A separate bitset, so the boundary
    /// query (run on every indirect call) stays one bit test and never inspects the instruction.
    scalar_moves: Vec<u64>,
}

impl InstructionEvidence {
    /// Allocates the bitset for `module` (all bits clear): charges one work unit per 64-bit word and per function to
    /// the module-wide counter, then reserves both vectors exactly; a refusal or allocation failure is the controlled
    /// resource error.
    fn allocate(
        &mut self,
        module: &BytecodeModule,
        work: &mut u64,
        limits: &VerifyLimits,
    ) -> Result<(), VerifyError> {
        let total: u64 = module.functions.iter().map(|f| f.code.len() as u64).sum();
        let words = total.div_ceil(64);
        // Two bitsets (boundary, scalar Move) of `words` words each, plus one start per function.
        *work = work.saturating_add(
            words
                .saturating_mul(2)
                .saturating_add(module.functions.len() as u64),
        );
        if *work > limits.max_fixpoint_work {
            return Err(VerifyError::ResourceLimitExceeded {
                what: "boundary evidence work",
            });
        }
        let oom = |_| VerifyError::ResourceLimitExceeded {
            what: "boundary evidence allocation",
        };
        let words = usize::try_from(words).map_err(|_| VerifyError::ResourceLimitExceeded {
            what: "boundary evidence allocation",
        })?;
        self.starts
            .try_reserve_exact(module.functions.len() + 1)
            .map_err(oom)?;
        self.bits.try_reserve_exact(words).map_err(oom)?;
        self.scalar_moves.try_reserve_exact(words).map_err(oom)?;
        let mut at = 0u64;
        for f in &module.functions {
            self.starts.push(at);
            at += f.code.len() as u64;
        }
        self.starts.push(at);
        self.bits.resize(words, 0);
        self.scalar_moves.resize(words, 0);
        Ok(())
    }

    fn set_boundary(&mut self, func: u32, pc: usize) {
        let bit = self.starts[func as usize] + pc as u64;
        self.bits[(bit / 64) as usize] |= 1u64 << (bit % 64);
    }

    fn set_scalar_move(&mut self, func: u32, pc: usize) {
        let bit = self.starts[func as usize] + pc as u64;
        self.scalar_moves[(bit / 64) as usize] |= 1u64 << (bit % 64);
    }

    /// The boundary bit; `false` for any coordinate outside the module (unknown function, or a pc past its code).
    #[inline]
    fn get(&self, func: u32, pc: u32) -> bool {
        Self::bit(&self.starts, &self.bits, func, pc)
    }

    /// The scalar-`Move` bit; `false` outside the module.
    #[inline]
    fn get_scalar_move(&self, func: u32, pc: u32) -> bool {
        Self::bit(&self.starts, &self.scalar_moves, func, pc)
    }

    #[inline]
    fn bit(starts: &[u64], bits: &[u64], func: u32, pc: u32) -> bool {
        let (Some(&start), Some(&end)) = (starts.get(func as usize), starts.get(func as usize + 1))
        else {
            return false;
        };
        let bit = start + u64::from(pc);
        if bit >= end {
            return false;
        }
        bits.get((bit / 64) as usize)
            .is_some_and(|w| w >> (bit % 64) & 1 == 1)
    }

    fn bytes(&self) -> usize {
        (self.starts.capacity() + self.bits.capacity() + self.scalar_moves.capacity()) * 8
    }
}

/// Proof that a module passed verification **against a specific native registry**.
///
/// It borrows **both** the module and the registry **immutably** for `'a`, so neither can be mutated
/// or replaced while the witness exists — verification cannot be silently invalidated by a later
/// change to either. Its fields are private and there is no public constructor, so a
/// witness can only be produced by [`verify`]; it cannot be forged, and its obligations cannot be
/// removed or altered by a consumer (they are exposed only as a shared slice).
///
/// The VM must (a) require a `Verified` to execute, (b) execute against a registry **equal** to
/// [`Verified::natives`] (compare with `==`), and (c) discharge every [`Verified::obligations`]
/// entry. An undischarged obligation is **not** a guarantee of safe execution (see the execution-boundary contract).
///
/// A witness cannot be forged — its fields are private, so this does not compile:
/// ```compile_fail
/// use pura_bytecode::Verified;
/// let _ = Verified {
///     module: todo!(),
///     natives: todo!(),
///     obligations: Vec::new(),
///     frozen: Vec::new(),
///     signatures: Vec::new(),
///     sig_ids: Vec::new(),
///     func_types: Vec::new(),
///     inst_sigs: Default::default(),
/// };
/// ```
///
/// The module cannot be mutated while a witness borrows it, so this does not compile either:
/// ```compile_fail
/// use pura_bytecode::{verify, BytecodeModule, NativeRegistry};
/// let mut m = BytecodeModule::new();
/// let reg = NativeRegistry::new();
/// let v = verify(&m, &reg).unwrap();
/// m.functions.clear(); // cannot mutate: still borrowed by the witness
/// let _ = v.module();
/// ```
#[derive(Debug)]
pub struct Verified<'a> {
    module: &'a BytecodeModule,
    natives: &'a NativeRegistry,
    obligations: Vec<VmObligation>,
    /// The verified **frozen canonical universe**: the module's serialized closed table (same ids) followed by
    /// the entries the closure generated. Built once by verification, owned by the witness, and never mutated
    /// afterwards; the witness borrows the module immutably, so this universe always belongs to exactly the
    /// module it was computed for.
    frozen: Vec<ClosedEntry>,
    /// The concrete signature (parameter types, return type) of every non-generic function, resolved once by
    /// verification in the frozen universe above (`None` for a generic function, whose signature depends on
    /// each call's type arguments). Immutable, like the universe it was resolved in.
    signatures: ClosedSignatures,
    /// The signature identity `Sig(f, ∅)` (a frozen function-type id) of every non-generic function whose identity
    /// execution can require — a `MakeFunc` target or a function whose body uses `LoadSelf` — and `None` for every
    /// other function (including every generic one).
    sig_ids: Vec<Option<u32>>,
    /// The resolved parameter and return types of every frozen function-type entry.
    func_types: FuncTypes,
    /// The signature identity `Sig(g, σ)` of every executable instance of a **generic** function whose identity
    /// execution can require (a `MakeFunc`/`MakeClosure` target, or a body using `LoadSelf`), keyed by the function
    /// and its canonical closed type arguments. Computed by verification; execution only looks it up.
    inst_sigs: InstSigs,
    /// The return type of every native of the registry resolved against this module (v6; `None` when unresolved —
    /// such a native is never called by a verified module).
    native_rets: Vec<Option<ValTy>>,
    /// Positive boundary evidence (experimental): one flat bitset over every instruction of the
    /// module, function `f`'s instruction `pc` at bit `starts[f] + pc`. A set bit means verification **proved** the type
    /// comparisons of that call or return boundary (see [`Verified::boundary_proven`]). Allocated once, exactly, during
    /// the successful verification of this exact module and never mutated; absent or out-of-range coordinates read as
    /// "not proven".
    instruction_evidence: InstructionEvidence,
}

impl<'a> Verified<'a> {
    /// The return type of native `idx` resolved against this module (v6), or `None` when the module never calls it
    /// with a resolvable contract.
    #[must_use]
    pub fn native_ret(&self, idx: usize) -> Option<ValTy> {
        self.native_rets.get(idx).copied().flatten()
    }

    /// The verified module (shared, immutable).
    #[must_use]
    pub fn module(&self) -> &'a BytecodeModule {
        self.module
    }

    /// The native registry this module was verified against. The VM must execute against a registry
    /// equal to this one (`==`), so the native contracts at execution match those at verification.
    #[must_use]
    pub fn natives(&self) -> &'a NativeRegistry {
        self.natives
    }

    /// The runtime checks the VM must still perform (empty does **not** mean "no runtime checks" —
    /// it means none were *newly* required beyond the instruction contracts). Exposed as a shared
    /// slice: a consumer cannot remove or tamper with them.
    #[must_use]
    pub fn obligations(&self) -> &[VmObligation] {
        &self.obligations
    }

    /// How many canonical closed entries the verifier's frozen universe holds **beyond** the module's
    /// serialized closed table (entries generated by the closure).
    #[must_use]
    pub fn generated_instances(&self) -> usize {
        self.frozen.len().saturating_sub(self.module.closed.len())
    }

    /// The verified frozen canonical universe, indexed by closed id: the serialized table (ids preserved)
    /// followed by the closure-generated entries. Read-only — there is no way to add an entry to it, so
    /// execution can only look identities up.
    #[must_use]
    pub fn frozen_instances(&self) -> &[ClosedEntry] {
        &self.frozen
    }

    /// The signature identity `Sig(f, ∅)` of non-generic function `func`: the frozen function-type id of its
    /// parameter and return types. Present only when execution can require it (`func` is a `MakeFunc` target or
    /// uses `LoadSelf`); `None` otherwise, for a generic function, or for an index out of range.
    #[must_use]
    pub fn sig_id(&self, func: FuncIdx) -> Option<u32> {
        *self.sig_ids.get(func.0 as usize)?
    }

    /// The signature identity `Sig(g, σ)` of the executable instance of **generic** function `func` under the
    /// canonical closed type arguments `targs`: the frozen function-type id verification interned for it. Present
    /// for every instance execution can make a value of (a `MakeFunc`/`MakeClosure` target) or whose body uses
    /// `LoadSelf`; `None` otherwise (a non-generic function uses [`Verified::sig_id`]). Lookup only: the cost is
    /// hashing at most L1 arguments.
    #[must_use]
    pub fn instance_sig(&self, func: FuncIdx, targs: &[ClosedArg]) -> Option<u32> {
        self.inst_sigs.get(&func.0)?.get(targs).copied()
    }

    /// The resolved parameter and return types of the frozen function type `id`, or `None` when `id` is not a
    /// function-type entry.
    #[must_use]
    pub fn func_type(&self, id: u32) -> Option<(&[ValTy], ValTy)> {
        self.func_types
            .get(id as usize)?
            .as_ref()
            .map(|(ps, r)| (ps.as_slice(), *r))
    }

    /// Whether verification produced **positive evidence** that the type comparisons of the call or return boundary
    /// at instruction `pc` of function `func` hold on every execution (experimental). `true` only for a direct `Call`
    /// (no type arguments) of a non-generic function from a non-generic function whose every argument's static type is
    /// exactly the callee's closed parameter type; a `CallIndirect` whose every argument's static type is exactly the
    /// corresponding parameter type of the callee register's static function type (the executor still checks the
    /// callee value's callability, kind and signature identity); or a `Return` of a non-generic function whose returned
    /// value's static type is exactly its closed return type. `false` for every other boundary and for any out-of-range
    /// coordinate: an executor must then perform the runtime comparison. For a direct call or a return it covers the
    /// type comparison only, never initialization, arity, admission, charging or cleanup checks; for a `CallIndirect`
    /// verification has also proven the arguments initialized and the arity against the static function type.
    ///
    /// Experimental, not part of the stable API.
    #[doc(hidden)]
    #[must_use]
    #[inline]
    pub fn boundary_proven(&self, func: u32, pc: u32) -> bool {
        self.instruction_evidence.get(func, pc)
    }

    /// Whether a runtime type identity `found` conforms to the expected closed type `expected`: equal, or a collection
    /// or weak value's kind against a closed collection type of that constructor (its element types are proven by
    /// verification and never re-scanned at a boundary).
    #[must_use]
    pub fn conforms(&self, found: ValTy, expected: ValTy) -> bool {
        match (found, expected) {
            (ValTy::CollKind(k), ValTy::Coll(id)) => {
                matches!(self.frozen.get(id as usize), Some(ClosedEntry::Coll(c)) if c.ctor == k)
            }
            _ => found == expected,
        }
    }

    /// Whether the verifier proved that this reachable Move reads a concrete inline scalar type. This is evidence for
    /// the VM's internal reference-register set only; it does not change bytecode semantics or a boundary check.
    #[doc(hidden)]
    #[must_use]
    #[inline]
    pub fn scalar_move_proven(&self, func: u32, pc: u32) -> bool {
        self.instruction_evidence.get_scalar_move(func, pc)
    }

    /// The bytes retained by the boundary evidence (for measurement). Experimental.
    #[doc(hidden)]
    #[must_use]
    pub fn boundary_evidence_bytes(&self) -> usize {
        self.instruction_evidence.bytes()
    }

    /// The verified concrete signature of non-generic function `func`: its parameter types and return type,
    /// resolved once during verification in the frozen universe. `None` for a generic function or an index
    /// out of range. An executor checks call and return boundaries against it instead of re-resolving the
    /// closed signature types on every call.
    #[must_use]
    pub fn closed_signature(&self, func: FuncIdx) -> Option<(&[ValTy], ValTy)> {
        self.signatures
            .get(func.0 as usize)?
            .as_ref()
            .map(|(ps, r)| (ps.as_slice(), *r))
    }

    /// A lookup-only resolver over [`Verified::frozen_instances`] — the single closed-type resolution an
    /// executor must use for this module (resolving against the serialized table alone would miss the
    /// closure-generated instances).
    #[must_use]
    pub fn type_resolver(&self) -> TypeResolver {
        TypeResolver::from_instances(&self.frozen)
    }

    /// Fallible form of [`Verified::type_resolver`] (see [`TypeResolver::try_from_instances`]).
    pub fn try_type_resolver(&self) -> Result<TypeResolver, ResolverBuildError> {
        TypeResolver::try_from_instances(&self.frozen)
    }

    /// The constructor of frozen closed type `id` when it is a collection or weak type (format v8), else `None`.
    #[must_use]
    pub fn coll_ctor(&self, id: u32) -> Option<crate::CollCtor> {
        match self.frozen.get(id as usize)? {
            ClosedEntry::Coll(c) => Some(c.ctor),
            ClosedEntry::Instance(_) | ClosedEntry::Func(_) => None,
        }
    }
}

// ---- Abstract state ---------------------------------------------------------------------

/// The abstract type of an initialized register. Two-point lattice: a known `Ty(_)` ⊐ `Unknown`
/// (initialized but with a type the format does not pin down — a join of two different types). "Not yet
/// reached in the fixpoint" is represented outside `AbsTy` (by a `None` frame — see [`FrameMap`]), so
/// there is no `Top` variant to leak into a read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum AbsTy {
    Ty(VTy),
    Unknown,
    /// A cell (an internal reference) holding values of the element type.
    Cell(VTy),
    /// A register that merges a cell with anything else (another cell type, a value, an unknown value): poisoned —
    /// every read of it is rejected (`CellMisuse`).
    CellConflict,
    /// A register that merges a handle-bearing value (a handle or an acquisition wrapper) with a value of another type
    /// (v6): poisoned — every read of it is rejected (`HandleConfinement`). It keeps the handle's provenance through
    /// joins, so `Unknown` never stands for a value that may be handle-bearing.
    HandleConflict,
    /// Hidden iteration state (format v8): slot `slot` (0 the collection, 1 the position, 2 the generation snapshot)
    /// of an `IterInit` state window over a collection of type `coll` in `mode`. Only `IterNext` may read it.
    Iter {
        coll: VTy,
        mode: crate::IterMode,
        slot: u8,
    },
}

/// The meet of two abstract register types. `bearing` tells whether a known type is handle-bearing. Equal types meet
/// to themselves; a cell involved gives `CellConflict` (it takes precedence); a `HandleConflict` involved, or two
/// different types (or `Unknown` and a type) of which one is handle-bearing, give `HandleConflict`; any other mix of
/// different types gives `Unknown`. The operation is commutative, associative and idempotent.
fn absty_meet(a: AbsTy, b: AbsTy, bearing: &dyn Fn(VTy) -> bool) -> AbsTy {
    let hb = |t: AbsTy| matches!(t, AbsTy::Ty(v) if bearing(v));
    match (a, b) {
        (AbsTy::Ty(p), AbsTy::Ty(q)) if p == q => AbsTy::Ty(p),
        (AbsTy::Cell(p), AbsTy::Cell(q)) if p == q => AbsTy::Cell(p),
        // Iteration state meets only the identical state; with anything else it is poisoned like a cell merge.
        (AbsTy::Iter { .. }, _) | (_, AbsTy::Iter { .. }) if a == b => a,
        (AbsTy::Iter { .. }, _) | (_, AbsTy::Iter { .. }) => AbsTy::CellConflict,
        (AbsTy::Cell(_) | AbsTy::CellConflict, _) | (_, AbsTy::Cell(_) | AbsTy::CellConflict) => {
            AbsTy::CellConflict
        }
        (AbsTy::HandleConflict, _) | (_, AbsTy::HandleConflict) => AbsTy::HandleConflict,
        _ if hb(a) || hb(b) => AbsTy::HandleConflict,
        _ => AbsTy::Unknown,
    }
}

/// A display name for an abstract register type (diagnostics only).
fn absty_name(t: AbsTy) -> &'static str {
    match t {
        AbsTy::Ty(v) => v.name(),
        AbsTy::Unknown => "unknown (merged control-flow join)",
        AbsTy::Cell(_) => "cell",
        AbsTy::CellConflict => "cell merged with a non-cell",
        AbsTy::HandleConflict => "handle-bearing value merged with another type",
        AbsTy::Iter { .. } => "iteration state",
    }
}

/// Whether an abstract register type is a cell or a poisoned cell merge.
fn is_cellish(t: Option<AbsTy>) -> bool {
    matches!(t, Some(AbsTy::Cell(_) | AbsTy::CellConflict))
}

/// The registers an instruction **reads** as values, where a cell is never allowed. The cell positions — a
/// `CellGet`/`CellSet` cell, a `Move` source, a `MakeClosure` operand (checked against its slot kind) and the
/// `CellSet` source (checked separately) — are not listed.
/// The registers per entry of a `CollExtend` window: 1 for a list or set, 2 for a map (key, value). The structural
/// passes do not know the collection's kind: the type pass records it per instruction (`0` = not known, and then the
/// map-sized window is assumed — never fewer registers than the instruction may read).
pub(crate) fn extend_entry_width(widths: &[u8], pc: usize) -> u32 {
    match widths.get(pc) {
        Some(1) => 1,
        _ => 2,
    }
}

fn value_reads(instr: &Instr, per_entry: u32) -> Vec<u32> {
    let window = |base: crate::Reg, argc: u16| (0..u32::from(argc)).map(move |i| base.0 + i);
    match instr {
        Instr::LoadConst { .. }
        | Instr::Jump { .. }
        | Instr::MakeFunc { .. }
        | Instr::GetCapture { .. }
        | Instr::LoadSelf { .. }
        | Instr::Move { .. }
        | Instr::MakeClosure { .. }
        | Instr::CellGet { .. }
        | Instr::CellSet { .. }
        | Instr::UpvalClose { .. }
        | Instr::GetUpval { .. } => Vec::new(),
        Instr::UpvalOpen { src, .. } | Instr::SetUpval { src, .. } => vec![src.0],
        Instr::IntArith { a, b, .. }
        | Instr::IntBits { a, b, .. }
        | Instr::FloatArith { a, b, .. }
        | Instr::IntCmp { a, b, .. }
        | Instr::FloatCmp { a, b, .. }
        | Instr::BoolEq { a, b, .. }
        | Instr::StrEq { a, b, .. }
        | Instr::CompositeEq { a, b, .. }
        | Instr::ValueEq { a, b, .. }
        | Instr::ValueCmp { a, b, .. } => vec![a.0, b.0],
        Instr::NegInt { a, .. } | Instr::NegFloat { a, .. } | Instr::Not { a, .. } => vec![a.0],
        Instr::JumpIfFalse { cond, .. } => vec![cond.0],
        Instr::Call { base, argc, .. } | Instr::CallNative { base, argc, .. } => {
            window(*base, *argc).collect()
        }
        Instr::CallIndirect { base, argc, callee } => {
            let mut v: Vec<u32> = window(*base, *argc).collect();
            v.push(callee.0);
            v
        }
        Instr::Return { src } => src.iter().map(|r| r.0).collect(),
        Instr::NewRecord { field_regs, .. } => field_regs.iter().map(|r| r.0).collect(),
        Instr::NewEnum { arg_regs, .. } => arg_regs.iter().map(|r| r.0).collect(),
        Instr::GetField { src, .. } | Instr::GetTag { src, .. } | Instr::GetPayload { src, .. } => {
            vec![src.0]
        }
        Instr::SetField { target, value, .. } => vec![target.0, value.0],
        Instr::MatchDispatch { scrutinee, .. } => vec![scrutinee.0],
        Instr::CellNew { src, .. } => vec![src.0],
        // v6: capture operands of a cleanup closure are checked against their slot kinds (as for `MakeClosure`).
        Instr::CleanupPushClosure { .. } => Vec::new(),
        Instr::CleanupPushDispose { handle, .. } => vec![handle.0],
        Instr::CleanupRun { ctx, .. } => ctx.iter().map(|r| r.0).collect(),
        Instr::ErrAppend {
            primary, secondary, ..
        } => vec![primary.0, secondary.0],
        Instr::CollNew { .. } => Vec::new(),
        // The window is `count` entries of `per_entry` registers (2 for a map).
        Instr::CollExtend { coll, base, count } => std::iter::once(coll.0)
            .chain((0..u32::from(*count) * per_entry).map(|i| base.0.saturating_add(i)))
            .collect(),
        Instr::IndexGet { coll, key, .. } | Instr::CollKey { coll, key, .. } => vec![coll.0, key.0],
        Instr::MapMatch { map, key, .. } => vec![map.0, key.0],
        Instr::IndexSet { coll, key, src }
        | Instr::MapSetInt {
            map: coll,
            key,
            src,
            ..
        } => vec![coll.0, key.0, src.0],
        Instr::Len { coll, .. } | Instr::IterInit { coll, .. } => vec![coll.0],
        Instr::IterNext { state, .. } => window(*state, 3).collect(),
        Instr::MakeWeak { src, .. } | Instr::Upgrade { src, .. } => vec![src.0],
        Instr::CallNativeT { base, argc, .. } => window(*base, *argc).collect(),
    }
}

/// The abstract state of a frame as a **sparse** map: a register index is present only if the function **body** wrote
/// it on the paths reaching the state (a join drops a non-parameter register written on one path only, and omits a
/// parameter whose met value equals its declared type). A parameter register that is absent stands for its implicit
/// baseline (`r < arity` ⇒ initialized with its declared type), resolved by [`classify`]. This keeps every analysis
/// structure proportional to the **code**, never to `num_registers` or a register index magnitude, so
/// a module declaring a huge `num_registers` (possible for a directly-constructed module) cannot make
/// the verifier allocate a huge frame. The map is persistent ([`crate::regmap::RegMap`]): states are kept only at
/// block entries, a block is processed on one working state that shares its entry state's structure, and what the
/// states hold is charged to the state budget (see [`Meter`]). Its contents are those of a plain map; joins
/// go through [`meet_into`].
type FrameMap = crate::regmap::RegMap<AbsTy>;

/// Classifies register `r` in a frame: `Some(ty)` if definitely initialized, `None` if uninitialized.
/// A body-written register takes the type recorded in the map; otherwise the **parameter baseline**
/// applies — a parameter register `r < params.len()` is initialized with its *declared* type `params[r]`.
/// `params.len()` equals the function's arity (checked up front), so the length is the authoritative
/// parameter-count bound.
fn classify(map: &FrameMap, r: u32, params: &[VTy]) -> Option<AbsTy> {
    if let Some(t) = map.get(r) {
        Some(t)
    } else if (r as usize) < params.len() {
        Some(AbsTy::Ty(params[r as usize]))
    } else {
        None
    }
}

/// Every cell element type is function-free: each cell capture slot (in use position, where a type parameter is not
/// function-free) and each `CellNew` operand (a closed-table entry, or an entry of the function's table).
fn check_cell_types(module: &BytecodeModule, budget: &mut Budget<'_>) -> Result<(), VerifyError> {
    let defs = &module.type_defs;
    let mut ff = crate::function_free::FfEval::new(defs.len(), module.closed.len());
    for (fi, f) in module.functions.iter().enumerate() {
        let fi = fi as u32;
        for (k, c) in f.captures.iter().enumerate() {
            if c.kind == crate::CaptureKind::Cell && !ff.open(defs, &c.ty, budget)? {
                return Err(VerifyError::CellSlotNotFunctionFree {
                    func: fi,
                    slot: k as u32,
                });
            }
        }
        for (pc, instr) in f.code.iter().enumerate() {
            if let Instr::CellNew { ty, .. } | Instr::UpvalOpen { ty, .. } = instr {
                let free = match *ty {
                    TypeRef::Instance(i) => ff.closed(defs, &module.closed, i, budget)?,
                    TypeRef::Open(e) => {
                        let te =
                            f.type_exprs
                                .get(e as usize)
                                .ok_or(VerifyError::CompositeContract {
                                    func: fi,
                                    pc: pc as u32,
                                    what: "open-TypeExpr index out of range",
                                })?;
                        ff.open(defs, te, budget)?
                    }
                };
                if !free {
                    return Err(VerifyError::CellNotFunctionFree {
                        func: fi,
                        pc: pc as u32,
                    });
                }
            }
        }
    }
    Ok(())
}

/// Meets `incoming` into `slot` over **effective** frame states, returning whether `slot` changed and how many
/// parameter registers were met with their baseline on one side (extra join work). `None` is the top (unreached)
/// element: the first meet adopts `incoming`. A register absent from a map is read by [`classify`] as its parameter
/// baseline if it is a parameter, else as uninitialized; the meet uses exactly that reading. So a register present on
/// only one side is dropped if it is not a parameter (uninitialized on the other path), but a parameter register
/// written on one path only is met with its declared type on the other — a body write to a parameter is never lost at
/// a join, and never silently replaced by the declared type.
///
/// Every resource is charged before it is used. Adopting `incoming` (an unreached `slot`) retains the storage its
/// block allocated, `pending` (charged and then cleared, so later adoptions share it). A join is charged its work
/// ([`FrameMap::meet_cost`]) and checked for its temporaries (`pending`, still held by the working state, and both
/// sides materialized, [`FrameMap::meet_temp_bound`]) before it materializes anything, and for its result (on top of
/// those temporaries) before the result is allocated; the result is then retained. The parameter registers met with
/// their baseline on one side are charged one more unit each, before the state is replaced or a result is built.
fn meet_into(
    slot: &mut Option<FrameMap>,
    incoming: &FrameMap,
    pending: &mut u64,
    params: &[VTy],
    bearing: &dyn Fn(VTy) -> bool,
    meter: &mut Meter<'_>,
) -> Result<(bool, usize), VerifyError> {
    let temps = match slot {
        None => {
            meter.work(1)?;
            meter.store(*pending)?;
            *pending = 0;
            0
        }
        Some(cur) => {
            meter.work(cur.meet_cost(incoming))?;
            let temps = pending.checked_add(cur.meet_temp_bound(incoming)).ok_or(
                VerifyError::ResourceLimitExceeded {
                    what: "retained dataflow state",
                },
            )?;
            meter.transient(temps)?;
            temps
        }
    };
    FrameMap::meet_into(
        slot,
        incoming,
        |a, b| absty_meet(a, b, bearing),
        |r| params.get(r as usize).map(|t| AbsTy::Ty(*t)),
        |c| match c {
            // Each parameter register met with its baseline on one side is one more unit of join work, charged before
            // the state is replaced or a result is built (the counting walk that found them is within `meet_cost`).
            crate::regmap::JoinCharge::BaselineMet(one_sided) => meter.work(one_sided as u64),
            crate::regmap::JoinCharge::Result(entries) => {
                meter.transient(temps.saturating_add(entries as u64))?;
                meter.store(entries as u64)
            }
        },
    )
}

/// Writes `v` into register `r` of a block's working state, charging first: the work of the insertion
/// ([`FrameMap::insert_cost`]), and the storage the working state has allocated (not yet retained by any block entry)
/// plus what this insertion allocates while it runs ([`FrameMap::insert_alloc_bound`]), on top of the retained state.
/// A rejected insertion changes nothing.
fn charged_insert(
    state: &mut FrameMap,
    r: u32,
    v: AbsTy,
    meter: &mut Meter<'_>,
) -> Result<(), VerifyError> {
    meter.work(state.insert_cost(r))?;
    meter.transient((state.fresh() as u64).saturating_add(state.insert_alloc_bound(r) as u64))?;
    state.insert(r, v);
    Ok(())
}

/// Whether a known value type is handle-bearing (v6): a handle, or a closed instance with a handle argument (an
/// acquisition wrapper — every other handle-bearing closed entry is rejected by confinement). Abstract types never are
/// (no type argument is handle-bearing). An unresolvable instance id counts as handle-bearing (fail closed).
fn vty_handle_bearing(entries: &[ClosedEntry], t: VTy) -> bool {
    match t {
        VTy::C(ValTy::Handle(_)) => true,
        VTy::C(ValTy::Composite(id)) => entries.get(id as usize).is_none_or(|e| {
            e.args()
                .any(|a| matches!(a, ClosedArg::Prim(p) if p.is_handle()))
        }),
        _ => false,
    }
}

/// Every register an instruction reads, in any position (values, cells, `Move` sources, capture operands). A
/// `HandleConflict` register may not be read in any of them. (Collected from [`for_each_read`], the single
/// definition.)
#[cfg(test)]
fn all_reads(instr: &Instr, per_entry: u32) -> Vec<u32> {
    let mut v = Vec::new();
    let _ = for_each_read::<()>(instr, per_entry, &mut |r| {
        v.push(r);
        Ok(())
    });
    v
}

/// Visits every register an instruction reads, in the order [`all_reads`] lists them (value operands first, as
/// [`value_reads`]; then `Move`/`CellSet` sources, cell operands and capture operands), without allocating. Stops at the
/// first error the visitor returns.
fn for_each_read<E>(
    instr: &Instr,
    per_entry: u32,
    f: &mut impl FnMut(u32) -> Result<(), E>,
) -> Result<(), E> {
    let window = |base: crate::Reg, argc: u16| (0..u32::from(argc)).map(move |i| base.0 + i);
    match instr {
        Instr::LoadConst { .. }
        | Instr::Jump { .. }
        | Instr::MakeFunc { .. }
        | Instr::GetCapture { .. }
        | Instr::LoadSelf { .. }
        | Instr::Move { .. }
        | Instr::MakeClosure { .. }
        | Instr::CellGet { .. }
        | Instr::CellSet { .. }
        | Instr::CleanupPushClosure { .. }
        | Instr::UpvalClose { .. }
        | Instr::GetUpval { .. } => {}
        Instr::UpvalOpen { src, .. } | Instr::SetUpval { src, .. } => f(src.0)?,
        Instr::IntArith { a, b, .. }
        | Instr::IntBits { a, b, .. }
        | Instr::FloatArith { a, b, .. }
        | Instr::IntCmp { a, b, .. }
        | Instr::FloatCmp { a, b, .. }
        | Instr::BoolEq { a, b, .. }
        | Instr::StrEq { a, b, .. }
        | Instr::CompositeEq { a, b, .. }
        | Instr::ValueEq { a, b, .. }
        | Instr::ValueCmp { a, b, .. } => {
            f(a.0)?;
            f(b.0)?;
        }
        Instr::NegInt { a, .. } | Instr::NegFloat { a, .. } | Instr::Not { a, .. } => f(a.0)?,
        Instr::JumpIfFalse { cond, .. } => f(cond.0)?,
        Instr::Call { base, argc, .. } | Instr::CallNative { base, argc, .. } => {
            for r in window(*base, *argc) {
                f(r)?;
            }
        }
        Instr::CallIndirect { base, argc, callee } => {
            for r in window(*base, *argc) {
                f(r)?;
            }
            f(callee.0)?;
        }
        Instr::Return { src } => {
            if let Some(r) = src {
                f(r.0)?;
            }
        }
        Instr::NewRecord { field_regs, .. } => {
            for r in field_regs {
                f(r.0)?;
            }
        }
        Instr::NewEnum { arg_regs, .. } => {
            for r in arg_regs {
                f(r.0)?;
            }
        }
        Instr::GetField { src, .. } | Instr::GetTag { src, .. } | Instr::GetPayload { src, .. } => {
            f(src.0)?;
        }
        Instr::SetField { target, value, .. } => {
            f(target.0)?;
            f(value.0)?;
        }
        Instr::MatchDispatch { scrutinee, .. } => f(scrutinee.0)?,
        Instr::CellNew { src, .. } => f(src.0)?,
        Instr::CleanupPushDispose { handle, .. } => f(handle.0)?,
        Instr::CleanupRun { ctx, .. } => {
            if let Some(r) = ctx {
                f(r.0)?;
            }
        }
        Instr::ErrAppend {
            primary, secondary, ..
        } => {
            f(primary.0)?;
            f(secondary.0)?;
        }
        Instr::CollNew { .. } => {}
        Instr::CollExtend { coll, base, count } => {
            f(coll.0)?;
            for i in 0..u32::from(*count) * per_entry {
                f(base.0.saturating_add(i))?;
            }
        }
        Instr::IndexGet { coll, key, .. } | Instr::CollKey { coll, key, .. } => {
            f(coll.0)?;
            f(key.0)?;
        }
        Instr::MapMatch { map, key, .. } => {
            f(map.0)?;
            f(key.0)?;
        }
        Instr::IndexSet { coll, key, src }
        | Instr::MapSetInt {
            map: coll,
            key,
            src,
            ..
        } => {
            f(coll.0)?;
            f(key.0)?;
            f(src.0)?;
        }
        Instr::Len { coll, .. } | Instr::IterInit { coll, .. } => f(coll.0)?,
        // The state window is read by `IterNext` (listed so the call-window rule sees it; the hidden-state check
        // exempts exactly these reads).
        Instr::IterNext { state, .. } => {
            for r in window(*state, 3) {
                f(r)?;
            }
        }
        Instr::MakeWeak { src, .. } | Instr::Upgrade { src, .. } => f(src.0)?,
        Instr::CallNativeT { base, argc, .. } => {
            for r in window(*base, *argc) {
                f(r)?;
            }
        }
    }
    match instr {
        Instr::Move { src, .. } | Instr::CellSet { src, .. } => f(src.0)?,
        Instr::CellGet { cell, .. } => f(cell.0)?,
        Instr::MakeClosure { caps, .. } | Instr::CleanupPushClosure { caps, .. } => {
            for r in caps {
                f(r.0)?;
            }
        }
        _ => {}
    }
    if let Instr::CellSet { cell, .. } = instr {
        f(cell.0)?;
    }
    Ok(())
}

/// The number of registers an instruction reads ([`for_each_read`]'s visits), without allocating.
fn read_count(instr: &Instr, per_entry: u32) -> u64 {
    let mut n = 0u64;
    let _ = for_each_read::<()>(instr, per_entry, &mut |_| {
        n += 1;
        Ok(())
    });
    n
}

// ---- Public entry point -----------------------------------------------------------------

/// Verifies a whole module against an injected [`NativeRegistry`].
///
/// # Errors
/// Returns the first [`VerifyError`] found. On success, returns a [`Verified`] witness plus any
/// [`VmObligation`]s the runtime must still discharge.
pub fn verify<'a>(
    module: &'a BytecodeModule,
    natives: &'a NativeRegistry,
) -> Result<Verified<'a>, VerifyError> {
    verify_with_limits(module, natives, &VerifyLimits::default())
}

/// Like [`verify`], but with an explicit [`VerifyLimits`] admissibility budget. The total
/// instruction count, the fixpoint work and the generic budgets are bounded; exceeding one is a
/// controlled error.
///
/// # Errors
/// Any [`VerifyError`], including the budget errors when a limit is reached.
pub fn verify_with_limits<'a>(
    module: &'a BytecodeModule,
    natives: &'a NativeRegistry,
    limits: &VerifyLimits,
) -> Result<Verified<'a>, VerifyError> {
    let mut stats = PhaseStats::default();
    verify_impl(module, natives, limits, &mut stats)
}

/// The aggregate-budget consumption recorded after each generic phase (L7 is a single counter shared by
/// all phases; these snapshots let tests attribute its consumption without adding a phase allowance).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct PhaseStats {
    pub(crate) l7_after_growth: u64,
    pub(crate) l7_after_closure: u64,
    pub(crate) l5: u64,
    pub(crate) l7: u64,
    pub(crate) l9: u64,
    pub(crate) l10: u64,
    /// Whole-body scans of function code performed outside the per-instruction analyses (evidence that no scan
    /// is repeated per executable instance: one per function).
    pub(crate) body_scans: u64,
}

pub(crate) fn verify_impl<'a>(
    module: &'a BytecodeModule,
    natives: &'a NativeRegistry,
    limits: &VerifyLimits,
    stats: &mut PhaseStats,
) -> Result<Verified<'a>, VerifyError> {
    // The configuration is validated before any verification work: the generic analyses recurse once per
    // application level, up to the configured L4.
    if limits.max_instantiation_depth > crate::MAX_SUPPORTED_INSTANTIATION_DEPTH {
        return Err(VerifyError::UnsupportedLimit {
            what: "max_instantiation_depth",
            configured: u64::from(limits.max_instantiation_depth),
            supported_max: u64::from(crate::MAX_SUPPORTED_INSTANTIATION_DEPTH),
        });
    }
    // The verifier's aggregate work limits have supported ceilings equal to their defaults: a configuration above
    // one is rejected here, before any module-dependent work, and never clamped. (They bound configuration, not
    // verifier memory as such.)
    if limits.max_fixpoint_work > MAX_SUPPORTED_FIXPOINT_WORK {
        return Err(VerifyError::UnsupportedLimit {
            what: "max_fixpoint_work",
            configured: limits.max_fixpoint_work,
            supported_max: MAX_SUPPORTED_FIXPOINT_WORK,
        });
    }
    if limits.max_state_entries > MAX_SUPPORTED_STATE_ENTRIES {
        return Err(VerifyError::UnsupportedLimit {
            what: "max_state_entries",
            configured: limits.max_state_entries,
            supported_max: MAX_SUPPORTED_STATE_ENTRIES,
        });
    }
    if limits.max_total_instructions > MAX_SUPPORTED_TOTAL_INSTRUCTIONS {
        return Err(VerifyError::UnsupportedLimit {
            what: "max_total_instructions",
            configured: limits.max_total_instructions,
            supported_max: MAX_SUPPORTED_TOTAL_INSTRUCTIONS,
        });
    }
    // The generic and metadata budgets (L3, L5, L6, L7, L9, L10) have supported ceilings equal to their defaults, checked
    // here, before any module-dependent work, and never clamped.
    let ceilings: [(&'static str, u64, u64); 6] = [
        (
            "max_distinct_instantiations",
            u64::from(limits.max_distinct_instantiations),
            u64::from(MAX_SUPPORTED_DISTINCT_INSTANTIATIONS),
        ),
        (
            "max_type_expr_nodes",
            limits.max_type_expr_nodes,
            MAX_SUPPORTED_TYPE_EXPR_NODES,
        ),
        (
            "max_function_instantiations",
            u64::from(limits.max_function_instantiations),
            u64::from(MAX_SUPPORTED_FUNCTION_INSTANTIATIONS),
        ),
        (
            "max_substitution_work",
            limits.max_substitution_work,
            MAX_SUPPORTED_SUBSTITUTION_WORK,
        ),
        (
            "max_capability_derivation_work",
            limits.max_capability_derivation_work,
            MAX_SUPPORTED_CAPABILITY_DERIVATION_WORK,
        ),
        (
            "max_generic_metadata_bytes",
            limits.max_generic_metadata_bytes,
            MAX_SUPPORTED_GENERIC_METADATA_BYTES,
        ),
    ];
    for (what, configured, supported_max) in ceilings {
        if configured > supported_max {
            return Err(VerifyError::UnsupportedLimit {
                what,
                configured,
                supported_max,
            });
        }
    }
    if limits.max_type_params_per_decl > u32::from(crate::MAX_SUPPORTED_TYPE_PARAMS_PER_DECL) {
        return Err(VerifyError::UnsupportedLimit {
            what: "max_type_params_per_decl",
            configured: u64::from(limits.max_type_params_per_decl),
            supported_max: u64::from(crate::MAX_SUPPORTED_TYPE_PARAMS_PER_DECL),
        });
    }
    if limits.max_captures_per_closure > crate::MAX_SUPPORTED_CAPTURES_PER_CLOSURE {
        return Err(VerifyError::UnsupportedLimit {
            what: "max_captures_per_closure",
            configured: u64::from(limits.max_captures_per_closure),
            supported_max: u64::from(crate::MAX_SUPPORTED_CAPTURES_PER_CLOSURE),
        });
    }
    if limits.max_function_type_params > crate::MAX_SUPPORTED_FUNCTION_TYPE_PARAMS {
        return Err(VerifyError::UnsupportedLimit {
            what: "max_function_type_params",
            configured: u64::from(limits.max_function_type_params),
            supported_max: u64::from(crate::MAX_SUPPORTED_FUNCTION_TYPE_PARAMS),
        });
    }
    if limits.max_cleanup_depth > MAX_SUPPORTED_CLEANUP_DEPTH {
        return Err(VerifyError::UnsupportedLimit {
            what: "max_cleanup_depth",
            configured: u64::from(limits.max_cleanup_depth),
            supported_max: u64::from(MAX_SUPPORTED_CLEANUP_DEPTH),
        });
    }
    // The injected native catalog is validated before any module-dependent work (its size is the embedder's, not the
    // module's).
    check_native_catalog(natives)?;
    // Format v13: the module's imports are bound to the catalog's identities before any module-dependent analysis.
    crate::imports::check_imports(module, natives)?;
    let n_consts = module.consts.len();
    let mut obligations = Vec::new();
    let mut instruction_evidence = InstructionEvidence::default();

    // Bound the total instruction count up front (before the analyses).
    let total_instructions: u64 = module.functions.iter().map(|f| f.code.len() as u64).sum();
    if total_instructions > limits.max_total_instructions {
        return Err(VerifyError::ResourceLimitExceeded {
            what: "total instructions",
        });
    }

    let mut budget = Budget::new(limits);
    let result = verify_generic_and_functions(
        module,
        natives,
        n_consts,
        &mut budget,
        stats,
        &mut obligations,
        &mut instruction_evidence,
    );
    stats.l5 = budget.l5;
    stats.l7 = budget.l7;
    stats.l9 = budget.l9;
    stats.l10 = budget.l10;
    stats.body_scans = budget.body_scans;
    let (frozen, signatures, sig_ids, func_types, inst_sigs, native_rets) = result?;
    Ok(Verified {
        module,
        natives,
        obligations,
        frozen,
        signatures,
        sig_ids,
        func_types,
        inst_sigs,
        native_rets,
        instruction_evidence,
    })
}

/// The generic well-formedness pipeline (fixed order, each step fail-closed) followed by the per-function
/// analyses. Returns the frozen canonical instance universe and the non-generic functions' concrete
/// signatures (resolved in that universe) on success.
fn verify_generic_and_functions(
    module: &BytecodeModule,
    natives: &NativeRegistry,
    n_consts: usize,
    budget: &mut Budget,
    stats: &mut PhaseStats,
    obligations: &mut Vec<VmObligation>,
    evidence: &mut InstructionEvidence,
) -> Result<VerifiedParts, VerifyError> {
    let defs = &module.type_defs;
    // (1) Structural pre-pass: L1, serialized L3 count, non-empty code, signature/arity consistency, function
    // kinds and capture counts (L14), every serialized type expression (scope/arity/base/L4/L5/L10/L15),
    // generic and function-value instruction operands, and the function-kind target restrictions.
    let pre = prepass(module, budget)?;
    // (1a) Format v13: every opaque value type a type position names is imported (bound by identity), before any
    // capability is derived from the registry.
    crate::imports::check_value_type_uses(module)?;
    // (1b) v6: intrinsic definitions have their exact shapes (handle confinement runs after the serialized closed table
    // is structurally validated, step 4).
    check_intrinsics(defs)?;
    // (2) Definition well-formedness: an acyclic definition graph (nested bases included), then the universal
    // bound-entailment rule on every application in every slot, with the definition's own bounds as Γ.
    check_member_counts(defs)?;
    check_def_graph(defs)?;
    // Cell element types are function-free (on the acyclic definition graph), for every cell capture slot and every
    // `CellNew`, reachable or not, charged to L9.
    check_cell_types(module, budget)?;
    let mut caps = CapsEval::with_opaque(natives.value_type_caps_all().to_vec());
    for d in defs {
        for s in crate::verify_generic::slots(d) {
            caps.type_expr(defs, s, d.params(), true, budget)?;
        }
    }
    // Growth check over every application site, before the closure (so the closure terminates).
    growth_check(module, budget)?;
    stats.l7_after_growth = budget.l7;
    // (3) Signatures, open tables and call type arguments: universal entailment with the function's bounds
    // as Γ; each call type argument also discharges the callee's bound on that parameter.
    for f in &module.functions {
        let gamma = &f.generic_params;
        for t in f
            .params_ty
            .iter()
            .chain(std::iter::once(&f.ret_ty))
            .chain(&f.type_exprs)
            .chain(f.captures.iter().map(|c| &c.ty))
        {
            caps.type_expr(defs, t, gamma, true, budget)?;
        }
        for instr in &f.code {
            if let Instr::Call { func, targs, .. }
            | Instr::MakeFunc { func, targs, .. }
            | Instr::MakeClosure { func, targs, .. }
            | Instr::CleanupPushClosure { func, targs, .. } = instr
            {
                if targs.is_empty() {
                    continue;
                }
                let callee = module.functions.get(func.0 as usize).ok_or(
                    VerifyError::TypeArityMismatch {
                        what: "call target out of range",
                    },
                )?;
                for (t, bound) in targs.iter().zip(&callee.generic_params) {
                    let c = caps.type_expr(defs, t, gamma, true, budget)?;
                    if !c.contains(*bound) {
                        return Err(VerifyError::BoundNotSatisfied {
                            what: "call type argument does not satisfy the callee's bound",
                        });
                    }
                }
            }
        }
    }
    // (4) The frozen canonical universe (closure from explicit roots), then every instance's capabilities and
    // closed bound entailment, then each instance's resolved component types.
    let frozen = build_closure(module, &pre, budget)?;
    stats.l7_after_closure = budget.l7;
    // (4b) v6: handles are confined to registers, native boundaries and disposal entries (transitively, over every type
    // position and construction). It reads the serialized closed table, so it runs only once `build_closure` has
    // validated that table (base range, arity, topological order, uniqueness) and the pre-pass has validated every
    // construction index.
    check_confinement(module)?;
    let inst_caps = instance_caps(&frozen, defs, &mut caps, budget)?;
    let uni = build_universe(frozen, inst_caps, defs, budget)?;

    // Concrete signatures of the non-generic functions (closed; resolved by lookup). A generic function's
    // signature is never shared across scopes: each caller substitutes its type arguments per call site.
    let mut nongen: ClosedSignatures = Vec::with_capacity(module.functions.len());
    let mut sig_ids: Vec<Option<u32>> = Vec::with_capacity(module.functions.len());
    // The non-generic functions whose signature identity execution can require: a `MakeFunc` or `MakeClosure`
    // target, or a function whose body uses `LoadSelf` (the closure interned `Sig(f, ∅)` for exactly these).
    let mut needs_sig = vec![false; module.functions.len()];
    for f in &module.functions {
        for instr in &f.code {
            if let Instr::MakeFunc { func, targs, .. }
            | Instr::MakeClosure { func, targs, .. }
            | Instr::CleanupPushClosure { func, targs, .. } = instr
            {
                if targs.is_empty() {
                    if let Some(slot) = needs_sig.get_mut(func.0 as usize) {
                        *slot = true;
                    }
                }
            }
        }
    }
    for (fi, uses) in pre.load_self.iter().enumerate() {
        if *uses {
            needs_sig[fi] = true;
        }
    }
    for (fi, f) in module.functions.iter().enumerate() {
        if f.is_generic() {
            nongen.push(None);
            sig_ids.push(None);
            continue;
        }
        let mut ps = Vec::with_capacity(f.params_ty.len());
        for t in &f.params_ty {
            ps.push(uni.resolve_closed(t, budget)?);
        }
        let r = uni.resolve_closed(&f.ret_ty, budget)?;
        // `Sig(f, ∅)`: interned by the closure wherever execution can require it (a `MakeFunc` of `f`, or
        // `LoadSelf` in `f`); looked up here, never created — an absent identity fails closed. A function no
        // value can denote has none.
        let sig = if needs_sig[fi] {
            let mut cparams = Vec::with_capacity(ps.len());
            for v in &ps {
                cparams.push(closed_arg_of(*v)?);
            }
            let key = ClosedEntry::Func(FuncTypeEntry {
                params: cparams,
                ret: closed_arg_of(r)?,
            });
            budget.l7(1 + ps.len() as u64 + 1)?; // hashing/comparison over the key's arguments
            Some(
                *uni.frozen
                    .ids
                    .get(&key)
                    .ok_or(VerifyError::InstanceMalformed {
                        what: "signature identity absent from the frozen universe",
                    })?,
            )
        } else {
            None
        };
        nongen.push(Some((ps, r)));
        sig_ids.push(sig);
    }
    let const_types: Vec<ValTy> = module.consts.entries().iter().map(const_ty).collect();
    let func_arities: Vec<u16> = module.functions.iter().map(|f| f.arity).collect();
    // v6: every native's return contract resolved against this module's frozen universe.
    let native_rets = resolve_native_rets(module, natives, &uni.frozen.ids, budget)?;

    // Move the budget into the shared generic state for the per-function phase, then hand it back.
    let mut gen = Gen {
        defs,
        uni,
        caps,
        budget: Budget::new(budget.limits()),
    };
    std::mem::swap(&mut gen.budget, budget);
    let mut work: u64 = 0;
    // Positive boundary evidence: one flat bitset over all instructions (bounded by `max_total_instructions`, already
    // admitted), charged one work unit per word and per function and reserved exactly, once, before any function.
    let mut res = evidence.allocate(module, &mut work, gen.budget.limits());
    for (fi, func) in module.functions.iter().enumerate() {
        if res.is_err() {
            break;
        }
        let ctx = FnStatic {
            module,
            fi: fi as u32,
            func,
            pre: &pre,
            n_consts,
            func_arities: &func_arities,
            nongen: &nongen,
            sig_ids: &sig_ids,
            const_types: &const_types,
            natives,
            native_rets: &native_rets,
        };
        let widths = match verify_function(&ctx, &mut gen, &mut work, obligations, evidence) {
            Ok(w) => w,
            Err(e) => {
                res = Err(e);
                break;
            }
        };
        // v7 (overlapping register windows): after a call, every caller register at or above the call's argument
        // window base is dead except the call's result. Runs after the function's structural and type analysis (its
        // registers are range-checked; that analysis's states are released) and charges the same module-wide work
        // counter.
        if let Err(e) =
            check_call_window_rule(func, fi as u32, &widths, gen.budget.limits(), &mut work)
        {
            res = Err(e);
            break;
        }
    }
    std::mem::swap(&mut gen.budget, budget);
    // The per-function phase only borrowed the signatures; the witness takes ownership of them (moving the
    // frozen entries out of `gen` first ends that borrow, so no copy is made).
    let func_types = gen.uni.funcs;
    let entries = gen.uni.frozen.entries;
    let inst_sigs = gen.uni.frozen.inst_sigs;
    res.map(|()| (entries, nongen, sig_ids, func_types, inst_sigs, native_rets))
}

/// Every composite has at most 65,535 members (fields, variants, payloads of one variant): the counts the format stores
/// in 16 bits and the widest member index an instruction can name. The decoder can only produce such definitions; this
/// applies the same bound to a module built directly in memory, together with the shape of a record's field visibility
/// (format v13).
fn check_member_counts(defs: &[TypeDef]) -> Result<(), VerifyError> {
    const MAX_MEMBERS: usize = u16::MAX as usize;
    for d in defs {
        let over = match d {
            TypeDef::Record {
                fields, visibility, ..
            } => {
                // The visibility must describe these fields (a decoded module always does; a module built in memory
                // may not). It is decoded and checked only: no instruction depends on it.
                if !visibility.fits(fields.len()) {
                    return Err(VerifyError::TypeDefMalformed {
                        what: "record field visibility does not match its fields",
                    });
                }
                fields.len() > MAX_MEMBERS
            }
            TypeDef::Enum { variants, .. } => {
                variants.len() > MAX_MEMBERS
                    || variants.iter().any(|v| v.payloads.len() > MAX_MEMBERS)
            }
        };
        if over {
            return Err(VerifyError::TypeDefMalformed {
                what: "composite with more than 65,535 members",
            });
        }
    }
    Ok(())
}

/// Whether a module uses any **generic** construct: a generic type definition or function, an open or
/// parameterized type expression in a slot or signature, a function open-type table, call type arguments,
/// an open construction `TypeRef`, or `ValueEq`/`ValueCmp`. Returns the first construct found. A detection
/// helper for tools and executors that need to tell generic modules apart; it performs no verification.
#[must_use]
pub fn first_generic_construct(module: &BytecodeModule) -> Option<&'static str> {
    for d in &module.type_defs {
        if !d.params().is_empty() {
            return Some("generic type definition");
        }
        for s in crate::verify_generic::slots(d) {
            if let Some(what) = open_type_expr(s) {
                return Some(what);
            }
        }
    }
    for f in &module.functions {
        if !f.generic_params.is_empty() {
            return Some("generic function");
        }
        if !f.type_exprs.is_empty() {
            return Some("function open-type-expr table");
        }
        for t in f.params_ty.iter().chain(std::iter::once(&f.ret_ty)) {
            if let Some(what) = open_type_expr(t) {
                return Some(what);
            }
        }
        for instr in &f.code {
            match instr {
                Instr::Call { targs, .. } if !targs.is_empty() => {
                    return Some("generic call type arguments");
                }
                Instr::MakeFunc { targs, .. } | Instr::MakeClosure { targs, .. }
                    if !targs.is_empty() =>
                {
                    return Some("generic function value type arguments");
                }
                Instr::ValueEq { .. } => return Some("ValueEq"),
                Instr::ValueCmp { .. } => return Some("ValueCmp"),
                Instr::NewRecord {
                    ty: TypeRef::Open(_),
                    ..
                }
                | Instr::NewEnum {
                    ty: TypeRef::Open(_),
                    ..
                }
                | Instr::CollNew {
                    ty: TypeRef::Open(_),
                    ..
                }
                | Instr::Upgrade {
                    ty: TypeRef::Open(_),
                    ..
                }
                | Instr::CallNativeT {
                    ret: TypeRef::Open(_),
                    ..
                } => return Some("open-TypeRef construction"),
                _ => {}
            }
        }
    }
    None
}

/// `Some(what)` if a type expression is open (mentions a `Param`) or a parameterized application (an `App`
/// with arguments); non-generic code uses only `Prim` and zero-argument `App(base, [])`.
fn open_type_expr(te: &TypeExpr) -> Option<&'static str> {
    match te {
        TypeExpr::Prim(_) => None,
        TypeExpr::App { args, .. } if args.is_empty() => None,
        TypeExpr::Param(_) => Some("open type parameter"),
        TypeExpr::App { .. } => Some("parameterized type application"),
        // A function type is generic exactly when one of its components is.
        TypeExpr::Func { params, ret } => params
            .iter()
            .chain(std::iter::once(&**ret))
            .find_map(open_type_expr),
        // A collection type is generic exactly when one of its arguments is.
        TypeExpr::Coll { args, .. } => args.iter().find_map(open_type_expr),
    }
}

// ---- Closed resolution shared with the VM -------------------------------------------------

/// Resolve a **closed** `TypeExpr` to a `ValTy` against a frozen table, canonicalizing a composite or a
/// function type and **looking it up**. An absent entry or an open expression is an error (never a new id).
fn resolve_closed(
    te: &TypeExpr,
    frozen: &HashMap<ClosedEntry, u32>,
    kinds: &[EntryKind],
) -> Result<ValTy, VerifyError> {
    match te {
        TypeExpr::Prim(p) => Ok(crate::verify_generic::val_ty_of_prim(*p)),
        TypeExpr::App { base, args } => {
            let mut ia = Vec::with_capacity(args.len());
            for a in args {
                ia.push(closed_arg(a, frozen, kinds)?);
            }
            let key = ClosedEntry::Instance(InstanceEntry {
                base: *base,
                args: ia,
            });
            frozen
                .get(&key)
                .map(|id| ValTy::Composite(*id))
                .ok_or(VerifyError::InstanceMalformed {
                    what: "type not present in the frozen instance universe",
                })
        }
        TypeExpr::Func { params, ret } => {
            let mut ps = Vec::with_capacity(params.len());
            for a in params {
                ps.push(closed_arg(a, frozen, kinds)?);
            }
            let r = closed_arg(ret, frozen, kinds)?;
            let key = ClosedEntry::Func(FuncTypeEntry { params: ps, ret: r });
            frozen
                .get(&key)
                .map(|id| ValTy::Func(*id))
                .ok_or(VerifyError::InstanceMalformed {
                    what: "function type not present in the frozen universe",
                })
        }
        TypeExpr::Coll { ctor, args } => {
            let mut ca = Vec::with_capacity(args.len());
            for a in args {
                ca.push(closed_arg(a, frozen, kinds)?);
            }
            let key = ClosedEntry::Coll(crate::CollEntry {
                ctor: *ctor,
                args: ca,
            });
            frozen
                .get(&key)
                .map(|id| ValTy::Coll(*id))
                .ok_or(VerifyError::InstanceMalformed {
                    what: "collection type not present in the frozen universe",
                })
        }
        TypeExpr::Param(_) => Err(VerifyError::InstanceMalformed {
            what: "open type in a closed resolution",
        }),
    }
}

/// The kind of a closed-table entry: the `ValTy` family its id denotes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum EntryKind {
    Instance,
    Func,
    Coll,
}

impl EntryKind {
    pub(crate) fn of(e: &ClosedEntry) -> EntryKind {
        match e {
            ClosedEntry::Instance(_) => EntryKind::Instance,
            ClosedEntry::Func(_) => EntryKind::Func,
            ClosedEntry::Coll(_) => EntryKind::Coll,
        }
    }

    pub(crate) fn val_ty(self, id: u32) -> ValTy {
        match self {
            EntryKind::Instance => ValTy::Composite(id),
            EntryKind::Func => ValTy::Func(id),
            EntryKind::Coll => ValTy::Coll(id),
        }
    }
}

/// A reusable resolver from a module's closed type table (the closed-`TypeExpr`→`ValTy` resolution the VM uses
/// at call/return/entry boundaries). Construct it from a module whose closed table is already valid (e.g. a
/// `Verified` module), then resolve closed signature/operand types. A composite resolves to
/// `ValTy::Composite(id)` and a function type to `ValTy::Func(id)`; an unresolvable or open expression yields
/// `None`.
pub struct TypeResolver {
    frozen: HashMap<ClosedEntry, u32>,
    /// The kind of each closed id.
    kinds: Vec<EntryKind>,
}

impl TypeResolver {
    /// Build the resolver from a module's closed table. (No validation — intended for an already-verified
    /// module.)
    #[must_use]
    pub fn new(module: &BytecodeModule) -> Self {
        Self::from_instances(&module.closed)
    }

    /// Build the resolver from a closed table whose index is the closed id (e.g.
    /// [`Verified::frozen_instances`]).
    #[must_use]
    pub fn from_instances(entries: &[ClosedEntry]) -> Self {
        let frozen = entries
            .iter()
            .enumerate()
            .map(|(i, e)| (e.clone(), i as u32))
            .collect();
        let kinds = entries.iter().map(EntryKind::of).collect();
        TypeResolver { frozen, kinds }
    }

    /// Fallible form of [`TypeResolver::from_instances`]: every allocation of the resolver (the identity map, the kind
    /// table and the owned copy of each entry's argument list) is a `try_reserve`/`try_reserve_exact`, so a refused
    /// reservation returns [`ResolverBuildError::Storage`] and no partially built resolver exists (everything already
    /// built is dropped). An entry index that does not fit a closed id (`u32`) returns
    /// [`ResolverBuildError::IdOverflow`] before any allocation. Allocations of the global allocator outside these
    /// reservations are not covered (none are made here).
    pub fn try_from_instances(entries: &[ClosedEntry]) -> Result<Self, ResolverBuildError> {
        if u32::try_from(entries.len()).is_err() {
            return Err(ResolverBuildError::IdOverflow);
        }
        let mut frozen: HashMap<ClosedEntry, u32> = HashMap::new();
        frozen
            .try_reserve(resolver_len(entries.len()))
            .map_err(|_| ResolverBuildError::Storage)?;
        let mut kinds: Vec<EntryKind> = Vec::new();
        kinds
            .try_reserve_exact(resolver_len(entries.len()))
            .map_err(|_| ResolverBuildError::Storage)?;
        for (i, e) in entries.iter().enumerate() {
            let id = u32::try_from(i).map_err(|_| ResolverBuildError::IdOverflow)?;
            // Capacity was reserved for every entry: these inserts and pushes do not allocate.
            frozen.insert(try_clone_entry(e)?, id);
            kinds.push(EntryKind::of(e));
        }
        Ok(TypeResolver { frozen, kinds })
    }

    /// Look a canonical closed entry up: its id, or `None` when absent. Lookup only — the resolver has no
    /// operation that adds an entry.
    #[must_use]
    pub fn lookup(&self, entry: &ClosedEntry) -> Option<u32> {
        self.frozen.get(entry).copied()
    }

    /// The runtime type a closed argument denotes: a primitive, `ValTy::Composite(id)` for an instance, or
    /// `ValTy::Func(id)` for a function type. `None` for a reference out of range.
    #[must_use]
    pub fn arg_ty(&self, a: &ClosedArg) -> Option<ValTy> {
        match a {
            ClosedArg::Prim(p) => Some(crate::verify_generic::val_ty_of_prim(*p)),
            ClosedArg::Ref(id) => Some(self.kinds.get(*id as usize)?.val_ty(*id)),
        }
    }

    /// Resolve a closed `TypeExpr` to its `ValTy`, or `None` if it is open or references an entry not in the
    /// table. The recursion follows the expression; a verified module's expressions are depth-bounded.
    #[must_use]
    pub fn resolve(&self, te: &TypeExpr) -> Option<ValTy> {
        resolve_closed(te, &self.frozen, &self.kinds).ok()
    }
}

/// Why a fallible type-resolver construction failed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[non_exhaustive]
pub enum ResolverBuildError {
    /// A reservation was refused by the allocator.
    Storage,
    /// The closed table has more entries than closed ids (`u32`) can name.
    IdOverflow,
}

/// The length one reservation of [`TypeResolver::try_from_instances`] asks for: `n`, except under test when this is the
/// fault point selected by `resolver_fault::fail_at` — then an impossible length (`usize::MAX`), so the REAL
/// `try_reserve` call is refused by the allocator API and its own error path runs (deterministic fault injection).
fn resolver_len(n: usize) -> usize {
    #[cfg(test)]
    {
        if resolver_fault::hit() {
            return usize::MAX;
        }
    }
    n
}

#[cfg(test)]
pub(crate) mod resolver_fault {
    use std::cell::Cell;
    thread_local! {
        static S: Cell<(u32, Option<u32>)> = const { Cell::new((0, None)) };
    }
    /// The `k`-th reservation point of the next constructions fails; `None` disables. Resets the counter.
    pub(crate) fn fail_at(k: Option<u32>) {
        S.with(|c| c.set((0, k)));
    }
    pub(crate) fn points() -> u32 {
        S.with(|c| c.get().0)
    }
    pub(super) fn hit() -> bool {
        S.with(|c| {
            let (n, k) = c.get();
            c.set((n + 1, k));
            k == Some(n + 1)
        })
    }
}

/// An owned copy of a closed argument list, allocated with `try_reserve_exact`.
fn try_clone_args(args: &[ClosedArg]) -> Result<Vec<ClosedArg>, ResolverBuildError> {
    let mut v = Vec::new();
    v.try_reserve_exact(resolver_len(args.len()))
        .map_err(|_| ResolverBuildError::Storage)?;
    v.extend_from_slice(args);
    Ok(v)
}

/// An owned copy of a closed entry whose only allocations are fallible (`ClosedArg` and the scalar fields are
/// copied without allocating).
fn try_clone_entry(e: &ClosedEntry) -> Result<ClosedEntry, ResolverBuildError> {
    Ok(match e {
        ClosedEntry::Instance(x) => ClosedEntry::Instance(crate::InstanceEntry {
            base: x.base,
            args: try_clone_args(&x.args)?,
        }),
        ClosedEntry::Func(x) => ClosedEntry::Func(crate::FuncTypeEntry {
            params: try_clone_args(&x.params)?,
            ret: x.ret.clone(),
        }),
        ClosedEntry::Coll(x) => ClosedEntry::Coll(crate::CollEntry {
            ctor: x.ctor,
            args: try_clone_args(&x.args)?,
        }),
    })
}

/// Canonicalize a closed `TypeExpr` argument into a `ClosedArg` (for the frozen-table key).
fn closed_arg(
    te: &TypeExpr,
    frozen: &HashMap<ClosedEntry, u32>,
    kinds: &[EntryKind],
) -> Result<ClosedArg, VerifyError> {
    match te {
        TypeExpr::Prim(p) => Ok(ClosedArg::Prim(*p)),
        TypeExpr::App { .. } | TypeExpr::Func { .. } | TypeExpr::Coll { .. } => {
            match resolve_closed(te, frozen, kinds)? {
                ValTy::Composite(id) | ValTy::Func(id) | ValTy::Coll(id) => Ok(ClosedArg::Ref(id)),
                _ => Err(VerifyError::InstanceMalformed {
                    what: "non-composite instance argument",
                }),
            }
        }
        TypeExpr::Param(_) => Err(VerifyError::InstanceMalformed {
            what: "open type in a closed resolution",
        }),
    }
}

/// The closed argument denoting a concrete type (a primitive, or a reference to its closed entry). A cell has none
/// (it is never a signature type); asking for one fails closed.
fn closed_arg_of(v: ValTy) -> Result<ClosedArg, VerifyError> {
    Ok(match v {
        ValTy::Int => ClosedArg::Prim(crate::PrimTy::Int),
        ValTy::Float => ClosedArg::Prim(crate::PrimTy::Float),
        ValTy::Bool => ClosedArg::Prim(crate::PrimTy::Bool),
        ValTy::Str => ClosedArg::Prim(crate::PrimTy::Str),
        ValTy::Unit => ClosedArg::Prim(crate::PrimTy::Unit),
        ValTy::Error => ClosedArg::Prim(crate::PrimTy::Error),
        ValTy::Handle(id) => ClosedArg::Prim(crate::PrimTy::Handle(id)),
        ValTy::Opaque(id) => ClosedArg::Prim(crate::PrimTy::Opaque(id)),
        ValTy::Composite(id) | ValTy::Func(id) | ValTy::Coll(id) => ClosedArg::Ref(id),
        ValTy::Cell | ValTy::CollKind(_) => {
            return Err(VerifyError::InstanceMalformed {
                what: "a cell has no closed type",
            })
        }
    })
}

// ---- Per-function verification -------------------------------------------------------------

/// The read-only inputs of one function's verification.
struct FnStatic<'a> {
    module: &'a BytecodeModule,
    fi: u32,
    func: &'a FunctionChunk,
    pre: &'a Prepass,
    n_consts: usize,
    func_arities: &'a [u16],
    nongen: &'a [Option<(Vec<ValTy>, ValTy)>],
    /// `Sig(f, ∅)` of every non-generic function (`None` for a generic one).
    sig_ids: &'a [Option<u32>],
    const_types: &'a [ValTy],
    natives: &'a NativeRegistry,
    /// The return type of every native of the registry, resolved against this module (v6; `None` for an
    /// `Option`/`Result` shape without a matching closed instance).
    native_rets: &'a [Option<ValTy>],
}

/// The function-scoped typing state: the scope (bounds + symbolic arena), the parameter baseline and
/// declared return type in that scope, the substituted signature of each call to a generic callee, and the
/// canonical type of each open construction operand.
struct FnTypes<'m> {
    /// Per instruction: the registers per entry of a `CollExtend` (1 or 2; 0 = not a known collection extension),
    /// recorded by the read/type pass for the structural call-window rule.
    extend_width: Vec<u8>,
    /// The function contains an `IterInit` (the only creator of iteration state); recorded by the structural pass.
    has_iter: bool,
    sc: Scope<'m>,
    params: Vec<VTy>,
    ret: VTy,
    call_sigs: HashMap<usize, (Vec<VTy>, VTy)>,
    open_tys: HashMap<u32, VTy>,
    /// The function type of each `MakeFunc` and `MakeClosure` result (by pc): the target's signature under the type
    /// arguments.
    fval_tys: HashMap<usize, VTy>,
    /// The type of each of this function's own capture slots (a closure body's; empty otherwise), for `GetCapture`.
    cap_tys: Vec<VTy>,
    /// The slot types each `MakeClosure` operand must have (by pc), in operand order.
    site_caps: HashMap<usize, Vec<VTy>>,
    /// The type of the active callee, for `LoadSelf` (only when the body uses it): `Sig(f, ∅)` for a non-generic
    /// function (looked up; `None` when absent, which fails closed), or the function's own signature over its
    /// abstract parameters for a generic one.
    self_ty: Option<VTy>,
    /// The result type of each `CleanupRun` (by pc), from the frame's cleanup shape (v6).
    cleanup_run_tys: HashMap<usize, VTy>,
    /// Format v9: the open-capable registers (named by an `UpvalOpen`, reachable or not) and their element type. Every
    /// write to one must be a value of exactly that type (`check_open_write`).
    open_regs: HashMap<u32, VTy>,
}

impl<'m> FnTypes<'m> {
    fn generic(&self) -> bool {
        self.sc.generic
    }
}

/// Builds the function's typing state: its signature in its own scope (a generic function's parameters
/// are `Param(k)`; a non-generic function's are the resolved concrete types), each generic call site's
/// substituted callee signature (callee `Param(j)` ↦ the caller-scoped type argument `j`), and each open
/// construction type. All canonicalization is charged to L7 (and node creation to L5/L10).
fn fn_types<'m>(st: &FnStatic<'m>, gen: &mut Gen<'m, '_>) -> Result<FnTypes<'m>, VerifyError> {
    let f = st.func;
    let mut sc = Scope::new(&f.generic_params);
    let env: Vec<VTy> = (0..f.generic_params.len() as u16).map(VTy::Param).collect();
    let (params, ret) = match &st.nongen[st.fi as usize] {
        Some((ps, r)) => (ps.iter().map(|v| VTy::C(*v)).collect(), VTy::C(*r)),
        None => {
            let mut ps = Vec::with_capacity(f.params_ty.len());
            for t in &f.params_ty {
                ps.push(gen.canon(&mut sc, t, &env)?);
            }
            let r = gen.canon(&mut sc, &f.ret_ty, &env)?;
            (ps, r)
        }
    };
    let mut call_sigs = HashMap::new();
    for &pc in &st.pre.gcalls[st.fi as usize] {
        if let Some(Instr::Call { func, targs, .. }) = f.code.get(pc) {
            let callee =
                st.module
                    .functions
                    .get(func.0 as usize)
                    .ok_or(VerifyError::TypeArityMismatch {
                        what: "call target out of range",
                    })?;
            let mut cenv = Vec::with_capacity(targs.len());
            for t in targs {
                cenv.push(gen.canon(&mut sc, t, &env)?);
            }
            let mut cps = Vec::with_capacity(callee.params_ty.len());
            for t in &callee.params_ty {
                cps.push(gen.canon(&mut sc, t, &cenv)?);
            }
            let cr = gen.canon(&mut sc, &callee.ret_ty, &cenv)?;
            call_sigs.insert(pc, (cps, cr));
        }
    }
    let mut open_tys = HashMap::new();
    for &e in &st.pre.opens[st.fi as usize] {
        let te = f
            .type_exprs
            .get(e as usize)
            .ok_or(VerifyError::TypeArityMismatch {
                what: "open-TypeExpr index out of range",
            })?;
        let t = gen.canon(&mut sc, te, &env)?;
        open_tys.insert(e, t);
    }
    // Each `MakeFunc` result has the callee's signature identity under the (closed) type arguments: the
    // function type of its substituted parameter and return types, looked up in the frozen universe (it was
    // interned for this executable instance by the closure).
    let mut fval_tys = HashMap::new();
    let mut site_caps = HashMap::new();
    for &pc in &st.pre.fvals[st.fi as usize] {
        if let Some(
            Instr::MakeFunc { func, targs, .. }
            | Instr::MakeClosure { func, targs, .. }
            | Instr::CleanupPushClosure { func, targs, .. },
        ) = f.code.get(pc)
        {
            let callee =
                st.module
                    .functions
                    .get(func.0 as usize)
                    .ok_or(VerifyError::TypeArityMismatch {
                        what: "make-func target out of range",
                    })?;
            let mut cenv = Vec::with_capacity(targs.len());
            for t in targs {
                cenv.push(gen.canon(&mut sc, t, &env)?);
            }
            let sig = TypeExpr::Func {
                params: callee.params_ty.clone(),
                ret: Box::new(callee.ret_ty.clone()),
            };
            let t = gen.canon(&mut sc, &sig, &cenv)?;
            fval_tys.insert(pc, t);
            if !callee.captures.is_empty() {
                let mut slot_tys = Vec::with_capacity(callee.captures.len());
                for c in &callee.captures {
                    slot_tys.push(gen.canon(&mut sc, &c.ty, &cenv)?);
                }
                site_caps.insert(pc, slot_tys);
            }
        }
    }
    let mut cap_tys = Vec::with_capacity(f.captures.len());
    for c in &f.captures {
        cap_tys.push(gen.canon(&mut sc, &c.ty, &env)?);
    }
    let self_ty = if !st.pre.load_self[st.fi as usize] {
        None
    } else if f.is_generic() {
        // The signature over the abstract parameters; each executable instance's identity `Sig(f, τ)` was interned
        // by the closure, and the active callee carries it at run time.
        let mut ps = Vec::with_capacity(params.len());
        ps.extend_from_slice(&params);
        Some(gen.mk_fn_ty(&mut sc, ps, ret)?)
    } else {
        st.sig_ids
            .get(st.fi as usize)
            .copied()
            .flatten()
            .map(|id| VTy::C(ValTy::Func(id)))
    };
    // Built by `verify_function` when its structural pass found a collection extension (else empty: an absent entry
    // means the map-sized window).
    let extend_width: Vec<u8> = Vec::new();
    Ok(FnTypes {
        extend_width,
        has_iter: false,
        sc,
        params,
        ret,
        call_sigs,
        open_tys,
        fval_tys,
        cap_tys,
        site_caps,
        self_ty,
        cleanup_run_tys: HashMap::new(),
        open_regs: HashMap::new(),
    })
}

fn verify_function<'m>(
    st: &FnStatic<'m>,
    gen: &mut Gen<'m, '_>,
    work: &mut u64,
    obligations: &mut Vec<VmObligation>,
    evidence: &mut InstructionEvidence,
) -> Result<Vec<u8>, VerifyError> {
    let func = st.func;
    let fi = st.fi;
    let n = func.code.len();
    if n == 0 {
        return Err(VerifyError::EmptyFunctionCode { func: fi });
    }
    let nreg = func.num_registers;

    // (1) Structural validity of every instruction, including unreachable ones. The same single pass records the two
    // structural facts the later passes specialize on (no additional traversal of the code).
    let (mut has_iter, mut has_extend) = (false, false);
    for (pc, instr) in func.code.iter().enumerate() {
        match instr {
            Instr::IterInit { .. } => has_iter = true,
            Instr::CollExtend { .. } => has_extend = true,
            _ => {}
        }
        check_structural(
            instr,
            fi,
            pc as u32,
            n,
            nreg,
            st.n_consts,
            st.func_arities,
            st.natives,
            &st.module.imports,
        )?;
    }

    // The block tables of the dataflow (reachability and leader flags, one state slot per instruction, the worklist
    // and its flags) are retained state of this function: charged before any of them is allocated.
    let tables = block_table_entries(n);
    if tables > gen.budget.limits().max_state_entries {
        return Err(VerifyError::ResourceLimitExceeded {
            what: "retained dataflow state",
        });
    }

    // (2) Control flow: reachability + no invalid fallthrough past the code.
    let reachable = analyze_reachability(func, fi)?;

    // (2b) Cleanup shapes (v6): the sequence of registered entry kinds at every reachable instruction, identical on
    // every incoming path, empty at `Return`, bounded by `max_cleanup_depth`; charged to the fixpoint work.
    let limits = *gen.budget.limits();
    let run_kinds = cleanup_shapes(st, &reachable, &limits, work)?;

    // (3)+(4) Function-scoped types, definite initialization (fixpoint, budgeted) and static type checks.
    let mut ft = fn_types(st, gen)?;
    ft.has_iter = has_iter;
    if has_extend {
        // One byte per instruction (the code length is bounded by the decoded module).
        ft.extend_width
            .try_reserve_exact(n)
            .map_err(|_| VerifyError::ResourceLimitExceeded {
                what: "verifier allocation",
            })?;
        ft.extend_width.resize(n, 0);
    }
    for (pc, fallible) in run_kinds {
        let t = if fallible {
            let def = intrinsic_def(&st.module.type_defs, crate::Intrinsic::Result).ok_or(
                VerifyError::CleanupEntryType {
                    func: fi,
                    pc: pc as u32,
                    what: "a fallible cleanup entry needs the intrinsic Result definition",
                },
            )?;
            let te = TypeExpr::App {
                base: def,
                args: vec![
                    TypeExpr::Prim(crate::PrimTy::Unit),
                    TypeExpr::Prim(crate::PrimTy::Error),
                ],
            };
            gen.canon(&mut ft.sc, &te, &[])?
        } else {
            VTy::C(ValTy::Unit)
        };
        ft.cleanup_run_tys.insert(pc, t);
    }
    check_open_registers(st, gen, &mut ft, work, &limits)?;
    let blocks = Blocks::new(&func.code, reachable);
    let mut meter = Meter {
        work,
        max_work: limits.max_fixpoint_work,
        work_what: "fixpoint work",
        stored: tables,
        max_stored: limits.max_state_entries,
    };
    let in_states = init_fixpoint(st, gen, &mut ft, &blocks, &mut meter)?;
    meter.work_what = "read/type analysis work";
    check_reads_and_types(
        st,
        gen,
        &mut ft,
        &blocks,
        &in_states,
        &mut meter,
        obligations,
        evidence,
    )?;
    // The per-instruction collection-extension widths, for the call-window rule.
    Ok(std::mem::take(&mut ft.extend_width))
}

/// The cleanup kind a cleanup push registers (v6): `Some(true)` fallible, `Some(false)` infallible, `None` not a push.
/// A closure entry's kind is its body's return type — `Unit`, or exactly the intrinsic `Result<Unit, Error>`; a
/// disposal entry's kind is its handle type's disposer fallibility.
fn push_kind(st: &FnStatic<'_>, instr: &Instr, pc: u32) -> Result<Option<bool>, VerifyError> {
    let fi = st.fi;
    match instr {
        Instr::CleanupPushClosure { func, .. } => {
            let body = st
                .module
                .functions
                .get(func.0 as usize)
                .ok_or(VerifyError::FuncIndexOutOfRange { func: fi, pc })?;
            // The instance lives only inside its entry: a body that could obtain it (`LoadSelf`) could call it again.
            if st
                .pre
                .load_self
                .get(func.0 as usize)
                .copied()
                .unwrap_or(true)
            {
                return Err(VerifyError::CleanupEntryType {
                    func: fi,
                    pc,
                    what: "a cleanup closure body must not use LoadSelf",
                });
            }
            let result = intrinsic_def(&st.module.type_defs, crate::Intrinsic::Result);
            let fallible = match &body.ret_ty {
                TypeExpr::Prim(crate::PrimTy::Unit) => false,
                TypeExpr::App { base, args }
                    if Some(*base) == result
                        && args.as_slice()
                            == [
                                TypeExpr::Prim(crate::PrimTy::Unit),
                                TypeExpr::Prim(crate::PrimTy::Error),
                            ] =>
                {
                    true
                }
                _ => {
                    return Err(VerifyError::CleanupEntryType {
                        func: fi,
                        pc,
                        what: "a cleanup closure must return Unit or Result<Unit, Error>",
                    })
                }
            };
            Ok(Some(fallible))
        }
        Instr::CleanupPushDispose { ty, .. } => {
            let h = st
                .natives
                .handle_type(*ty)
                .ok_or(VerifyError::CleanupEntryType {
                    func: fi,
                    pc,
                    what: "disposal of a handle type the native catalog does not declare",
                })?;
            // The disposer's return (`Unit`, or the intrinsic `Result<Unit, Error>`) must resolve in this module, so the
            // `CleanupRun` result has a frozen type and the VM can build it.
            if st
                .native_rets
                .get(h.disposer as usize)
                .copied()
                .flatten()
                .is_none()
            {
                return Err(VerifyError::CleanupEntryType {
                    func: fi,
                    pc,
                    what: "the disposer's return type has no closed instance in the module",
                });
            }
            Ok(Some(h.fallible))
        }
        _ => Ok(None),
    }
}

/// The cleanup-shape analysis of one function (v6): a forward dataflow over the reachable instructions whose state is
/// the interned sequence of registered entry kinds. The lattice is flat — two paths reaching one instruction must
/// carry the **identical** shape (`CleanupShapeMismatch`) — so every instruction has exactly one shape and every push
/// interns at most one node. A push beyond `max_cleanup_depth` is `CleanupDepthExceeded`; a `CleanupRun` on the empty
/// shape is `CleanupUnderflow`; a `Return` with a non-empty shape is `CleanupPendingAtReturn`. Every transfer and every
/// join edge is charged one unit of fixpoint work **before** it is performed. Returns the kind (`true` = fallible) of
/// the entry each `CleanupRun` removes.
fn cleanup_shapes(
    st: &FnStatic<'_>,
    reachable: &[bool],
    limits: &VerifyLimits,
    work: &mut u64,
) -> Result<HashMap<usize, bool>, VerifyError> {
    let code = &st.func.code;
    let fi = st.fi;
    // Interned shapes: node 0 is the empty shape; node k = (parent, fallible, depth).
    let mut nodes: Vec<(u32, bool, u32)> = vec![(0, false, 0)];
    let mut interned: HashMap<(u32, bool), u32> = HashMap::new();
    let mut at: Vec<Option<u32>> = vec![None; code.len()];
    let mut runs = HashMap::new();
    if code.is_empty()
        || !code.iter().any(|i| {
            matches!(
                i,
                Instr::CleanupPushClosure { .. }
                    | Instr::CleanupPushDispose { .. }
                    | Instr::CleanupRun { .. }
            )
        })
    {
        return Ok(runs); // no cleanup instruction: every shape is empty
    }
    let charge = |work: &mut u64| -> Result<(), VerifyError> {
        *work = work.saturating_add(1);
        if *work > limits.max_fixpoint_work {
            return Err(VerifyError::ResourceLimitExceeded {
                what: "cleanup-shape analysis work",
            });
        }
        Ok(())
    };
    at[0] = Some(0);
    let mut stack = vec![0usize];
    while let Some(pc) = stack.pop() {
        let shape = at[pc].expect("a queued instruction has a shape");
        let pcu = pc as u32;
        charge(work)?;
        let instr = &code[pc];
        let out = if let Some(fallible) = push_kind(st, instr, pcu)? {
            let depth = nodes[shape as usize].2 + 1;
            if depth > limits.max_cleanup_depth {
                return Err(VerifyError::CleanupDepthExceeded { func: fi, pc: pcu });
            }
            match interned.get(&(shape, fallible)) {
                Some(&n) => n,
                None => {
                    let n = nodes.len() as u32;
                    nodes.push((shape, fallible, depth));
                    interned.insert((shape, fallible), n);
                    n
                }
            }
        } else if let Instr::CleanupRun { .. } = instr {
            if shape == 0 {
                return Err(VerifyError::CleanupUnderflow { func: fi, pc: pcu });
            }
            let (parent, fallible, _) = nodes[shape as usize];
            runs.insert(pc, fallible);
            parent
        } else if let Instr::Return { .. } = instr {
            if shape != 0 {
                return Err(VerifyError::CleanupPendingAtReturn { func: fi, pc: pcu });
            }
            shape
        } else {
            shape
        };
        for s in successors(instr, pc) {
            if s >= code.len() || !reachable[s] {
                continue;
            }
            charge(work)?;
            match at[s] {
                None => {
                    at[s] = Some(out);
                    stack.push(s);
                }
                Some(existing) if existing != out => {
                    return Err(VerifyError::CleanupShapeMismatch {
                        func: fi,
                        pc: s as u32,
                    })
                }
                Some(_) => {}
            }
        }
    }
    Ok(runs)
}

/// The index of the type definition marked with intrinsic `k`, if the module has one.
fn intrinsic_def(defs: &[TypeDef], k: crate::Intrinsic) -> Option<u32> {
    defs.iter()
        .position(|d| matches!(d, TypeDef::Enum { intrinsic: Some(i), .. } if *i == k))
        .map(|i| i as u32)
}

/// Validates the native catalog (v6). Every return leaf is module-independent (`Composite`/`Func`/`Cell` identities
/// are module-relative and never a native contract) and a `Handle` leaf names a declared handle type. Every handle
/// type's disposer is a declared native taking exactly one argument and returning `Unit` (infallible) or
/// `Result<Unit, Error>` (fallible), as its declared fallibility says.
/// Well-formedness of the parametric signatures (format v8), before any module is verified: one per native at most;
/// fixed arity equal to the parameter count; leaves are primitives, the prelude `Error` or a declared opaque value type
/// (never a handle); patterns
/// nest at most 4 deep; every type parameter is bound inside a collection parameter (so it never binds a bare argument
/// such as a handle) and every one in the return occurs in a parameter (the return is derivable); `Option` and
/// `Result` only in the return, and the error of a `Result` is the prelude `Error`.
fn check_param_sigs(natives: &NativeRegistry) -> Result<(), VerifyError> {
    let bad = |what| Err(VerifyError::NativeCatalogMalformed { what });
    if natives.param_sigs.len() > natives.len() {
        return bad("parametric signatures for natives that do not exist");
    }
    // A bitset over every possible type-parameter index (`TParam` holds a `u8`): no allocation per signature, no cap.
    struct Seen {
        n: usize,
        /// The number of value types the catalog declares (an opaque value leaf names one of them).
        n_values: usize,
        bound_in_coll: [u64; 4],
        out_of_range: bool,
    }
    fn walk(t: &NTy, depth: u32, in_coll: bool, ret: bool, seen: &mut Seen) -> bool {
        if depth > 4 {
            return false;
        }
        match t {
            NTy::Leaf(ValTy::Opaque(id)) => usize::from(*id) < seen.n_values,
            NTy::Leaf(v) => matches!(
                v,
                ValTy::Int | ValTy::Float | ValTy::Bool | ValTy::Str | ValTy::Unit | ValTy::Error
            ),
            NTy::TParam(k) => {
                if usize::from(*k) >= seen.n {
                    seen.out_of_range = true;
                } else if in_coll && !ret {
                    seen.bound_in_coll[usize::from(*k >> 6)] |= 1 << (*k & 63);
                }
                true
            }
            NTy::Coll(c, args) => {
                args.len() == c.arity() && args.iter().all(|a| walk(a, depth + 1, true, ret, seen))
            }
            NTy::Option(a) => ret && walk(a, depth + 1, in_coll, ret, seen),
            NTy::Result(a, e) => {
                ret && matches!(**e, NTy::Leaf(ValTy::Error))
                    && walk(a, depth + 1, in_coll, ret, seen)
            }
        }
    }
    for (i, ps) in natives.param_sigs.iter().enumerate() {
        let Some(ps) = ps else { continue };
        match natives.get(i).map(|s| s.arity) {
            Some(NativeArity::Fixed(n)) if usize::from(n) == ps.params.len() => {}
            _ => return bad("a parametric native's arity differs from its parameter patterns"),
        }
        let n = ps.tparams.len();
        let mut seen = Seen {
            n,
            n_values: natives.value_type_count(),
            bound_in_coll: [0; 4],
            out_of_range: false,
        };
        for p in &ps.params {
            if !walk(p, 0, false, false, &mut seen) {
                return bad("a parametric native's parameter pattern is malformed");
            }
        }
        if !walk(&ps.ret, 0, false, true, &mut seen) {
            return bad("a parametric native's return pattern is malformed");
        }
        // Every declared type parameter must be bound (more than 256 can never all be: a `TParam` names at most 256).
        let all_bound =
            (0..n).all(|k| k < 256 && seen.bound_in_coll[k >> 6] & (1 << (k & 63)) != 0);
        if !all_bound {
            return bad("a type parameter is not bound inside a collection parameter");
        }
        if seen.out_of_range {
            return bad("a type parameter index is out of range");
        }
    }
    Ok(())
}

/// The catalog's opaque value types (format v13): one identity per type, none repeated; at most a `u16` id's worth;
/// capabilities without reserved bits and only those the VM implements for opaque values (`Equatable`, `Printable`):
/// declaring `Hashable` or `Comparable` would let the verifier accept a map key, set element or ordering the runtime
/// cannot perform, so it is refused here, before any module-dependent work.
fn check_value_types(natives: &NativeRegistry) -> Result<(), VerifyError> {
    let bad = |what| Err(VerifyError::NativeCatalogMalformed { what });
    if natives.value_type_ids.len() != natives.value_types.len() {
        return bad("the identities do not list every value type");
    }
    if natives.value_types.len() > usize::from(u16::MAX) + 1 {
        return bad("more value types than a u16 id can name");
    }
    let mut seen = std::collections::HashSet::with_capacity(natives.value_type_ids.len());
    if !natives
        .value_type_ids
        .iter()
        .all(|id| seen.insert(id.name.as_str()))
    {
        return bad("two value types have the same identity name");
    }
    let supported = crate::CapabilityBits::EQUATABLE.union(crate::CapabilityBits::PRINTABLE);
    if natives.value_types.iter().any(|c| !supported.contains(*c)) {
        return bad(
            "a value type declares a capability the VM does not implement for opaque values",
        );
    }
    Ok(())
}

fn check_native_catalog(natives: &NativeRegistry) -> Result<(), VerifyError> {
    // Format v13: one identity per native and per handle type, none repeated (an identity denotes one operation).
    if natives.ids.len() != natives.len() || natives.handle_ids.len() != natives.handle_type_count()
    {
        return Err(VerifyError::NativeCatalogMalformed {
            what: "the identities do not list every native and handle type",
        });
    }
    let mut seen = std::collections::HashSet::with_capacity(natives.ids.len());
    if !natives.ids.iter().all(|id| seen.insert(id.name.as_str())) {
        return Err(VerifyError::NativeCatalogMalformed {
            what: "two natives have the same identity name",
        });
    }
    seen.clear();
    if !natives
        .handle_ids
        .iter()
        .all(|id| seen.insert(id.name.as_str()))
    {
        return Err(VerifyError::NativeCatalogMalformed {
            what: "two handle types have the same identity name",
        });
    }
    let n_handles = natives.handle_type_count();
    if n_handles > usize::from(u16::MAX) + 1 {
        return Err(VerifyError::NativeCatalogMalformed {
            what: "more handle types than a u16 id can name",
        });
    }
    check_value_types(natives)?;
    let n_values = natives.value_type_count();
    let leaf_ok = |v: ValTy| match v {
        ValTy::Int | ValTy::Float | ValTy::Bool | ValTy::Str | ValTy::Unit | ValTy::Error => true,
        ValTy::Handle(id) => usize::from(id) < n_handles,
        ValTy::Opaque(id) => usize::from(id) < n_values,
        ValTy::Composite(_)
        | ValTy::Func(_)
        | ValTy::Coll(_)
        | ValTy::CollKind(_)
        | ValTy::Cell => false,
    };
    for i in 0..natives.len() {
        let Some(sig) = natives.get(i) else { continue };
        let ok = match sig.ret {
            NativeRet::Val(v) | NativeRet::Option(v) => leaf_ok(v),
            NativeRet::Result(a, b) => leaf_ok(a) && leaf_ok(b),
        };
        if !ok {
            return Err(VerifyError::NativeCatalogMalformed {
                what: "a native return leaf is module-relative or names an undeclared handle type",
            });
        }
    }
    check_param_sigs(natives)?;
    if let Some(params) = &natives.params {
        if params.len() != natives.len() {
            return Err(VerifyError::NativeCatalogMalformed {
                what: "the parameter types do not list every native",
            });
        }
        for (i, ps) in params.iter().enumerate() {
            // A parametric native's parameters are its patterns (checked above); it lists no leaf types.
            if natives.param_sig(i).is_some() {
                if !ps.is_empty() {
                    return Err(VerifyError::NativeCatalogMalformed {
                        what: "a parametric native also lists leaf parameter types",
                    });
                }
                continue;
            }
            let n = match natives.get(i).map(|s| s.arity) {
                Some(NativeArity::Fixed(n) | NativeArity::AtLeast(n)) => usize::from(n),
                None => 0,
            };
            if ps.len() != n || !ps.iter().all(|v| leaf_ok(*v)) {
                return Err(VerifyError::NativeCatalogMalformed {
                    what:
                        "a native's parameter types do not match its arity or are module-relative",
                });
            }
        }
    }
    for id in 0..n_handles {
        let Some(h) = natives.handle_type(id as u16) else {
            continue;
        };
        let sig = natives
            .get(h.disposer as usize)
            .ok_or(VerifyError::NativeCatalogMalformed {
                what: "a handle type's disposer is not a declared native",
            })?;
        let expected = if h.fallible {
            NativeRet::Result(ValTy::Unit, ValTy::Error)
        } else {
            NativeRet::Val(ValTy::Unit)
        };
        let param_ok = natives
            .param_types(h.disposer as usize)
            .is_none_or(|ps| ps == [ValTy::Handle(id as u16)]);
        if sig.arity != NativeArity::Fixed(1) || sig.ret != expected || !param_ok {
            return Err(VerifyError::NativeCatalogMalformed {
                what: "a handle type's disposer does not take one argument and return Unit or Result<Unit, Error> \
                       as its fallibility declares",
            });
        }
    }
    Ok(())
}

/// Checks every intrinsic marker (v6): `Option` is exactly `enum Option<T> { None, Some(T) }` and `Result` exactly
/// `enum Result<T, E> { Ok(T), Err(E) }` (unbounded parameters, these variant names, payloads and order), and each
/// marker occurs at most once.
fn check_intrinsics(defs: &[TypeDef]) -> Result<(), VerifyError> {
    let mut seen = [false; 2];
    for d in defs {
        let TypeDef::Enum {
            params,
            variants,
            intrinsic: Some(k),
            ..
        } = d
        else {
            continue;
        };
        let (slot, expected): (usize, &[(&str, &[u16])]) = match k {
            crate::Intrinsic::Option => (0, &[("None", &[]), ("Some", &[0])]),
            crate::Intrinsic::Result => (1, &[("Ok", &[0]), ("Err", &[1])]),
        };
        if seen[slot] {
            return Err(VerifyError::IntrinsicMalformed {
                what: "an intrinsic marker occurs twice",
            });
        }
        seen[slot] = true;
        let n_params = if slot == 0 { 1 } else { 2 };
        let shape_ok = params.len() == n_params
            && params.iter().all(|c| c.is_empty())
            && variants.len() == expected.len()
            && variants.iter().zip(expected).all(|(v, (name, slots))| {
                v.name == *name
                    && v.payloads.len() == slots.len()
                    && v.payloads
                        .iter()
                        .zip(slots.iter())
                        .all(|(p, k)| *p == TypeExpr::Param(*k))
            });
        if !shape_ok {
            return Err(VerifyError::IntrinsicMalformed {
                what: "an intrinsic definition does not have its exact shape",
            });
        }
    }
    Ok(())
}

/// Whether an open type expression mentions a handle anywhere (bounded by the validated L4 depth).
fn mentions_handle(t: &TypeExpr) -> bool {
    match t {
        TypeExpr::Prim(p) => p.is_handle(),
        TypeExpr::Param(_) => false,
        TypeExpr::App { args, .. } | TypeExpr::Coll { args, .. } => {
            args.iter().any(mentions_handle)
        }
        TypeExpr::Func { params, ret } => {
            params.iter().any(mentions_handle) || mentions_handle(ret)
        }
    }
}

/// Transitive handle confinement (v6). A value type is handle-bearing if a handle can be reached from a value of it:
/// a handle, or a closed instance with a handle-bearing argument. A function type is not handle-bearing — its exact
/// handle parameters are borrows — but one with a handle-bearing result or a handle-bearing non-handle parameter is
/// rejected. Closed entries are judged by that flag: allowed are the handle, exactly the acquisition wrappers
/// `Option<Handle>` / `Result<Handle, Error>` of the intrinsic definitions (registers only) and every entry that is
/// not handle-bearing (including `fn(Handle) -> Unit` and composites of it). Declarative positions reject any type
/// that mentions a handle at all (`fn(Handle)` included): user definition slots, function return types, function
/// parameters other than exactly a handle, open tables, capture slots, and type arguments of calls, function values,
/// closures and cleanup closures. Constructions and cells of handle-bearing types are rejected (cells also need
/// function-free elements, checked separately). Precondition: the serialized closed table and every construction index
/// are structurally valid; an index that is nevertheless unresolvable is treated as handle-bearing (fail closed).
fn check_confinement(module: &BytecodeModule) -> Result<(), VerifyError> {
    let defs = &module.type_defs;
    let option = intrinsic_def(defs, crate::Intrinsic::Option);
    let result = intrinsic_def(defs, crate::Intrinsic::Result);
    let reject = |what| Err(VerifyError::HandleConfinement { what });
    for d in defs {
        for t in crate::verify_generic::slots(d) {
            if mentions_handle(t) {
                return reject("a type definition mentions a handle");
            }
        }
    }
    // Handle-bearing flags of the serialized closed entries, in table (topological) order.
    let mut hb = Vec::with_capacity(module.closed.len());
    for e in &module.closed {
        let arg_hb = |a: &ClosedArg| match a {
            ClosedArg::Prim(p) => p.is_handle(),
            ClosedArg::Ref(j) => hb.get(*j as usize).copied().unwrap_or(true),
        };
        let (bearing, is_wrapper) = match e {
            ClosedEntry::Instance(i) => {
                let bearing = i.args.iter().any(arg_hb);
                let is_wrapper = match i.args.as_slice() {
                    [ClosedArg::Prim(h)] => h.is_handle() && Some(i.base) == option,
                    [ClosedArg::Prim(h), ClosedArg::Prim(crate::PrimTy::Error)] => {
                        h.is_handle() && Some(i.base) == result
                    }
                    _ => false,
                };
                (bearing, is_wrapper)
            }
            ClosedEntry::Func(f) => {
                // A function type may take a handle (a borrow) but neither a wrapper nor any handle in its result.
                let bad_param = f
                    .params
                    .iter()
                    .any(|a| matches!(a, ClosedArg::Ref(_)) && arg_hb(a));
                if bad_param || arg_hb(&f.ret) {
                    return reject("a function type carries a handle-bearing value other than a handle parameter");
                }
                (false, false)
            }
            // Collections may not hold handle-bearing values in A5 (handle confinement extends to their arguments).
            ClosedEntry::Coll(c) => {
                if c.args.iter().any(arg_hb) {
                    return reject("a collection type argument is handle-bearing");
                }
                (false, false)
            }
        };
        if bearing && !is_wrapper {
            return reject("a closed type contains a handle outside an acquisition wrapper");
        }
        hb.push(bearing);
    }
    for f in &module.functions {
        for p in &f.params_ty {
            if mentions_handle(p) && !matches!(p, TypeExpr::Prim(h) if h.is_handle()) {
                return reject("a function parameter type contains a handle inside another type");
            }
        }
        if mentions_handle(&f.ret_ty) {
            return reject("a function returns a handle-bearing type");
        }
        if f.type_exprs.iter().any(mentions_handle) {
            return reject("an open type table mentions a handle");
        }
        if f.captures.iter().any(|c| mentions_handle(&c.ty)) {
            return reject("a capture slot holds a handle-bearing type");
        }
        for instr in &f.code {
            match instr {
                Instr::Call { targs, .. }
                | Instr::MakeFunc { targs, .. }
                | Instr::MakeClosure { targs, .. }
                | Instr::CleanupPushClosure { targs, .. }
                    if targs.iter().any(mentions_handle) =>
                {
                    return reject("a type argument mentions a handle");
                }
                Instr::NewRecord { ty, .. }
                | Instr::NewEnum { ty, .. }
                | Instr::CellNew { ty, .. } => {
                    let bearing = match ty {
                        TypeRef::Instance(i) => hb.get(*i as usize).copied().unwrap_or(true),
                        TypeRef::Open(e) => {
                            f.type_exprs.get(*e as usize).is_none_or(mentions_handle)
                        }
                    };
                    if bearing {
                        return reject("a construction or cell of a handle-bearing type");
                    }
                }
                _ => {}
            }
        }
    }
    Ok(())
}

/// Resolves every native's return contract against this module (v6): a leaf is itself; `Option`/`Result` is the
/// frozen closed instance of the module's intrinsic definition applied to the leaves, or `None` when the module holds
/// no such instance (a call of that native is then rejected). Each lookup is charged to L7 before it is made.
fn resolve_native_rets(
    module: &BytecodeModule,
    natives: &NativeRegistry,
    ids: &HashMap<ClosedEntry, u32>,
    budget: &mut Budget,
) -> Result<Vec<Option<ValTy>>, VerifyError> {
    let mut out = Vec::with_capacity(natives.len());
    for i in 0..natives.len() {
        let Some(sig) = natives.get(i) else {
            out.push(None);
            continue;
        };
        let (k, leaves) = match sig.ret {
            NativeRet::Val(v) => {
                out.push(Some(v));
                continue;
            }
            NativeRet::Option(a) => (crate::Intrinsic::Option, vec![a]),
            NativeRet::Result(a, b) => (crate::Intrinsic::Result, vec![a, b]),
        };
        budget.l7(1 + leaves.len() as u64)?;
        let resolved = match intrinsic_def(&module.type_defs, k) {
            Some(base) => {
                let mut args = Vec::with_capacity(leaves.len());
                let mut ok = true;
                for l in leaves {
                    match closed_arg_of(l) {
                        Ok(a) => args.push(a),
                        Err(_) => ok = false,
                    }
                }
                if ok {
                    ids.get(&ClosedEntry::Instance(InstanceEntry { base, args }))
                        .map(|id| ValTy::Composite(*id))
                } else {
                    None
                }
            }
            None => None,
        };
        out.push(resolved);
    }
    Ok(out)
}

/// The static type of a constant.
fn const_ty(c: &crate::Const) -> ValTy {
    match c {
        crate::Const::Int(_) => ValTy::Int,
        crate::Const::Float(_) => ValTy::Float,
        crate::Const::Str(_) => ValTy::Str,
        crate::Const::Bool(_) => ValTy::Bool,
        crate::Const::Unit => ValTy::Unit,
    }
}

// ---- (1) Structural validity ------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn check_structural(
    instr: &Instr,
    fi: u32,
    pc: u32,
    code_len: usize,
    nreg: u32,
    n_consts: usize,
    func_arities: &[u16],
    natives: &NativeRegistry,
    imports: &crate::Imports,
) -> Result<(), VerifyError> {
    // Every register operand must lie within the frame.
    for &r in &registers_of(instr) {
        if r >= nreg {
            return Err(VerifyError::RegisterOutOfFrame {
                func: fi,
                pc,
                reg: r,
                num_registers: nreg,
            });
        }
    }
    match *instr {
        Instr::LoadConst { k, .. } if !const_in_range(k, n_consts) => {
            return Err(VerifyError::ConstIndexOutOfRange { func: fi, pc });
        }
        Instr::CleanupPushDispose { ty, .. } if natives.handle_type(ty).is_none() => {
            return Err(VerifyError::CleanupEntryType {
                func: fi,
                pc,
                what: "disposal of a handle type the native catalog does not declare",
            });
        }
        Instr::CleanupPushDispose { ty, .. } if !imports.has_handle(ty) => {
            return Err(VerifyError::HandleNotImported { handle: ty });
        }
        Instr::Jump { target } if !offset_in_range(target, code_len) => {
            return Err(VerifyError::JumpTargetOutOfRange {
                func: fi,
                pc,
                target: target.0,
            });
        }
        Instr::JumpIfFalse { target, .. } if !offset_in_range(target, code_len) => {
            return Err(VerifyError::JumpTargetOutOfRange {
                func: fi,
                pc,
                target: target.0,
            });
        }
        Instr::Call {
            func: callee,
            base,
            argc,
            ..
        } => {
            if !func_in_range(callee, func_arities.len()) {
                return Err(VerifyError::FuncIndexOutOfRange { func: fi, pc });
            }
            let expected = func_arities[callee.0 as usize];
            if argc != expected {
                return Err(VerifyError::ArityMismatch {
                    func: fi,
                    pc,
                    expected: u32::from(expected),
                    found: u32::from(argc),
                });
            }
            check_arg_range(base.0, argc, nreg, fi, pc)?;
        }
        Instr::MakeFunc { func: callee, .. } | Instr::MakeClosure { func: callee, .. }
            if !func_in_range(callee, func_arities.len()) =>
        {
            return Err(VerifyError::FuncIndexOutOfRange { func: fi, pc });
        }
        Instr::CallIndirect { base, argc, .. } => {
            // The argument window must fit the frame; `base` is also the result register (checked with every
            // register operand above).
            check_arg_range(base.0, argc, nreg, fi, pc)?;
        }
        Instr::CallNative {
            native, base, argc, ..
        } => {
            match natives.get(native.0 as usize) {
                None => return Err(VerifyError::NativeIndexOutOfRange { func: fi, pc }),
                Some(sig) => check_native_arity(sig, argc, fi, pc)?,
            }
            if !imports.has_native(native.0) {
                return Err(VerifyError::NativeNotImported {
                    func: fi,
                    pc,
                    index: native.0,
                });
            }
            if natives.param_sig(native.0 as usize).is_some() {
                return Err(VerifyError::CollectionContract {
                    func: fi,
                    pc,
                    what: "a parametric native is called only with a typed native call",
                });
            }
            check_arg_range(base.0, argc, nreg, fi, pc)?;
        }
        // Format v8. A collection window holds at least one entry and fits the frame (a map's second half is checked
        // with its type); an iteration state window is three registers that the destinations stay out of.
        Instr::CollExtend { base, count, .. } => {
            if count == 0 {
                return Err(VerifyError::CollectionContract {
                    func: fi,
                    pc,
                    what: "an extension appends at least one entry",
                });
            }
            check_arg_range(base.0, count, nreg, fi, pc)?;
        }
        Instr::IterInit { state, .. } => check_arg_range(state.0, 3, nreg, fi, pc)?,
        Instr::IterNext {
            state,
            dst,
            dst2,
            exit,
        } => {
            check_arg_range(state.0, 3, nreg, fi, pc)?;
            if !offset_in_range(exit, code_len) {
                return Err(VerifyError::JumpTargetOutOfRange {
                    func: fi,
                    pc,
                    target: exit.0,
                });
            }
            let in_state = |r: crate::Reg| r.0 >= state.0 && r.0 - state.0 < 3;
            if in_state(dst) || dst2.is_some_and(in_state) || dst2 == Some(dst) {
                return Err(VerifyError::CollectionContract {
                    func: fi,
                    pc,
                    what: "iteration destinations overlap each other or the state window",
                });
            }
        }
        // Format 12: the typed map index write's value type is an inline scalar.
        Instr::MapSetInt { val, .. } if !crate::map_match_val_ok(val) => {
            return Err(VerifyError::CollectionContract {
                func: fi,
                pc,
                what: "map index write value type is not an inline scalar",
            });
        }
        // Format 11: the `none` target is in range, the value type is an inline scalar, and the destination is neither operand.
        Instr::MapMatch {
            map,
            key,
            dst,
            val,
            none,
            ..
        } => {
            // (Every register operand was checked against the frame above, through `registers_of`.)
            if !offset_in_range(none, code_len) {
                return Err(VerifyError::JumpTargetOutOfRange {
                    func: fi,
                    pc,
                    target: none.0,
                });
            }
            if !crate::map_match_val_ok(val) {
                return Err(VerifyError::CollectionContract {
                    func: fi,
                    pc,
                    what: "map match value type is not an inline scalar",
                });
            }
            if dst.is_some_and(|d| d == map || d == key) {
                return Err(VerifyError::CollectionContract {
                    func: fi,
                    pc,
                    what: "map match destination overlaps an operand",
                });
            }
        }
        Instr::CallNativeT {
            native, base, argc, ..
        } => {
            match natives.get(native.0 as usize) {
                None => return Err(VerifyError::NativeIndexOutOfRange { func: fi, pc }),
                Some(sig) => check_native_arity(sig, argc, fi, pc)?,
            }
            if !imports.has_native(native.0) {
                return Err(VerifyError::NativeNotImported {
                    func: fi,
                    pc,
                    index: native.0,
                });
            }
            check_arg_range(base.0, argc, nreg, fi, pc)?;
        }
        _ => {}
    }
    Ok(())
}

/// Validates a call's argument window `[base, base + argc)` with 64-bit arithmetic so the sum
/// cannot wrap, and requires it to fit within the frame.
fn check_arg_range(base: u32, argc: u16, nreg: u32, fi: u32, pc: u32) -> Result<(), VerifyError> {
    let end = u64::from(base) + u64::from(argc);
    if end > u64::from(nreg) {
        return Err(VerifyError::ArgRangeOutOfFrame { func: fi, pc });
    }
    Ok(())
}

fn check_native_arity(sig: &NativeSig, argc: u16, fi: u32, pc: u32) -> Result<(), VerifyError> {
    let ok = match sig.arity {
        NativeArity::Fixed(n) => argc == n,
        NativeArity::AtLeast(min) => argc >= min,
    };
    if ok {
        Ok(())
    } else {
        let expected = match sig.arity {
            NativeArity::Fixed(n) => u32::from(n),
            NativeArity::AtLeast(min) => u32::from(min),
        };
        Err(VerifyError::ArityMismatch {
            func: fi,
            pc,
            expected,
            found: u32::from(argc),
        })
    }
}

// ---- (2) Control-flow analysis ----------------------------------------------------------

/// Successor instruction indices of `pc`. `Return` terminates (no successors); `Jump` goes to its
/// target; `JumpIfFalse` branches to the fallthrough and the target; everything else falls through.
/// A successor equal to `code_len` denotes an (invalid) fallthrough past the end.
/// The register an instruction defines (written as a whole value), if any — for the call-window rule. An instruction
/// that writes a register but is missing here only makes the rule more conservative; one listed here that does not
/// define its register would be unsound. The match is exhaustive (a new instruction must be classified), and in debug
/// builds every verified instruction is checked against the type analysis's own write (`transfer_write`).
fn defined_register(instr: &Instr) -> Option<u32> {
    match instr {
        Instr::LoadConst { dst, .. }
        | Instr::Move { dst, .. }
        | Instr::IntArith { dst, .. }
        | Instr::IntBits { dst, .. }
        | Instr::FloatArith { dst, .. }
        | Instr::NegInt { dst, .. }
        | Instr::NegFloat { dst, .. }
        | Instr::Not { dst, .. }
        | Instr::IntCmp { dst, .. }
        | Instr::FloatCmp { dst, .. }
        | Instr::BoolEq { dst, .. }
        | Instr::StrEq { dst, .. }
        | Instr::Call { dst, .. }
        | Instr::CallNative { dst, .. }
        | Instr::NewRecord { dst, .. }
        | Instr::GetField { dst, .. }
        | Instr::NewEnum { dst, .. }
        | Instr::GetTag { dst, .. }
        | Instr::GetPayload { dst, .. }
        | Instr::CompositeEq { dst, .. }
        | Instr::ValueEq { dst, .. }
        | Instr::ValueCmp { dst, .. }
        | Instr::MakeFunc { dst, .. }
        | Instr::MakeClosure { dst, .. }
        | Instr::GetCapture { dst, .. }
        | Instr::UpvalOpen { dst, .. }
        | Instr::GetUpval { dst, .. }
        | Instr::CellNew { dst, .. }
        | Instr::CellGet { dst, .. }
        | Instr::LoadSelf { dst }
        | Instr::CleanupRun { dst, .. }
        | Instr::ErrAppend { dst, .. }
        | Instr::CollNew { dst, .. }
        | Instr::IndexGet { dst, .. }
        | Instr::CollKey { dst, .. }
        | Instr::Len { dst, .. }
        | Instr::MakeWeak { dst, .. }
        | Instr::Upgrade { dst, .. }
        | Instr::CallNativeT { dst, .. } => Some(dst.0),
        // The first register of the state window (the other two: [`defined_registers`]).
        Instr::IterInit { state, .. } => Some(state.0),
        // The result of an indirect call lands in its window base.
        Instr::CallIndirect { base, .. } => Some(base.0),
        Instr::Jump { .. }
        | Instr::JumpIfFalse { .. }
        | Instr::Return { .. }
        | Instr::SetField { .. }
        | Instr::MatchDispatch { .. }
        | Instr::CellSet { .. }
        | Instr::UpvalClose { .. }
        | Instr::SetUpval { .. }
        | Instr::CleanupPushClosure { .. }
        | Instr::CleanupPushDispose { .. }
        | Instr::CollExtend { .. }
        | Instr::IndexSet { .. }
        | Instr::IterNext { .. }
        | Instr::MapMatch { .. }
        | Instr::MapSetInt { .. } => None,
    }
}

/// Every register an instruction writes on its fall-through edge, for the call-window rule: [`defined_register`] plus
/// the rest of an `IterInit` state window. (`IterNext` writes its destinations on one edge only and is listed as
/// defining nothing: conservative.)
fn defined_registers(instr: &Instr) -> [Option<u32>; 3] {
    match instr {
        Instr::IterInit { state, .. } => [
            Some(state.0),
            state.0.checked_add(1),
            state.0.checked_add(2),
        ],
        _ => [defined_register(instr), None, None],
    }
}

/// The argument-window base of a call that invalidates its caller's registers (v7): `Call` and `CallIndirect` (a
/// native call does not push a frame and invalidates nothing).
fn invalidating_call_base(instr: &Instr) -> Option<u32> {
    match instr {
        Instr::Call { base, .. } | Instr::CallIndirect { base, .. } => Some(base.0),
        _ => None,
    }
}

/// v7 call-window rule: rejects a read of a caller register that a call invalidated ([`VerifyError::ReadAfterCallWindow`]).
///
/// **Analysis.** A forward must-analysis over the function's reachable code, by basic blocks like the existing dataflow:
/// a state is stored only at block leaders and carried **in place** through the block. The abstract state is
/// `(floor, revived)` and stands for the set of registers still valid: every register below `floor` (a `u64`; `2^32` =
/// no call yet, above every register index) plus the registers in `revived` (sorted, distinct, each `>= floor`, each
/// defined by some instruction). Transfer: the reads are checked against the state; a call with base `b` sets
/// `floor = min(floor, b)` and drops the revived registers `>= b` (a truncation at the partition point); then a defined
/// register at or above the floor is revived (a sorted insert). Join at a leader: the intersection of the two valid sets
/// — `floor = min`, and a register is kept if it is valid on both sides. The valid set at each leader only shrinks, so
/// the worklist terminates: each change lowers the floor (to one of at most `C + 1` values, `C` the number of calls) or
/// removes a revived register (at most `D` per floor, `D` the number of distinct defined registers).
///
/// **Cost** — the type dataflow's class. Stored states share structure (see [`call_window_rule`]): adopting a state
/// and starting a block cost `O(1)`; reads, calls and redefinitions cost `O(log D)`; a new register above the set is an
/// append; a block that changed its tail stores it (at most [`crate::regmap::FLATTEN_AFTER`] entries) or flattens it
/// with the prefix into a new base, as `RegMap` flattens its chains; a definition inside the set and a changing join
/// cost the elements they rebuild.
///
/// **Resources** (all charged **before** the work or allocation they pay for; exceeding one is the controlled
/// [`VerifyError::ResourceLimitExceeded`], an allocation failure the same error with `what` = allocation):
/// - work, on the caller's **module-wide** counter `work` against `max_fixpoint_work` (shared with the fixpoint and the
///   read/type pass): `1` per instruction for the leader pass; `1` per block visit; per instruction `1`, plus per read
///   `1 + ceil(log2(len + 1))`, plus for a call and for a revived definition `1 + ceil(log2(len + 1))`; copying a shared
///   tail before its first change, storing an owned tail, flattening, and rebuilding for a definition inside the set:
///   one unit per element copied; per block-end successor `1` (adoption, shared) or `1 + 2 * in + out` (join: merge and
///   comparison);
/// - state, per function against `max_state_entries`, in the existing unit (`size_of::<(u32, AbsTy)>()` bytes per
///   entry), from the **capacity in bytes**: the per-instruction tables (slots, leader flags, worklist, membership) up
///   front; every vector stored in the arena (tails, flattened and rebuilt bases, join results) and the arena's spine,
///   **cumulatively** (the arena never frees, so the count is exactly what the rule holds); the block's owned tail and
///   a join's or a rebuild's buffer, which coexist, checked on top before they are allocated.
///
/// Every allocation is `try_reserve_exact`; no operand or successor list is allocated (visitors). The work bound is
/// `max_fixpoint_work` for the whole module and the bytes this rule holds at once are at most its cumulative count,
/// `<= max_state_entries` units per function.
fn check_call_window_rule(
    f: &FunctionChunk,
    fi: u32,
    widths: &[u8],
    limits: &VerifyLimits,
    work: &mut u64,
) -> Result<(), VerifyError> {
    call_window_rule_with(f, fi, widths, limits, work).map(|_| ())
}

/// The call-window rule's state measurements, in units: the peak (stored + the temporaries checked on top) and the
/// final cumulative stored count.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CwStats {
    peak: u64,
    stored: u64,
}

/// The call-window rule's work for a module **without calls** (test oracle, derived from the documented charges, not
/// by running the rule): every state is `(no call, [])`, so `1` per instruction for the leader pass, and each reachable
/// block is visited exactly once (a join of equal states changes nothing) at `1` (the empty copy), then `1 + reads` per
/// instruction (an empty search costs nothing extra) and `1` per successor edge leaving the block.
#[cfg(test)]
fn call_free_call_window_work(m: &BytecodeModule) -> u64 {
    let mut total = 0;
    for f in &m.functions {
        let n = f.code.len();
        if n == 0 {
            continue;
        }
        total += n as u64;
        // Leaders: the entry, every target of a control instruction, every instruction after one.
        let mut leader = vec![false; n];
        leader[0] = true;
        for (pc, i) in f.code.iter().enumerate() {
            if is_control(i) {
                for s in successors(i, pc) {
                    if s < n {
                        leader[s] = true;
                    }
                }
                if pc + 1 < n {
                    leader[pc + 1] = true;
                }
            }
        }
        let mut seen = vec![false; n];
        let mut stack = vec![0usize];
        while let Some(l) = stack.pop() {
            if l >= n || seen[l] {
                continue;
            }
            seen[l] = true;
            total += 1;
            let mut pc = l;
            loop {
                let i = &f.code[pc];
                assert!(
                    invalidating_call_base(i).is_none(),
                    "oracle is for call-free modules"
                );
                total += 1 + all_reads(i, 2).len() as u64;
                let succ = successors(i, pc);
                let ends = succ.len() != 1 || succ[0] != pc + 1 || pc + 1 >= n || leader[pc + 1];
                if ends {
                    for s in succ {
                        if s < n {
                            total += 1;
                            stack.push(s);
                        }
                    }
                    break;
                }
                pc += 1;
            }
        }
    }
    total
}

#[cfg(test)]
thread_local! {
    /// Test-only failure injection for the call-window rule's reservations: `Some(k)` makes the `k`-th reservation
    /// from now (0-based) fail as an allocation failure would.
    static CW_FAIL_AT: std::cell::Cell<Option<u64>> = const { std::cell::Cell::new(None) };
}

/// One fallible exact reservation of the call-window rule (`try_reserve_exact`; under test, subject to
/// [`CW_FAIL_AT`]).
fn cw_reserve<T>(v: &mut Vec<T>, n: usize) -> Result<(), ()> {
    #[cfg(test)]
    {
        let fail = CW_FAIL_AT.with(|c| match c.get() {
            Some(0) => {
                c.set(None);
                true
            }
            Some(k) => {
                c.set(Some(k - 1));
                false
            }
            None => false,
        });
        if fail {
            return Err(());
        }
    }
    v.try_reserve_exact(n).map_err(|_| ())
}

/// The positive boundary evidence's work charge (test oracle): one unit per 64-bit word of the module's flat bitset
/// (`ceil(total instructions / 64)`) plus one per function, charged once before the functions are verified.
#[cfg(test)]
fn evidence_words(m: &BytecodeModule) -> u64 {
    let total: u64 = m.functions.iter().map(|f| f.code.len() as u64).sum();
    // Two bitsets (boundary, scalar Move) plus one start per function.
    2 * total.div_ceil(64) + m.functions.len() as u64
}

/// The rule's implementation; returns its state measurements, for tests and measurement.
///
/// **Representation (structural sharing, like the type dataflow's `RegMap`).** Every stored revived set is a view over
/// immutable vectors held in one per-function arena: a sorted *base* prefix `arena[base][..plen]` plus a short sorted
/// *tail* `arena[tail][..tlen]` whose every element is above the prefix. A stored state is five integers, so adopting a
/// state into a successor and starting a block from it cost `O(1)`; nothing is copied until a block actually changes the
/// set. The working state borrows its leader's vectors and changes them lazily: a call that removes registers shortens
/// the view (`O(log)`; no copy when only the prefix shrinks), a definition above the set appends to an owned tail (the
/// shared tail, at most [`crate::regmap::FLATTEN_AFTER`] entries, is copied on its first change), a definition inside
/// the set rebuilds the set into a new base (charged per element, as the dataflow charges a shifting write). At the end
/// of a block an owned tail is stored: as a new tail if it is short, otherwise flattened with the prefix into a new base
/// — the same chain-then-flatten policy as `RegMap`. A join merges both views into a new base when the set changes.
#[allow(clippy::too_many_lines)]
/// [`call_window_rule_with`] without recorded extension widths (every `CollExtend` window map-sized: never fewer
/// registers than it may read). Used by the rule's own tests.
#[cfg(test)]
fn call_window_rule(
    f: &FunctionChunk,
    fi: u32,
    limits: &VerifyLimits,
    work: &mut u64,
) -> Result<CwStats, VerifyError> {
    call_window_rule_with(f, fi, &[], limits, work)
}

/// The most instructions [`register_dead_from`] visits for one query.
pub const DEAD_REG_MAX_VISITS: usize = 64;
/// The most work units one [`register_dead_from`] query spends: one per instruction visited, per register read
/// examined and per successor pushed. A fixed bound, so the work of one query is constant whatever the code holds
/// (call windows and match arms can each name up to 2^16 registers or targets).
pub const DEAD_REG_MAX_WORK: u64 = 512;

/// The most successors one instruction can push before the work bound is checked again: the stack holds at most
/// `DEAD_REG_MAX_VISITS` entries (a push beyond it ends the query), so one instruction's successor loop pushes at most
/// that many.
pub const DEAD_REG_MAX_OVERSHOOT: u64 = DEAD_REG_MAX_VISITS as u64;

/// An upper bound of ALL the work one [`register_dead_from`] query does, in preparation-budget units (c14 proof):
/// - counted work: each visited instruction, read examined and successor pushed adds one unit; the bound is checked at
///   each read and after each instruction's successors, so the count passes `DEAD_REG_MAX_WORK` by at most one
///   instruction's pushes: counted <= `DEAD_REG_MAX_WORK + DEAD_REG_MAX_OVERSHOOT`;
/// - pops: each pop removes an entry pushed earlier (or the start), so pops <= pushes + 1 <= counted + 1, duplicates
///   included (a target pushed by several predecessors or around a cycle is popped once per push);
/// - visited scans: each pop scans `visited[..nvisited]` (at most `DEAD_REG_MAX_VISITS` comparisons) BEFORE a duplicate
///   is discarded, so scans <= (counted + 1) * `DEAD_REG_MAX_VISITS`.
///
/// Total <= counted + pops + scans. The test hook `dead_reg_query_ops` counts these operations exactly and the tests
/// check adversarial shapes (convergence, cycles, many edges to one target, a wide dispatch) stay below this bound.
pub const DEAD_REG_QUERY_UNITS: u64 = {
    let counted = DEAD_REG_MAX_WORK + DEAD_REG_MAX_OVERSHOOT;
    counted + (counted + 1) + (counted + 1) * DEAD_REG_MAX_VISITS as u64
};

#[cfg(test)]
thread_local! {
    static DEAD_REG_OPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Test hook: the operations (counted work + pops + visited comparisons) of the last `register_dead_from` query on
/// this thread.
#[cfg(test)]
fn dead_reg_query_ops() -> u64 {
    DEAD_REG_OPS.with(std::cell::Cell::get)
}

/// Load-time liveness query for a VM fusion (experimental): `Some(true)` when register `reg` is dead on entry to
/// instruction `start` of `code` — no path from `start` reads it before an instruction redefines it on that path.
/// It uses the verifier's own single definitions: the read set [`for_each_read`] (every `CollExtend` window map-sized,
/// a superset of the reads), the whole-value definitions [`defined_registers`] (counted only for instructions that are
/// not control transfers, a subset of the writes) and the successors [`for_each_successor`], so every approximation is
/// conservative. A bounded search over at most `max_visits` (capped at [`DEAD_REG_MAX_VISITS`]) distinct instructions
/// and at most [`DEAD_REG_MAX_WORK`] work units, without allocating: `None` when a bound is reached, the pending set
/// would overflow, a match has more arms than the bound or a successor lies outside the code — an incomplete analysis
/// is never a proof of deadness. `Some(false)` when a read is reachable.
#[must_use]
pub fn register_dead_from(
    code: &[Instr],
    start: usize,
    reg: u32,
    max_visits: usize,
) -> Option<bool> {
    let max_visits = max_visits.min(DEAD_REG_MAX_VISITS);
    let mut work = 0u64;
    let mut visited = [0usize; DEAD_REG_MAX_VISITS];
    let mut nvisited = 0usize;
    let mut stack = [0usize; DEAD_REG_MAX_VISITS];
    stack[0] = start;
    let mut sp = 1usize;
    #[cfg(test)]
    let mut ops = 0u64;
    let result = (|| {
        while sp > 0 {
            sp -= 1;
            let pc = stack[sp];
            #[cfg(test)]
            {
                ops += 1 + nvisited as u64;
            }
            if visited[..nvisited].contains(&pc) {
                continue;
            }
            if nvisited >= max_visits {
                return None;
            }
            visited[nvisited] = pc;
            nvisited += 1;
            let instr = code.get(pc)?;
            work += 1;
            // `Err(true)`: `reg` is read; `Err(false)`: the work bound is reached first.
            let reads = for_each_read::<bool>(instr, 2, &mut |r| {
                work += 1;
                if work > DEAD_REG_MAX_WORK {
                    Err(false)
                } else if r == reg {
                    Err(true)
                } else {
                    Ok(())
                }
            });
            match reads {
                Err(true) => return Some(false),
                Err(false) => return None,
                Ok(()) => {}
            }
            if !is_control(instr) && defined_registers(instr).contains(&Some(reg)) {
                continue;
            }
            if let Instr::MatchDispatch { arms, .. } = instr {
                if arms.len() >= DEAD_REG_MAX_VISITS {
                    return None;
                }
            }
            let mut overflow = false;
            for_each_successor(instr, pc, &mut |t| {
                work += 1;
                if sp < DEAD_REG_MAX_VISITS {
                    stack[sp] = t;
                    sp += 1;
                } else {
                    overflow = true;
                }
            });
            if overflow || work > DEAD_REG_MAX_WORK {
                return None;
            }
        }
        Some(true)
    })();
    #[cfg(test)]
    DEAD_REG_OPS.with(|c| c.set(ops + work));
    result
}

/// Whether an instruction transfers control other than to the next instruction only (it ends a basic block and its
/// targets start one): the jumps, a dispatch, a return, and an iteration step (fall through or exit).
fn is_control(instr: &Instr) -> bool {
    matches!(
        instr,
        Instr::Jump { .. }
            | Instr::JumpIfFalse { .. }
            | Instr::MatchDispatch { .. }
            | Instr::Return { .. }
            | Instr::IterNext { .. }
            | Instr::MapMatch { .. }
    )
}

/// The registers an instruction defines on its `k`-th successor edge only (beyond [`defined_registers`], which holds
/// on every edge): an iteration step writes its destinations on the fall-through edge (`k = 0`) and the three state
/// registers (with `Unit`) on the exit edge (`k = 1`).
fn edge_defined_registers(instr: &Instr, k: usize) -> [Option<u32>; 3] {
    match *instr {
        Instr::IterNext {
            state, dst, dst2, ..
        } => {
            if k == 0 {
                [Some(dst.0), dst2.map(|d| d.0), None]
            } else {
                [
                    Some(state.0),
                    state.0.checked_add(1),
                    state.0.checked_add(2),
                ]
            }
        }
        // Format 11: a map match writes its destination on the fall-through (`Some`) edge only.
        Instr::MapMatch { dst, .. } if k == 0 => [dst.map(|d| d.0), None, None],
        _ => [None, None, None],
    }
}

fn call_window_rule_with(
    f: &FunctionChunk,
    fi: u32,
    widths: &[u8],
    limits: &VerifyLimits,
    work: &mut u64,
) -> Result<CwStats, VerifyError> {
    /// Above every register index (registers are `u32`): the floor before any call.
    const NO_CALL: u64 = 1 << 32;
    const NONE: u32 = u32::MAX;
    const UNIT: u64 = std::mem::size_of::<(u32, AbsTy)>() as u64;
    const ENTRY: u64 = std::mem::size_of::<u32>() as u64;
    const MAX_TAIL: usize = crate::regmap::FLATTEN_AFTER as usize;
    /// A stored state: the floor and the view `arena[base][..plen] ++ arena[tail][..tlen]`.
    #[derive(Clone, Copy)]
    struct St {
        floor: u64,
        base: u32,
        plen: u32,
        tail: u32,
        tlen: u32,
    }
    fn search(len: usize) -> u64 {
        u64::from(usize::BITS - len.leading_zeros()) // ceil(log2(len + 1))
    }
    fn part(arena: &[Vec<u32>], id: u32, len: u32) -> &[u32] {
        if id == NONE {
            &[]
        } else {
            &arena[id as usize][..len as usize]
        }
    }
    let n = f.code.len();
    if n == 0 {
        return Ok(CwStats { peak: 0, stored: 0 });
    }
    let work_err = || VerifyError::ResourceLimitExceeded {
        what: "call-window analysis work",
    };
    let state_err = || VerifyError::ResourceLimitExceeded {
        what: "call-window analysis state",
    };
    let oom = |()| VerifyError::ResourceLimitExceeded {
        what: "call-window analysis allocation",
    };
    let charge = |w: &mut u64, add: u64| -> Result<(), VerifyError> {
        *w = w.checked_add(add).ok_or_else(work_err)?;
        if *w > limits.max_fixpoint_work {
            return Err(work_err());
        }
        Ok(())
    };
    let max_bytes = limits.max_state_entries.saturating_mul(UNIT);
    let mut peak: u64 = 0;
    // `stored` (bytes) is cumulative — the arena never frees; `temp` (bytes) is checked on top without being added.
    let mut check = |stored: u64, temp: u64| -> Result<(), VerifyError> {
        let total = stored.checked_add(temp).ok_or_else(state_err)?;
        if total > max_bytes {
            return Err(state_err());
        }
        peak = peak.max(total.div_ceil(UNIT));
        Ok(())
    };
    let per_instruction = (std::mem::size_of::<Option<St>>()
        + std::mem::size_of::<usize>()
        + 2 * std::mem::size_of::<bool>()) as u64;
    let mut stored = (n as u64)
        .checked_mul(per_instruction)
        .ok_or_else(state_err)?;
    check(stored, 0)?;
    let mut entry: Vec<Option<St>> = Vec::new();
    cw_reserve(&mut entry, n).map_err(oom)?;
    entry.resize(n, None);
    let mut leader: Vec<bool> = Vec::new();
    cw_reserve(&mut leader, n).map_err(oom)?;
    leader.resize(n, false);
    // The worklist holds each leader at most once (`queued`), so `n` slots suffice: a `Vec` used as a ring.
    let mut queue: Vec<usize> = Vec::new();
    cw_reserve(&mut queue, n).map_err(oom)?;
    queue.resize(n, 0);
    let mut queued: Vec<bool> = Vec::new();
    cw_reserve(&mut queued, n).map_err(oom)?;
    queued.resize(n, false);
    // The arena of immutable vectors (its own spine is counted as it grows).
    let mut arena: Vec<Vec<u32>> = Vec::new();
    const SLOT: u64 = std::mem::size_of::<Vec<u32>>() as u64;
    // Pushes a finished vector into the arena, counting its capacity (and a spine slot) cumulatively.
    let push_arena = |arena: &mut Vec<Vec<u32>>,
                      stored: &mut u64,
                      check: &mut dyn FnMut(u64, u64) -> Result<(), VerifyError>,
                      temp: u64,
                      v: Vec<u32>|
     -> Result<u32, VerifyError> {
        if arena.len() == arena.capacity() {
            let grow = arena.capacity().max(4);
            check(
                *stored + (2 * arena.capacity() + grow) as u64 * SLOT,
                temp + v.capacity() as u64 * ENTRY,
            )?;
            cw_reserve(arena, grow).map_err(oom)?;
            *stored += grow as u64 * SLOT;
        }
        *stored += v.capacity() as u64 * ENTRY;
        check(*stored, temp)?;
        // An id below `NONE` (the empty-part sentinel); unreachable within the state budget, checked anyway.
        let id = u32::try_from(arena.len())
            .ok()
            .filter(|&i| i < NONE)
            .ok_or_else(state_err)?;
        arena.push(v); // within the reserved capacity
        Ok(id)
    };
    // Leader pass: the entry, every target of a control instruction, every instruction after one.
    charge(work, n as u64)?;
    leader[0] = true;
    for (pc, instr) in f.code.iter().enumerate() {
        if is_control(instr) {
            for_each_successor(instr, pc, &mut |t| {
                if t < n {
                    leader[t] = true;
                }
            });
            if pc + 1 < n {
                leader[pc + 1] = true;
            }
        }
    }
    entry[0] = Some(St {
        floor: NO_CALL,
        base: NONE,
        plen: 0,
        tail: NONE,
        tlen: 0,
    });
    let (mut head, mut len_q) = (0usize, 1usize); // queue[0] = 0 (the entry)
    queued[0] = true;
    // The block's owned tail, reused across blocks (its capacity is a temporary on top of the stored states).
    let mut own: Vec<u32> = Vec::new();
    while len_q > 0 {
        let l = queue[head];
        head = (head + 1) % n;
        len_q -= 1;
        queued[l] = false;
        let Some(start) = entry[l] else {
            continue;
        };
        // The working view: borrows the leader's vectors; `owned` = the tail lives in `own`.
        charge(work, 1)?;
        let mut floor = start.floor;
        let (mut base, mut plen) = (start.base, start.plen);
        let (mut tail, mut tlen) = (start.tail, start.tlen);
        let mut owned = false;
        own.clear();
        let mut pc = l;
        loop {
            let instr = &f.code[pc];
            {
                let bp = part(&arena, base, plen);
                let tp: &[u32] = if owned {
                    &own
                } else {
                    part(&arena, tail, tlen)
                };
                let len = bp.len() + tp.len();
                let per_entry = extend_entry_width(widths, pc);
                charge(
                    work,
                    1u64.saturating_add(
                        read_count(instr, per_entry).saturating_mul(1 + search(len)),
                    ),
                )?;
                for_each_read(instr, per_entry, &mut |r| {
                    if u64::from(r) < floor
                        || bp.binary_search(&r).is_ok()
                        || tp.binary_search(&r).is_ok()
                    {
                        Ok(())
                    } else {
                        Err(VerifyError::ReadAfterCallWindow {
                            func: fi,
                            pc: pc as u32,
                            reg: r,
                        })
                    }
                })?;
            }
            if let Some(b) = invalidating_call_base(instr) {
                let tp_len = if owned { own.len() } else { tlen as usize };
                charge(work, 1 + search(plen as usize + tp_len))?;
                floor = floor.min(u64::from(b));
                // Drop registers >= b: from the tail first, then shorten the prefix (no copy).
                if owned {
                    let keep = own.partition_point(|&r| r < b);
                    own.truncate(keep);
                } else {
                    let keep = part(&arena, tail, tlen).partition_point(|&r| r < b);
                    tlen = keep as u32;
                }
                let tail_empty = if owned { own.is_empty() } else { tlen == 0 };
                if tail_empty {
                    plen = part(&arena, base, plen).partition_point(|&r| r < b) as u32;
                }
            }
            for w in defined_registers(instr).into_iter().flatten() {
                if u64::from(w) >= floor {
                    let bp = part(&arena, base, plen);
                    let tp_len = if owned { own.len() } else { tlen as usize };
                    charge(work, 1 + search(bp.len() + tp_len))?;
                    let present = bp.binary_search(&w).is_ok()
                        || if owned {
                            own.binary_search(&w).is_ok()
                        } else {
                            part(&arena, tail, tlen).binary_search(&w).is_ok()
                        };
                    if !present {
                        let max = if owned {
                            own.last()
                        } else {
                            part(&arena, tail, tlen).last()
                        }
                        .or(bp.last())
                        .copied();
                        if max.is_none_or(|m| w > m) {
                            // Above the whole set: append to the owned tail (copying a shared tail first).
                            if !owned {
                                let shared = part(&arena, tail, tlen);
                                charge(work, shared.len() as u64)?;
                                let want = (shared.len() + 1).max(4);
                                if own.capacity() < want {
                                    check(stored, (own.capacity() + want) as u64 * ENTRY)?;
                                    cw_reserve(&mut own, want).map_err(oom)?;
                                }
                                own.extend_from_slice(shared);
                                owned = true;
                            }
                            if own.len() == own.capacity() {
                                let grow = own.len().max(4);
                                // The old buffer and the grown one coexist while it reallocates.
                                check(stored, (2 * own.len() + grow) as u64 * ENTRY)?;
                                cw_reserve(&mut own, grow).map_err(oom)?;
                            }
                            own.push(w); // within the reserved capacity
                        } else if owned && plen == 0 {
                            // Inside a set the block already owns entirely: a sorted insert (charged per element
                            // shifted), within the reserved capacity — no retained copy.
                            let at = own.partition_point(|&r| r < w);
                            charge(work, (own.len() - at) as u64)?;
                            if own.len() == own.capacity() {
                                let grow = own.len().max(4);
                                check(stored, (2 * own.len() + grow) as u64 * ENTRY)?;
                                cw_reserve(&mut own, grow).map_err(oom)?;
                            }
                            own.insert(at, w);
                        } else {
                            // Inside the set: the block takes ownership of the whole set (prefix and tail) as its
                            // working vector with `w` inserted (charged per element). It is retained only if it is
                            // still the working set at the block's end — never once per insertion.
                            let tp: &[u32] = if owned {
                                &own
                            } else {
                                part(&arena, tail, tlen)
                            };
                            let total = bp.len() + tp.len() + 1;
                            charge(work, total as u64)?;
                            let own_bytes = own.capacity() as u64 * ENTRY;
                            check(stored, own_bytes + (total + 4) as u64 * ENTRY)?;
                            let mut nb: Vec<u32> = Vec::new();
                            cw_reserve(&mut nb, total + 4).map_err(oom)?;
                            let at_b = bp.partition_point(|&r| r < w);
                            nb.extend_from_slice(&bp[..at_b]);
                            if at_b < bp.len() {
                                nb.push(w);
                                nb.extend_from_slice(&bp[at_b..]);
                                nb.extend_from_slice(tp);
                            } else {
                                let at_t = tp.partition_point(|&r| r < w);
                                nb.extend_from_slice(&tp[..at_t]);
                                nb.push(w);
                                nb.extend_from_slice(&tp[at_t..]);
                            }
                            own = nb;
                            owned = true;
                            base = NONE;
                            plen = 0;
                            tail = NONE;
                            tlen = 0;
                        }
                    }
                }
            }
            // The block ends at a control instruction, before a leader, or at the end of the code.
            let mut fallthrough_only = true;
            for_each_successor(instr, pc, &mut |t| {
                if t != pc + 1 {
                    fallthrough_only = false;
                }
            });
            let ends = !fallthrough_only || pc + 1 >= n || leader[pc + 1];
            if !ends {
                pc += 1;
                continue;
            }
            // Store the working view: an owned tail becomes a stored tail, or is flattened with the prefix.
            if owned {
                let own_bytes = own.capacity() as u64 * ENTRY;
                if own.len() <= MAX_TAIL {
                    charge(work, own.len() as u64)?;
                    check(stored, own_bytes + own.len() as u64 * ENTRY)?;
                    let mut t: Vec<u32> = Vec::new();
                    cw_reserve(&mut t, own.len()).map_err(oom)?;
                    t.extend_from_slice(&own);
                    tlen = t.len() as u32;
                    tail = if t.is_empty() {
                        NONE
                    } else {
                        push_arena(&mut arena, &mut stored, &mut check, own_bytes, t)?
                    };
                } else {
                    let bp_len = plen as usize;
                    let total = bp_len + own.len();
                    charge(work, total as u64)?;
                    check(stored, own_bytes + total as u64 * ENTRY)?;
                    let mut nb: Vec<u32> = Vec::new();
                    cw_reserve(&mut nb, total).map_err(oom)?;
                    nb.extend_from_slice(part(&arena, base, plen));
                    nb.extend_from_slice(&own);
                    plen = nb.len() as u32;
                    base = push_arena(&mut arena, &mut stored, &mut check, own_bytes, nb)?;
                    tail = NONE;
                    tlen = 0;
                }
            }
            let out = St {
                floor,
                base,
                plen,
                tail,
                tlen,
            };
            let own_bytes = own.capacity() as u64 * ENTRY;
            let olen = u64::from(plen) + u64::from(tlen);
            let mut failure: Option<VerifyError> = None;
            let mut edge = 0usize;
            for_each_successor(instr, pc, &mut |succ| {
                let k = edge;
                edge += 1;
                if failure.is_some() || succ >= n {
                    // A reachable fallthrough past the end was rejected structurally.
                    return;
                }
                let step = (|| -> Result<bool, VerifyError> {
                    // An edge-specific definition (an iteration step's destinations on its fall-through edge, its
                    // state on its exit edge) gives this edge its own state: the block's set plus the registers at
                    // or above the floor that it defines, as a new stored vector (charged like a join).
                    let mut extra: Vec<u32> = edge_defined_registers(instr, k)
                        .into_iter()
                        .flatten()
                        .filter(|&w| u64::from(w) >= out.floor)
                        .collect();
                    let (out, olen) = if extra.is_empty() {
                        (out, olen)
                    } else {
                        let (ob, ot) = (
                            part(&arena, out.base, out.plen),
                            part(&arena, out.tail, out.tlen),
                        );
                        let total = ob.len() + ot.len() + extra.len();
                        charge(work, total as u64)?;
                        check(stored, own_bytes + total as u64 * ENTRY)?;
                        let mut nv: Vec<u32> = Vec::new();
                        cw_reserve(&mut nv, total).map_err(oom)?;
                        nv.extend_from_slice(ob);
                        nv.extend_from_slice(ot);
                        nv.append(&mut extra);
                        nv.sort_unstable();
                        nv.dedup();
                        let len = nv.len() as u32;
                        let id = push_arena(&mut arena, &mut stored, &mut check, own_bytes, nv)?;
                        (
                            St {
                                floor: out.floor,
                                base: id,
                                plen: len,
                                tail: NONE,
                                tlen: 0,
                            },
                            u64::from(len),
                        )
                    };
                    match entry[succ] {
                        None => {
                            // Adoption shares the vectors: O(1).
                            charge(work, 1)?;
                            entry[succ] = Some(out);
                            Ok(true)
                        }
                        Some(e)
                            if e.floor == out.floor
                                && e.base == out.base
                                && e.plen == out.plen
                                && e.tail == out.tail
                                && e.tlen == out.tlen =>
                        {
                            // The very same view (e.g. a branch whose target is the next instruction, or dispatch
                            // arms sharing a target): the join changes nothing — O(1), like `RegMap`'s pointer test.
                            charge(work, 1)?;
                            Ok(false)
                        }
                        Some(e) => {
                            let elen = u64::from(e.plen) + u64::from(e.tlen);
                            // The merge (in + out) and the comparison with the old state (in).
                            charge(work, (1 + 2 * elen).saturating_add(olen))?;
                            let want = (elen + olen) as usize;
                            check(stored, own_bytes + want as u64 * ENTRY)?;
                            let mut nr: Vec<u32> = Vec::new();
                            cw_reserve(&mut nr, want).map_err(oom)?;
                            let nf = e.floor.min(out.floor);
                            {
                                let (eb, et) =
                                    (part(&arena, e.base, e.plen), part(&arena, e.tail, e.tlen));
                                let (ob, ot) = (
                                    part(&arena, out.base, out.plen),
                                    part(&arena, out.tail, out.tlen),
                                );
                                let mut es = eb.iter().chain(et.iter()).copied().peekable();
                                let mut os = ob.iter().chain(ot.iter()).copied().peekable();
                                loop {
                                    let (r, in_e, in_o) =
                                        match (es.peek().copied(), os.peek().copied()) {
                                            (Some(a), Some(b)) if a == b => {
                                                es.next();
                                                os.next();
                                                (a, true, true)
                                            }
                                            (Some(a), Some(b)) if a < b => {
                                                es.next();
                                                (a, true, false)
                                            }
                                            (_, Some(b)) => {
                                                os.next();
                                                (b, false, true)
                                            }
                                            (Some(a), None) => {
                                                es.next();
                                                (a, true, false)
                                            }
                                            (None, None) => break,
                                        };
                                    let r64 = u64::from(r);
                                    if r64 >= nf
                                        && (in_e || r64 < e.floor)
                                        && (in_o || r64 < out.floor)
                                    {
                                        nr.push(r); // within the reserved capacity
                                    }
                                }
                            }
                            let same = nf == e.floor && {
                                let (eb, et) =
                                    (part(&arena, e.base, e.plen), part(&arena, e.tail, e.tlen));
                                nr.len() == eb.len() + et.len()
                                    && nr.iter().copied().eq(eb.iter().chain(et.iter()).copied())
                            };
                            if same {
                                return Ok(false);
                            }
                            // A join stores a new state (a new base, counted cumulatively by its capacity).
                            let len = nr.len() as u32;
                            let id = if nr.is_empty() {
                                NONE
                            } else {
                                push_arena(&mut arena, &mut stored, &mut check, own_bytes, nr)?
                            };
                            entry[succ] = Some(St {
                                floor: nf,
                                base: id,
                                plen: len,
                                tail: NONE,
                                tlen: 0,
                            });
                            Ok(true)
                        }
                    }
                })();
                match step {
                    Ok(true) => {
                        if !queued[succ] {
                            queued[succ] = true;
                            queue[(head + len_q) % n] = succ;
                            len_q += 1;
                        }
                    }
                    Ok(false) => {}
                    Err(e) => failure = Some(e),
                }
            });
            if let Some(e) = failure {
                return Err(e);
            }
            break;
        }
    }
    Ok(CwStats {
        peak,
        stored: stored.div_ceil(UNIT),
    })
}

fn successors(instr: &Instr, pc: usize) -> Vec<usize> {
    let mut s = Vec::new();
    for_each_successor(instr, pc, &mut |t| s.push(t));
    s
}

/// Visits an instruction's successors in [`successors`]'s order without allocating (the single definition). A match
/// dispatch always branches: every arm target plus the mandatory default; it never falls through, so `pc + 1` is NOT
/// a successor.
fn for_each_successor(instr: &Instr, pc: usize, f: &mut impl FnMut(usize)) {
    match instr {
        Instr::Return { .. } => {}
        Instr::Jump { target } => f(target.0 as usize),
        Instr::JumpIfFalse { target, .. } => {
            f(pc + 1);
            f(target.0 as usize);
        }
        // Format v8: an iteration step continues with the loop body or leaves at `exit`.
        Instr::IterNext { exit, .. } => {
            f(pc + 1);
            f(exit.0 as usize);
        }
        // Format 11: a map match continues with the `Some` arm (fall-through, edge 0) or at `none` (edge 1).
        Instr::MapMatch { none, .. } => {
            f(pc + 1);
            f(none.0 as usize);
        }
        Instr::MatchDispatch { arms, default, .. } => {
            for (_, t) in arms {
                f(t.0 as usize);
            }
            f(default.0 as usize);
        }
        _ => f(pc + 1),
    }
}

/// BFS reachability from the entry (instruction 0). Rejects any reachable fallthrough past the end
/// of the code. Jump targets are already range-checked structurally, so a successor `>= code_len`
/// can only be a fallthrough.
fn analyze_reachability(func: &FunctionChunk, fi: u32) -> Result<Vec<bool>, VerifyError> {
    let n = func.code.len();
    let mut reachable = vec![false; n];
    let mut queue = VecDeque::new();
    reachable[0] = true;
    queue.push_back(0usize);
    while let Some(pc) = queue.pop_front() {
        for s in successors(&func.code[pc], pc) {
            if s >= n {
                return Err(VerifyError::InvalidFallthrough {
                    func: fi,
                    pc: pc as u32,
                });
            }
            if !reachable[s] {
                reachable[s] = true;
                queue.push_back(s);
            }
        }
    }
    Ok(reachable)
}

// ---- (3) Definite-initialization fixpoint -----------------------------------------------

/// The basic blocks of a function, derived from [`successors`] (the complete control-flow relation: there are no other
/// in-function edges). A leader is the entry, every successor of an instruction that does not simply fall through
/// (a jump, a conditional jump, a match dispatch, a return) and the instruction after it. Every other instruction has
/// exactly one predecessor, the instruction before it, which falls through to it.
struct Blocks {
    /// Whether each instruction starts a block.
    leader: Vec<bool>,
    /// Whether each instruction is reachable from the entry.
    reachable: Vec<bool>,
}

impl Blocks {
    fn new(code: &[Instr], reachable: Vec<bool>) -> Self {
        let n = code.len();
        let mut leader = vec![false; n];
        if n > 0 {
            leader[0] = true;
        }
        for (pc, instr) in code.iter().enumerate() {
            let succ = successors(instr, pc);
            if succ.as_slice() != [pc + 1] {
                for s in succ {
                    if s < n {
                        leader[s] = true;
                    }
                }
                if pc + 1 < n {
                    leader[pc + 1] = true;
                }
            }
        }
        Blocks { leader, reachable }
    }

    /// The last instruction of the block that starts at `leader`.
    fn last(&self, leader: usize) -> usize {
        let mut pc = leader;
        while pc + 1 < self.leader.len() && !self.leader[pc + 1] {
            pc += 1;
        }
        pc
    }
}

/// The storage of a function's block tables for `n` instructions, in entries of retained state: per instruction a
/// state slot, three flags (reachable, leader, queued) and a worklist position.
fn block_table_entries(n: usize) -> u64 {
    let per_instruction =
        std::mem::size_of::<Option<FrameMap>>() + 3 + std::mem::size_of::<usize>();
    (n as u64)
        .saturating_mul(per_instruction as u64)
        .div_ceil(crate::regmap::entry_bytes::<AbsTy>() as u64)
}

/// The resources of one function's dataflow analysis, charged **before** the work or the storage they pay for.
///
/// - **Work** (module-wide, `max_fixpoint_work`): one unit per block visit, per instruction transferred (in the fixpoint
///   and in the read/type pass), per edge and per worklist insertion, plus every register entry a state operation
///   copies, shifts, materializes, reallocates or compares.
/// - **State storage** (per function, `max_state_entries`), in units of one register entry's size (16 bytes), counted
///   by allocated capacity, not by the number of registers present:
///   - **retained**, cumulatively: the function's block tables (charged first), the storage a block allocated
///     (capacity and nodes) when its exit state is first adopted by a successor (later adoptions share it), and every
///     state a join stores (its node and exactly its entries). A state that is replaced stays counted (the count never
///     decreases), so the count is an upper bound of the storage retained at any time, not the storage live now;
///   - **temporary**, checked on top of the retained count before it is allocated and not added to it: a block's
///     working state (the storage it allocated and still holds, plus what the next insertion allocates while it runs),
///     and a join's materialized sides and result. A failure of either is `ResourceLimitExceeded` with the same label.
///
///   So the retained count plus the temporaries of the operation in progress never exceed `max_state_entries`. This
///   is an accounting of the dataflow states and block tables in fixed units; it is not a limit on the process's
///   memory (allocator overhead, the module itself and the other structures of verification are not counted). Work
///   bounds time; it is not relied on to bound memory. The states are released when the function is verified, so the
///   count starts again with the next one.
struct Meter<'a> {
    work: &'a mut u64,
    max_work: u64,
    work_what: &'static str,
    stored: u64,
    max_stored: u64,
}

impl Meter<'_> {
    fn work(&mut self, n: u64) -> Result<(), VerifyError> {
        let exceeded = VerifyError::ResourceLimitExceeded {
            what: self.work_what,
        };
        *self.work = self.work.checked_add(n).ok_or(exceeded.clone())?;
        if *self.work > self.max_work {
            return Err(exceeded);
        }
        Ok(())
    }

    /// Checks that `n` entries of temporary storage fit on top of the retained state, without retaining them: the
    /// storage of an operation in progress, released (or retained through [`Meter::store`]) when it ends.
    fn transient(&self, n: u64) -> Result<(), VerifyError> {
        let exceeded = VerifyError::ResourceLimitExceeded {
            what: "retained dataflow state",
        };
        let peak = self.stored.checked_add(n).ok_or(exceeded.clone())?;
        if peak > self.max_stored {
            return Err(exceeded);
        }
        Ok(())
    }

    fn store(&mut self, n: u64) -> Result<(), VerifyError> {
        let exceeded = VerifyError::ResourceLimitExceeded {
            what: "retained dataflow state",
        };
        self.stored = self.stored.checked_add(n).ok_or(exceeded.clone())?;
        if self.stored > self.max_stored {
            return Err(exceeded);
        }
        Ok(())
    }
}

/// Computes, for every reachable block (the entries of `blocks`), the frame on entry, as the meet ([`meet_into`]) of the
/// exit states of its reachable predecessor blocks over **effective** states; the state before any other instruction is
/// rebuilt by replaying its block (no state is kept per instruction). A non-parameter register is present only if it is initialized on
/// every reachable path (an intersection), with the meet of its abstract types. A parameter register is always
/// initialized: on each path its value is the body's last write, or its declared type if the path never wrote it, and
/// the join meets those values (a write on one path is met with the declared type from the other, never dropped). The
/// abstract values form a finite descending lattice, so the worklist converges regardless of processing order;
/// backedges/loops — **including a backedge to the entry instruction** — are handled by iterating to a fixpoint. The
/// entry's in-state is seeded empty (the bare parameter baseline) and is itself meet-updated if a backedge targets it,
/// which requires a register read at the header to be initialized on the entry path **and** every backedge.
/// Format v9: a write of `v` to register `r` at `pc` keeps every open-capable register at exactly its element type (a
/// closure may read the register through an open upvalue at any later point, typed by that element type).
fn check_open_write(
    ft: &FnTypes<'_>,
    fi: u32,
    pc: u32,
    r: u32,
    v: AbsTy,
) -> Result<(), VerifyError> {
    match ft.open_regs.get(&r) {
        Some(&e) if v != AbsTy::Ty(e) => Err(VerifyError::UpvalContract {
            func: fi,
            pc,
            reg: r,
            what: "written with a value of another type than its element type",
        }),
        _ => Ok(()),
    }
}

/// Format v9, the static open-upvalue contract of one function (before its dataflow; every instruction, reachable or
/// not, one pass, charged one work unit per instruction): collects the open-capable registers (the `src` of every
/// `UpvalOpen`) with their element type into `ft.open_regs`, and rejects
/// - a register opened with two element types (or an unresolvable one),
/// - an open-capable register at or above the argument-window base of any `Call` or `CallIndirect` of the function
///   (the callee's window starts there: the callee would overwrite and release the register while an upvalue may
///   designate it — the VM keeps open upvalues as absolute register indices). Native-call windows are only duplicated,
///   or lent to a leaf native, which runs no program code and gets them moved back on success and failure alike; a
///   `CollExtend` window is only duplicated: neither can be observed through an upvalue.
/// - an `UpvalClose` of a register that is not open-capable.
///
/// Together with `check_open_write` (every write keeps the element type) and the `UpvalOpen` source check, an open
/// upvalue's register holds a value of its element type for as long as its frame is live, which is the guarantee
/// `GetUpval`/`SetUpval` rely on.
fn check_open_registers<'m>(
    st: &FnStatic<'m>,
    gen: &Gen<'m, '_>,
    ft: &mut FnTypes<'m>,
    work: &mut u64,
    limits: &VerifyLimits,
) -> Result<(), VerifyError> {
    let code = &st.func.code;
    if !code.iter().any(|i| matches!(i, Instr::UpvalOpen { .. })) {
        if let Some((pc, Instr::UpvalClose { reg })) = code
            .iter()
            .enumerate()
            .find(|(_, i)| matches!(i, Instr::UpvalClose { .. }))
        {
            return Err(VerifyError::UpvalContract {
                func: st.fi,
                pc: pc as u32,
                reg: reg.0,
                what: "closed but never opened",
            });
        }
        return Ok(());
    }
    *work = work
        .checked_add(code.len() as u64)
        .filter(|w| *w <= limits.max_fixpoint_work)
        .ok_or(VerifyError::ResourceLimitExceeded {
            what: "read/type analysis work",
        })?;
    let mut min_base = u64::MAX;
    for (pc, instr) in code.iter().enumerate() {
        match *instr {
            Instr::UpvalOpen { src, ty, .. } => {
                let bad = |what| VerifyError::UpvalContract {
                    func: st.fi,
                    pc: pc as u32,
                    reg: src.0,
                    what,
                };
                let Some(e) = typeref_vty(gen, ft, ty) else {
                    return Err(bad("unresolvable element type"));
                };
                ft.open_regs
                    .try_reserve(1)
                    .map_err(|_| VerifyError::ResourceLimitExceeded {
                        what: "verifier allocation",
                    })?;
                match ft.open_regs.get(&src.0) {
                    Some(&p) if p != e => return Err(bad("opened with two element types")),
                    Some(_) => {}
                    None => {
                        ft.open_regs.insert(src.0, e);
                    }
                }
            }
            _ => {
                if let Some(b) = invalidating_call_base(instr) {
                    min_base = min_base.min(u64::from(b));
                }
            }
        }
    }
    for (pc, instr) in code.iter().enumerate() {
        let bad = |reg, what| VerifyError::UpvalContract {
            func: st.fi,
            pc: pc as u32,
            reg,
            what,
        };
        match *instr {
            Instr::UpvalOpen { src, .. } if u64::from(src.0) >= min_base => {
                return Err(bad(src.0, "at or above a call's argument window base"));
            }
            Instr::UpvalClose { reg } if !ft.open_regs.contains_key(&reg.0) => {
                return Err(bad(reg.0, "closed but never opened"));
            }
            _ => {}
        }
    }
    Ok(())
}

fn init_fixpoint<'m>(
    st: &FnStatic<'m>,
    gen: &mut Gen<'m, '_>,
    ft: &mut FnTypes<'m>,
    blocks: &Blocks,
    meter: &mut Meter<'_>,
) -> Result<Vec<Option<FrameMap>>, VerifyError> {
    let func = st.func;
    let n = func.code.len();
    // Entry states, at block leaders only: `None` = not reached yet. The entry block starts from the bare parameter
    // baseline; every other block's first meet adopts a predecessor's exit state.
    let mut in_states: Vec<Option<FrameMap>> = vec![None; n];
    in_states[0] = Some(FrameMap::new());
    let mut queue: VecDeque<usize> = VecDeque::new();
    queue.push_back(0);
    let mut in_queue = vec![false; n];
    in_queue[0] = true;
    while let Some(leader) = queue.pop_front() {
        in_queue[leader] = false;
        meter.work(1)?;
        let Some(entry) = &in_states[leader] else {
            continue; // not reached yet
        };
        // The working state: the entry state's structure is shared, never modified; what the block writes is new.
        let mut state = entry.clone();
        let last = blocks.last(leader);
        for pc in leader..=last {
            meter.work(1)?;
            let write = transfer_write(st, gen, ft, pc, &func.code[pc], &state)?;
            // The call-window rule's `defined_register` must agree with the type analysis's writes: an instruction it
            // lists writes exactly that register (checked on every instruction verified in debug builds).
            debug_assert!(
                defined_register(&func.code[pc])
                    .is_none_or(|d| write.as_ref().map(|w| w.0) == Some(d)),
                "defined_register disagrees with transfer_write at pc {pc}: {:?}",
                func.code[pc]
            );
            let extra = extra_writes(gen, ft, &func.code[pc], &state);
            if !ft.open_regs.is_empty() {
                let pcu = pc as u32;
                if let Some((r, v)) = &write {
                    check_open_write(ft, st.fi, pcu, *r, *v)?;
                }
                for (r, v) in extra.iter().flatten() {
                    check_open_write(ft, st.fi, pcu, *r, *v)?;
                }
            }
            if let Some((r, v)) = write {
                charged_insert(&mut state, r, v, meter)?;
            }
            for (r, v) in extra.into_iter().flatten() {
                charged_insert(&mut state, r, v, meter)?;
            }
        }
        // Propagate the exit state. What the block allocated is newly retained by the first successor that adopts it
        // (later adoptions share it); until then it is a temporary of every join it takes part in. A join that changes
        // a successor's state is charged by the size it stores (see `meet_into`).
        let mut fresh = state.take_fresh() as u64;
        // An iteration step and a map match (format 11) write on one edge only.
        let is_iter_next = matches!(
            func.code[last],
            Instr::IterNext { .. } | Instr::MapMatch { .. }
        );
        for (k, s) in successors(&func.code[last], last).into_iter().enumerate() {
            if s >= n || !blocks.reachable[s] {
                continue;
            }
            // An iteration step's two edges carry different writes (format v8).
            let mut edge_fresh = 0u64;
            let edge = if is_iter_next {
                let mut e = iter_next_edge(
                    gen,
                    ft,
                    &func.code[last],
                    &state,
                    k == 0,
                    meter,
                    st.fi,
                    last as u32,
                )?;
                edge_fresh = e.take_fresh() as u64;
                Some(e)
            } else {
                None
            };
            let mut fresh_here = fresh.saturating_add(edge_fresh);
            let out = edge.as_ref().unwrap_or(&state);
            let entries: &[ClosedEntry] = &gen.uni.frozen.entries;
            let (changed, _) = meet_into(
                &mut in_states[s],
                out,
                if is_iter_next {
                    &mut fresh_here
                } else {
                    &mut fresh
                },
                &ft.params,
                &|t| vty_handle_bearing(entries, t),
                meter,
            )?;
            if changed && !in_queue[s] {
                meter.work(1)?;
                in_queue[s] = true;
                queue.push_back(s);
            }
        }
    }
    Ok(in_states)
}

/// The abstract type of slot `slot` of an iteration state started over register `coll` in `mode`: the iteration
/// state when `coll` holds a collection the mode applies to, else a poisoned merge (every later read rejected; the
/// `IterInit` itself is rejected by the read pass).
fn iter_slot(
    gen: &Gen<'_, '_>,
    ft: &FnTypes<'_>,
    in_map: &FrameMap,
    coll: u32,
    mode: crate::IterMode,
    slot: u8,
) -> AbsTy {
    match classify(in_map, coll, &ft.params) {
        Some(AbsTy::Ty(t)) if iter_mode_ok(gen.coll_parts(&ft.sc, t).map(|(c, _)| c), mode) => {
            AbsTy::Iter {
                coll: t,
                mode,
                slot,
            }
        }
        _ => AbsTy::CellConflict,
    }
}

/// The type a `TypeRef` names in this function: a closed entry (of its kind) or an entry of the function's table.
fn typeref_vty(gen: &Gen<'_, '_>, ft: &FnTypes<'_>, ty: TypeRef) -> Option<VTy> {
    match ty {
        TypeRef::Instance(i) => {
            let e = gen.uni.frozen.entries.get(i as usize)?;
            Some(VTy::C(EntryKind::of(e).val_ty(i)))
        }
        TypeRef::Open(e) => ft.open_tys.get(&e).copied(),
    }
}

/// First-order matching of a native parameter pattern against an argument's exact type, binding each type
/// parameter once (a second occurrence must be equal).
fn match_nty(
    gen: &Gen<'_, '_>,
    sc: &crate::verify_generic::Scope<'_>,
    p: &NTy,
    t: VTy,
    bind: &mut [Option<VTy>],
) -> bool {
    match p {
        NTy::Leaf(v) => t == VTy::C(*v),
        NTy::TParam(k) => match bind.get_mut(usize::from(*k)) {
            Some(slot @ None) => {
                *slot = Some(t);
                true
            }
            Some(Some(b)) => *b == t,
            None => false,
        },
        NTy::Coll(c, ps) => match gen.coll_parts(sc, t) {
            Some((tc, ts)) if tc == *c && ts.len() == ps.len() => ps
                .iter()
                .zip(ts)
                .all(|(p, t)| match_nty(gen, sc, p, t, bind)),
            _ => false,
        },
        NTy::Option(_) | NTy::Result(..) => false,
    }
}

/// The module's intrinsic `Option` and `Result` definitions, which a native's result pattern may name.
#[derive(Clone, Copy)]
struct ResultDefs {
    option: Option<u32>,
    result: Option<u32>,
}

/// The substitution of a return pattern under the bindings (`None` when a binding is missing or the module lacks the
/// intrinsic `Option`/`Result` the pattern names).
fn subst_nty(
    gen: &mut Gen<'_, '_>,
    sc: &mut crate::verify_generic::Scope<'_>,
    p: &NTy,
    bind: &[Option<VTy>],
    defs: ResultDefs,
) -> Result<Option<VTy>, VerifyError> {
    Ok(match p {
        NTy::Leaf(v) => Some(VTy::C(*v)),
        NTy::TParam(k) => bind.get(usize::from(*k)).copied().flatten(),
        NTy::Coll(c, ps) => {
            let mut args = Vec::with_capacity(ps.len());
            for q in ps {
                match subst_nty(gen, sc, q, bind, defs)? {
                    Some(t) => args.push(t),
                    None => return Ok(None),
                }
            }
            Some(gen.mk_coll_ty(sc, *c, args)?)
        }
        NTy::Option(q) => match (defs.option, subst_nty(gen, sc, q, bind, defs)?) {
            (Some(o), Some(t)) => Some(gen.mk_app_ty(sc, o, vec![t])?),
            _ => None,
        },
        NTy::Result(a, e) => {
            let (Some(r), Some(a), Some(e)) = (
                defs.result,
                subst_nty(gen, sc, a, bind, defs)?,
                subst_nty(gen, sc, e, bind, defs)?,
            ) else {
                return Ok(None);
            };
            Some(gen.mk_app_ty(sc, r, vec![a, e])?)
        }
    })
}

/// Whether an iteration mode applies to a collection kind.
fn iter_mode_ok(ctor: Option<crate::CollCtor>, mode: crate::IterMode) -> bool {
    use crate::{CollCtor as C, IterMode as M};
    matches!(
        (ctor, mode),
        (Some(C::List | C::Set), M::Elements)
            | (Some(C::List), M::Enumerate)
            | (Some(C::Map), M::Keys | M::Values | M::Entries)
    )
}

/// The writes an instruction makes beyond [`transfer_write`]'s single one: the second and third registers of an
/// `IterInit` state window.
fn extra_writes(
    gen: &Gen<'_, '_>,
    ft: &FnTypes<'_>,
    instr: &Instr,
    in_map: &FrameMap,
) -> [Option<(u32, AbsTy)>; 2] {
    match *instr {
        Instr::IterInit { state, coll, mode } => [
            state
                .0
                .checked_add(1)
                .map(|r| (r, iter_slot(gen, ft, in_map, coll.0, mode, 1))),
            state
                .0
                .checked_add(2)
                .map(|r| (r, iter_slot(gen, ft, in_map, coll.0, mode, 2))),
        ],
        _ => [None, None],
    }
}

/// The types an iteration yields per step: `(first, second)` for a state over `coll` in `mode`.
fn iter_yield(
    gen: &Gen<'_, '_>,
    sc: &crate::verify_generic::Scope<'_>,
    coll: VTy,
    mode: crate::IterMode,
) -> Option<(VTy, Option<VTy>)> {
    use crate::IterMode as M;
    let (_, a) = gen.coll_parts(sc, coll)?;
    let first = *a.first()?;
    Some(match mode {
        M::Elements | M::Keys => (first, None),
        M::Values => (*a.get(1)?, None),
        M::Enumerate => (VTy::C(ValTy::Int), Some(first)),
        M::Entries => (first, Some(*a.get(1)?)),
    })
}

/// The state on one edge of an `IterNext` at the end of a block (the state the block ends with, `state`): on the
/// fall-through edge the destinations hold the yielded values; on the `exit` edge the state window holds `Unit` (the
/// runtime writes it when the iteration ends) and the destinations are unchanged. An invalid state window gives the
/// fall-through destinations `Unknown` (the read pass rejects the instruction).
#[allow(clippy::too_many_arguments)]
fn iter_next_edge(
    gen: &Gen<'_, '_>,
    ft: &FnTypes<'_>,
    instr: &Instr,
    state: &FrameMap,
    fallthrough: bool,
    meter: &mut Meter<'_>,
    fi: u32,
    edge_pc: u32,
) -> Result<FrameMap, VerifyError> {
    let mut edge = state.clone();
    // Format 11: a map match writes its destination, with the map's value type, on the fall-through (`Some`)
    // edge only; the `none` edge is the block's state. A register that does not hold a map (rejected by the read pass)
    // gives the destination `Unknown`.
    if let Instr::MapMatch { map, dst, .. } = *instr {
        if let (true, Some(d)) = (fallthrough, dst) {
            let v = match classify(state, map.0, &ft.params) {
                Some(AbsTy::Ty(t)) => match gen.coll_parts(&ft.sc, t) {
                    Some((crate::CollCtor::Map, a)) => a.get(1).copied().map(AbsTy::Ty),
                    _ => None,
                },
                _ => None,
            }
            .unwrap_or(AbsTy::Unknown);
            check_open_write(ft, fi, edge_pc, d.0, v)?;
            charged_insert(&mut edge, d.0, v, meter)?;
        }
        return Ok(edge);
    }
    let Instr::IterNext {
        state: sw,
        dst,
        dst2,
        ..
    } = *instr
    else {
        return Ok(edge);
    };
    if fallthrough {
        let y = match classify(state, sw.0, &ft.params) {
            Some(AbsTy::Iter {
                coll,
                mode,
                slot: 0,
            }) => iter_yield(gen, &ft.sc, coll, mode),
            _ => None,
        };
        let (a, b) = match y {
            Some((a, b)) => (AbsTy::Ty(a), b.map(AbsTy::Ty)),
            None => (AbsTy::Unknown, Some(AbsTy::Unknown)),
        };
        // Format v9: an edge write keeps every open-capable register at its element type, as every other write.
        let pc = edge_pc;
        check_open_write(ft, fi, pc, dst.0, a)?;
        charged_insert(&mut edge, dst.0, a, meter)?;
        if let Some(d2) = dst2 {
            let b = b.unwrap_or(AbsTy::Unknown);
            check_open_write(ft, fi, pc, d2.0, b)?;
            charged_insert(&mut edge, d2.0, b, meter)?;
        }
    } else {
        for i in 0..3u32 {
            if let Some(r) = sw.0.checked_add(i) {
                check_open_write(ft, fi, edge_pc, r, AbsTy::Ty(VTy::C(ValTy::Unit)))?;
                charged_insert(&mut edge, r, AbsTy::Ty(VTy::C(ValTy::Unit)), meter)?;
            }
        }
    }
    Ok(edge)
}

/// The write an instruction makes to the frame state: its destination register (if any) and the result type it is
/// recorded as initialized with; the out-state is the in-state with that write. (Read legality is checked separately,
/// after the fixpoint.) A call result takes the callee's declared return type — substituted with the call's type
/// arguments for a generic callee — and a component read takes the substituted component type.
fn transfer_write<'m>(
    st: &FnStatic<'m>,
    gen: &mut Gen<'m, '_>,
    ft: &mut FnTypes<'m>,
    pc: usize,
    instr: &Instr,
    in_map: &FrameMap,
) -> Result<Option<(u32, AbsTy)>, VerifyError> {
    let mut write: Option<(u32, AbsTy)> = None;
    let known = |t: VTy| AbsTy::Ty(t);
    match *instr {
        Instr::LoadConst { dst, k } => {
            // The constant index was validated structurally, so this lookup is in range; the result
            // register takes the constant's static type.
            let ty = st
                .const_types
                .get(k.0 as usize)
                .map_or(AbsTy::Unknown, |t| known(VTy::C(*t)));
            write = Some((dst.0, ty));
        }
        Instr::Move { dst, src } => {
            // Propagate the source's exact type: a body write (in the map) or the typed parameter
            // baseline; an uninitialized source yields `Unknown` here but is rejected in the read pass.
            let ty = classify(in_map, src.0, &ft.params).unwrap_or(AbsTy::Unknown);
            write = Some((dst.0, ty));
        }
        Instr::IntArith { dst, .. } | Instr::IntBits { dst, .. } | Instr::NegInt { dst, .. } => {
            write = Some((dst.0, known(VTy::C(ValTy::Int))));
        }
        Instr::FloatArith { dst, .. } | Instr::NegFloat { dst, .. } => {
            write = Some((dst.0, known(VTy::C(ValTy::Float))));
        }
        Instr::Not { dst, .. }
        | Instr::IntCmp { dst, .. }
        | Instr::FloatCmp { dst, .. }
        | Instr::BoolEq { dst, .. }
        | Instr::StrEq { dst, .. }
        | Instr::CompositeEq { dst, .. }
        | Instr::ValueEq { dst, .. }
        | Instr::ValueCmp { dst, .. } => {
            // All comparison/equality ops produce a `Bool`.
            write = Some((dst.0, known(VTy::C(ValTy::Bool))));
        }
        Instr::Call { dst, func, .. } => {
            // The callee's declared return type is authoritative (the VM enforces it at the return
            // boundary). A generic callee's return was substituted per call site in this scope.
            let ty = match ft.call_sigs.get(&pc) {
                Some((_, r)) => known(*r),
                None => st
                    .nongen
                    .get(func.0 as usize)
                    .and_then(|s| s.as_ref())
                    .map_or(AbsTy::Unknown, |(_, r)| known(VTy::C(*r))),
            };
            write = Some((dst.0, ty));
        }
        Instr::CallNative { dst, native, .. } => {
            // The native's declared return type (from the injected registry, resolved against this module for an
            // `Option`/`Result` shape) is authoritative; the VM enforces the implementation's return contract. An
            // unresolved shape is rejected by the type pass.
            let ty = st
                .native_rets
                .get(native.0 as usize)
                .copied()
                .flatten()
                .map_or(AbsTy::Unknown, |v| known(VTy::C(v)));
            write = Some((dst.0, ty));
        }
        Instr::CleanupRun { dst, .. } => {
            // `Unit` for an infallible entry, the intrinsic `Result<Unit, Error>` for a fallible one (by the frame's
            // cleanup shape at this instruction).
            let ty = ft
                .cleanup_run_tys
                .get(&pc)
                .map_or(AbsTy::Unknown, |t| known(*t));
            write = Some((dst.0, ty));
        }
        Instr::ErrAppend { dst, .. } => {
            write = Some((dst.0, known(VTy::C(ValTy::Error))));
        }
        // Format v8. An operand that does not have the required shape gives `Unknown` (or a poisoned iteration
        // state); the read pass rejects the instruction.
        Instr::CollNew { dst, ty, .. } => {
            let t = match ty {
                TypeRef::Instance(i) => Some(VTy::C(ValTy::Coll(i))),
                TypeRef::Open(e) => ft.open_tys.get(&e).copied(),
            };
            let ok = t
                .and_then(|t| gen.coll_parts(&ft.sc, t))
                .is_some_and(|(c, _)| c.is_collection());
            write = Some((
                dst.0,
                if ok {
                    t.map_or(AbsTy::Unknown, known)
                } else {
                    AbsTy::Unknown
                },
            ));
        }
        Instr::IndexGet { dst, coll, .. } => {
            let ty = match classify(in_map, coll.0, &ft.params) {
                Some(AbsTy::Ty(t)) => match gen.coll_parts(&ft.sc, t) {
                    Some((crate::CollCtor::List, a)) => {
                        a.first().copied().map_or(AbsTy::Unknown, known)
                    }
                    Some((crate::CollCtor::Map, a)) => {
                        a.get(1).copied().map_or(AbsTy::Unknown, known)
                    }
                    _ => AbsTy::Unknown,
                },
                _ => AbsTy::Unknown,
            };
            write = Some((dst.0, ty));
        }
        Instr::Len { dst, .. } => write = Some((dst.0, known(VTy::C(ValTy::Int)))),
        Instr::CollKey { dst, op, .. } => {
            let t = if op.on_list() {
                ValTy::Unit
            } else {
                ValTy::Bool
            };
            write = Some((dst.0, known(VTy::C(t))));
        }
        Instr::IterInit { state, coll, mode } => {
            write = Some((state.0, iter_slot(gen, ft, in_map, coll.0, mode, 0)));
        }
        Instr::MakeWeak { dst, src } => {
            let ty = match classify(in_map, src.0, &ft.params) {
                Some(AbsTy::Ty(t))
                    if gen
                        .coll_parts(&ft.sc, t)
                        .is_some_and(|(c, _)| c.is_collection()) =>
                {
                    known(gen.mk_coll_ty(&mut ft.sc, crate::CollCtor::Weak, vec![t])?)
                }
                _ => AbsTy::Unknown,
            };
            write = Some((dst.0, ty));
        }
        Instr::Upgrade { dst, ty, .. } => {
            let t = match ty {
                TypeRef::Instance(i) => Some(VTy::C(ValTy::Composite(i))),
                TypeRef::Open(e) => ft.open_tys.get(&e).copied(),
            };
            write = Some((dst.0, t.map_or(AbsTy::Unknown, known)));
        }
        // The declared return (the read pass checks it against the native's signature at this site).
        Instr::CallNativeT { dst, ret, .. } => {
            write = Some((
                dst.0,
                typeref_vty(gen, ft, ret).map_or(AbsTy::Unknown, known),
            ));
        }
        Instr::CollExtend { .. }
        | Instr::IndexSet { .. }
        | Instr::IterNext { .. }
        | Instr::MapMatch { .. }
        | Instr::MapSetInt { .. } => {}
        Instr::CleanupPushClosure { .. } | Instr::CleanupPushDispose { .. } => {}
        Instr::Jump { .. } | Instr::JumpIfFalse { .. } | Instr::Return { .. } => {}
        Instr::NewRecord { dst, ty, .. } | Instr::NewEnum { dst, ty, .. } => {
            let abs = match ty {
                TypeRef::Instance(i) => known(VTy::C(ValTy::Composite(i))),
                TypeRef::Open(e) => ft.open_tys.get(&e).map_or(AbsTy::Unknown, |t| known(*t)),
            };
            write = Some((dst.0, abs));
        }
        Instr::GetTag { dst, .. } => {
            write = Some((dst.0, known(VTy::C(ValTy::Int))));
        }
        Instr::GetField {
            dst,
            src,
            field_idx,
        } => {
            // Result = the source's field type (substituted for a symbolic source); otherwise `Unknown`
            // (the read/type pass reports the contract violation).
            let ty = match classify(in_map, src.0, &ft.params) {
                Some(AbsTy::Ty(t)) => gen
                    .component(&mut ft.sc, t, u32::MAX, u32::from(field_idx))?
                    .map_or(AbsTy::Unknown, known),
                _ => AbsTy::Unknown,
            };
            write = Some((dst.0, ty));
        }
        Instr::GetPayload {
            dst,
            src,
            variant,
            slot,
        } => {
            let ty = match classify(in_map, src.0, &ft.params) {
                Some(AbsTy::Ty(t)) => gen
                    .component(&mut ft.sc, t, u32::from(variant), u32::from(slot))?
                    .map_or(AbsTy::Unknown, known),
                _ => AbsTy::Unknown,
            };
            write = Some((dst.0, ty));
        }
        Instr::SetField { .. } | Instr::MatchDispatch { .. } => {}
        Instr::MakeFunc { dst, .. } | Instr::MakeClosure { dst, .. } => {
            let ty = ft.fval_tys.get(&pc).map_or(AbsTy::Unknown, |t| known(*t));
            write = Some((dst.0, ty));
        }
        Instr::GetCapture { dst, idx } => {
            // A value slot yields a copy of its value; a cell slot yields the cell.
            let is_cell = st
                .func
                .captures
                .get(usize::from(idx))
                .is_some_and(|c| c.kind == crate::CaptureKind::Cell);
            let ty = ft
                .cap_tys
                .get(usize::from(idx))
                .map_or(AbsTy::Unknown, |t| {
                    if is_cell {
                        AbsTy::Cell(*t)
                    } else {
                        known(*t)
                    }
                });
            write = Some((dst.0, ty));
        }
        Instr::CellNew { dst, ty, .. } => {
            // A closed entry is typed by its kind (a composite or a collection; cells are function-free).
            let elem = typeref_vty(gen, ft, ty);
            write = Some((dst.0, elem.map_or(AbsTy::CellConflict, AbsTy::Cell)));
        }
        Instr::CellGet { dst, cell } => {
            let ty = match classify(in_map, cell.0, &ft.params) {
                Some(AbsTy::Cell(t)) => known(t),
                _ => AbsTy::Unknown, // rejected in the read pass
            };
            write = Some((dst.0, ty));
        }
        Instr::CellSet { .. } | Instr::UpvalClose { .. } | Instr::SetUpval { .. } => {}
        // Format v9: an upvalue is a cell of the register's element type; an upvalue read yields its slot's type.
        Instr::UpvalOpen { dst, ty, .. } => {
            let elem = typeref_vty(gen, ft, ty);
            write = Some((dst.0, elem.map_or(AbsTy::CellConflict, AbsTy::Cell)));
        }
        Instr::GetUpval { dst, idx } => {
            let ty = ft
                .cap_tys
                .get(usize::from(idx))
                .map_or(AbsTy::Unknown, |t| known(*t));
            write = Some((dst.0, ty));
        }
        Instr::CallIndirect { base, callee, .. } => {
            // The result is the callee's static function type's return type; an unknown callee type yields
            // `Unknown` (rejected in the read pass).
            let ty = match classify(in_map, callee.0, &ft.params) {
                Some(AbsTy::Ty(t)) => gen
                    .func_parts(&ft.sc, t)
                    .map_or(AbsTy::Unknown, |(_, r)| known(r)),
                _ => AbsTy::Unknown,
            };
            write = Some((base.0, ty));
        }
        Instr::LoadSelf { dst } => {
            // The active callee — the function's own plain function value, or the closure instance that was called —
            // is typed by the function's signature (`Sig(f, ∅)`, or over the abstract parameters when generic).
            write = Some((dst.0, ft.self_ty.map_or(AbsTy::Unknown, known)));
        }
    }
    Ok(write)
}

// ---- (3)+(4) Read legality and static type checks ---------------------------------------

/// Whether a composite type's definition is a record (`Some(true)`), an enum (`Some(false)`), or the type
/// is not a composite (`None`).
fn record_kind(def: Option<&TypeDef>) -> Option<bool> {
    def.map(|d| matches!(d, TypeDef::Record { .. }))
}

/// Verifies one composite-type instruction against the **bytecode** contract: the operand is a composite
/// (concrete instance or symbolic application) of the expected kind, every field/variant/payload index is
/// in range, a constructor's arity matches its definition, and each field/payload value's static type
/// **equals** the declared (substituted) one. It does **not** check binding mutability (`let`/`var`) —
/// that is a semantic-analysis concern and is not represented in the bytecode. `GetPayload`'s actual
/// variant-tag match is a runtime guard (the value may hold any variant); the verifier checks only that
/// the named variant/slot exist.
fn check_composite_op<'m>(
    gen: &mut Gen<'m, '_>,
    ft: &mut FnTypes<'m>,
    instr: &Instr,
    state: &FrameMap,
    fi: u32,
    pc: u32,
) -> Result<(), VerifyError> {
    let err = |what: &'static str| VerifyError::CompositeContract { func: fi, pc, what };
    // The static type of an initialized composite register, or a contract error.
    let composite = |ft: &FnTypes, gen: &Gen, reg: u32| -> Result<VTy, VerifyError> {
        require_init(state, &ft.params, reg, fi, pc)?;
        match classify(state, reg, &ft.params) {
            Some(AbsTy::Ty(t)) if gen.comp_def(&ft.sc, t).is_some() => Ok(t),
            Some(AbsTy::Ty(_)) => Err(err("operand is not a composite")),
            _ => Err(err("operand type is unknown")),
        }
    };
    let check_value_ty = |ft: &FnTypes, reg: u32, declared: VTy| -> Result<(), VerifyError> {
        require_init(state, &ft.params, reg, fi, pc)?;
        if classify(state, reg, &ft.params) == Some(AbsTy::Ty(declared)) {
            Ok(())
        } else {
            Err(err("field/payload value has the wrong type"))
        }
    };
    let construct_ty = |ft: &FnTypes, ty: &TypeRef| -> Result<VTy, VerifyError> {
        match *ty {
            TypeRef::Instance(i) => Ok(VTy::C(ValTy::Composite(i))),
            TypeRef::Open(e) => ft
                .open_tys
                .get(&e)
                .copied()
                .ok_or_else(|| err("open-TypeExpr index out of range")),
        }
    };
    match instr {
        Instr::NewRecord { ty, field_regs, .. } => {
            let t = construct_ty(ft, ty)?;
            let Some(TypeDef::Record { fields, .. }) = gen.comp_def(&ft.sc, t) else {
                return Err(err("NewRecord on a non-record type"));
            };
            if field_regs.len() != fields.len() {
                return Err(err("record constructor arity mismatch"));
            }
            for (j, reg) in field_regs.iter().enumerate() {
                let declared = gen
                    .component(&mut ft.sc, t, u32::MAX, j as u32)?
                    .ok_or_else(|| err("field index out of range"))?;
                check_value_ty(ft, reg.0, declared)?;
            }
        }
        Instr::GetField { src, field_idx, .. } => {
            let t = composite(ft, gen, src.0)?;
            if record_kind(gen.comp_def(&ft.sc, t)) != Some(true) {
                return Err(err("GetField on a non-record"));
            }
            if gen
                .component(&mut ft.sc, t, u32::MAX, u32::from(*field_idx))?
                .is_none()
            {
                return Err(err("field index out of range"));
            }
        }
        Instr::SetField {
            target,
            field_idx,
            value,
        } => {
            let t = composite(ft, gen, target.0)?;
            if record_kind(gen.comp_def(&ft.sc, t)) != Some(true) {
                return Err(err("SetField on a non-record"));
            }
            let declared = gen
                .component(&mut ft.sc, t, u32::MAX, u32::from(*field_idx))?
                .ok_or_else(|| err("field index out of range"))?;
            check_value_ty(ft, value.0, declared)?;
        }
        Instr::NewEnum {
            ty,
            variant,
            arg_regs,
            ..
        } => {
            let t = construct_ty(ft, ty)?;
            let Some(TypeDef::Enum { variants, .. }) = gen.comp_def(&ft.sc, t) else {
                return Err(err("NewEnum on a non-enum type"));
            };
            let n_payloads = variants
                .get(*variant as usize)
                .ok_or_else(|| err("variant index out of range"))?
                .payloads
                .len();
            if arg_regs.len() != n_payloads {
                return Err(err("enum constructor arity mismatch"));
            }
            for (j, reg) in arg_regs.iter().enumerate() {
                let declared = gen
                    .component(&mut ft.sc, t, u32::from(*variant), j as u32)?
                    .ok_or_else(|| err("payload slot out of range"))?;
                check_value_ty(ft, reg.0, declared)?;
            }
        }
        Instr::GetTag { src, .. } => {
            let t = composite(ft, gen, src.0)?;
            if record_kind(gen.comp_def(&ft.sc, t)) != Some(false) {
                return Err(err("GetTag on a non-enum"));
            }
        }
        Instr::GetPayload {
            src, variant, slot, ..
        } => {
            let t = composite(ft, gen, src.0)?;
            let Some(TypeDef::Enum { variants, .. }) = gen.comp_def(&ft.sc, t) else {
                return Err(err("GetPayload on a non-enum"));
            };
            let payloads = &variants
                .get(*variant as usize)
                .ok_or_else(|| err("variant index out of range"))?
                .payloads;
            if (*slot as usize) >= payloads.len() {
                return Err(err("payload slot out of range"));
            }
        }
        Instr::MatchDispatch {
            scrutinee, arms, ..
        } => {
            let t = composite(ft, gen, scrutinee.0)?;
            let Some(TypeDef::Enum { variants, .. }) = gen.comp_def(&ft.sc, t) else {
                return Err(err("match on a non-enum"));
            };
            let n_variants = variants.len();
            for (tag, _) in arms {
                if (*tag as usize) >= n_variants {
                    return Err(err("match arm tag out of range"));
                }
            }
        }
        Instr::CompositeEq { a, b, .. } => {
            // Both operands must be composites of the SAME canonical type (concrete instance id, or the
            // same symbolic application), and that type must be Equatable in this scope.
            let ta = composite(ft, gen, a.0)?;
            let tb = composite(ft, gen, b.0)?;
            if ta != tb {
                return Err(err("CompositeEq operands are different composite types"));
            }
            let caps = gen.caps_of(&mut ft.sc, ta)?;
            if !caps.contains(CapabilityBits::EQUATABLE) {
                return Err(err("CompositeEq on a non-Equatable composite type"));
            }
        }
        _ => {}
    }
    Ok(())
}

/// The `ValueEq`/`ValueCmp` rule: both operands initialized with a **known** static type, the **same**
/// type exactly (exact operand-type equality — two distinct types that each provide the capability are
/// rejected), and that type provides the required capability in this scope (a type parameter only through
/// its declared bounds).
#[allow(clippy::too_many_arguments)]
fn check_value_op<'m>(
    gen: &mut Gen<'m, '_>,
    ft: &mut FnTypes<'m>,
    state: &FrameMap,
    a: u32,
    b: u32,
    needed: CapabilityBits,
    op: &'static str,
    fi: u32,
    pc: u32,
) -> Result<(), VerifyError> {
    require_init(state, &ft.params, a, fi, pc)?;
    require_init(state, &ft.params, b, fi, pc)?;
    let (ta, tb) = match (
        classify(state, a, &ft.params),
        classify(state, b, &ft.params),
    ) {
        (Some(AbsTy::Ty(ta)), Some(AbsTy::Ty(tb))) => (ta, tb),
        _ => return Err(VerifyError::OperandTypeMismatch { what: op }),
    };
    if ta != tb {
        return Err(VerifyError::OperandTypeMismatch { what: op });
    }
    if !gen.caps_of(&mut ft.sc, ta)?.contains(needed) {
        return Err(VerifyError::CapabilityNotAvailable { what: op });
    }
    Ok(())
}

/// The computed entry state of the reachable block that starts at `pc`. Reachability and the fixpoint follow the same
/// successor relation from the same entry, and the fixpoint seeds the entry block and meets the exit state of each
/// visited block into every reachable successor, so every reachable block entry gets a state (or the fixpoint returns
/// an error first). A missing state
/// would mean the analysis did not cover the instruction: it is rejected, never read as a default state (an empty map
/// would stand for the bare parameter baseline, the least constrained state for parameter registers).
fn reachable_in_state(
    in_states: &[Option<FrameMap>],
    fi: u32,
    pc: usize,
) -> Result<&FrameMap, VerifyError> {
    in_states
        .get(pc)
        .and_then(Option::as_ref)
        .ok_or(VerifyError::IncompleteAnalysis {
            func: fi,
            pc: pc as u32,
        })
}

#[allow(clippy::too_many_arguments)]
fn check_reads_and_types<'m>(
    st: &FnStatic<'m>,
    gen: &mut Gen<'m, '_>,
    ft: &mut FnTypes<'m>,
    blocks: &Blocks,
    in_states: &[Option<FrameMap>],
    meter: &mut Meter<'_>,
    obligations: &mut Vec<VmObligation>,
    evidence: &mut InstructionEvidence,
) -> Result<(), VerifyError> {
    let func = st.func;
    let fi = st.fi;
    let reachable = &blocks.reachable;
    let has_iter = ft.has_iter;
    // Positive boundary evidence: this function's bits in the module's flat bitset (allocated before the functions are
    // verified), indexed by the function's own start, so a bit cannot attach to another function; set only where the
    // evidence predicate below holds.
    // The in-state of the instruction being checked: a block's entry state, then, for each following instruction of
    // the block, the previous instruction's transfer applied to it (the same states the fixpoint computed, rebuilt
    // one block at a time instead of being kept for every instruction).
    let mut working: Option<FrameMap> = None;
    for (pc, instr) in func.code.iter().enumerate() {
        if !reachable[pc] {
            continue; // unreachable code: structurally valid already, no dataflow meaning
        }
        // BC-04: charge this pass against the same verifier work budget as the fixpoint. Each reachable
        // instruction costs 1; a direct/native call additionally costs its argument count twice — the
        // call-site validation scans the argument window once for initialization and once for argument
        // types, so a call with many arguments is accounted for, not free.
        let instr_cost = 1 + match *instr {
            Instr::Call { argc, .. }
            | Instr::CallNative { argc, .. }
            | Instr::CallIndirect { argc, .. }
            | Instr::CallNativeT { argc, .. } => 2 * u64::from(argc),
            // A collection extension's window (at most two registers per entry: charged map-sized, before the kind is
            // known) is read by four checks: cells, hidden iteration state, handle conflicts, and the entry types.
            Instr::CollExtend { count, .. } => 8 * u64::from(count),
            // Each capture operand is checked once for initialization and once for its slot type.
            Instr::MakeClosure { ref caps, .. } | Instr::CleanupPushClosure { ref caps, .. } => {
                2 * caps.len() as u64
            }
            _ => 0,
        };
        meter.work(instr_cost)?;
        if blocks.leader[pc] {
            working = Some(reachable_in_state(in_states, fi, pc)?.clone());
        } else {
            // A reachable instruction that does not start a block is reached only from the instruction before it,
            // which is reachable, in the same block, and was checked in the previous iteration.
            let prev = pc - 1;
            let incomplete = VerifyError::IncompleteAnalysis {
                func: fi,
                pc: pc as u32,
            };
            let before = working.as_ref().ok_or(incomplete.clone())?;
            meter.work(1)?;
            let write = transfer_write(st, gen, ft, prev, &func.code[prev], before)?;
            let extra = extra_writes(gen, ft, &func.code[prev], before);
            let w = working.as_mut().ok_or(incomplete)?;
            if let Some((r, v)) = write {
                charged_insert(w, r, v, meter)?;
            }
            for (r, v) in extra.into_iter().flatten() {
                charged_insert(w, r, v, meter)?;
            }
        }
        let state = working.as_ref().ok_or(VerifyError::IncompleteAnalysis {
            func: fi,
            pc: pc as u32,
        })?;
        let pcu = pc as u32;
        let generic = ft.generic();
        // A collection extension reads `per_entry` registers per entry, by the kind of the collection operand (map:
        // 2); recorded for the structural call-window rule. An operand that is not a known collection keeps the
        // map-sized window (the instruction is rejected below in any case).
        let per_entry = match *instr {
            Instr::CollExtend { coll, .. } => {
                let w = match classify(state, coll.0, &ft.params) {
                    Some(AbsTy::Ty(t)) => match gen.coll_parts(&ft.sc, t) {
                        Some((crate::CollCtor::List | crate::CollCtor::Set, _)) => 1u8,
                        _ => 2,
                    },
                    _ => 2,
                };
                if let Some(slot) = ft.extend_width.get_mut(pc) {
                    *slot = w;
                }
                u32::from(w)
            }
            _ => 2,
        };
        // A cell is an internal reference: no instruction may read one as a value (one central check, before every
        // other check, so a misuse is always reported as such). The cell positions are checked below.
        for r in value_reads(instr, per_entry) {
            if is_cellish(classify(state, r, &ft.params)) {
                return Err(VerifyError::CellMisuse { func: fi, pc: pcu });
            }
        }
        // v8: hidden iteration state is read only by its `IterNext` (one central check, before every other).
        let iter_state = match instr {
            Instr::IterNext { state, .. } => Some(state.0),
            _ => None,
        };
        // Hidden state exists only in a function that contains an `IterInit` (the only instruction that creates it;
        // parameters and captures are never iteration state): a structural fact of the code being verified.
        if has_iter {
            for_each_read(instr, per_entry, &mut |r| {
                let own = iter_state.is_some_and(|s| r >= s && r - s < 3);
                if !own && matches!(classify(state, r, &ft.params), Some(AbsTy::Iter { .. })) {
                    return Err(VerifyError::IterStateMisuse { func: fi, pc: pcu });
                }
                Ok(())
            })?;
        }
        // v6: a register that merges a handle-bearing value with another type may not be read in any position (one
        // central check, so a later check never sees a value whose handle provenance was lost in a join).
        for_each_read(instr, per_entry, &mut |r| {
            if matches!(classify(state, r, &ft.params), Some(AbsTy::HandleConflict)) {
                return Err(VerifyError::HandleConfinement {
                    what: "a register that merges a handle-bearing value with another type is read",
                });
            }
            Ok(())
        })?;
        // Composite ops (v3) carry operand vectors → checked by a dedicated helper (by reference).
        if matches!(
            instr,
            Instr::NewRecord { .. }
                | Instr::GetField { .. }
                | Instr::SetField { .. }
                | Instr::NewEnum { .. }
                | Instr::GetTag { .. }
                | Instr::GetPayload { .. }
                | Instr::MatchDispatch { .. }
                | Instr::CompositeEq { .. }
        ) {
            check_composite_op(gen, ft, instr, state, fi, pcu)?;
            continue;
        }
        if matches!(
            instr,
            Instr::CollNew { .. }
                | Instr::CollExtend { .. }
                | Instr::IndexGet { .. }
                | Instr::IndexSet { .. }
                | Instr::Len { .. }
                | Instr::CollKey { .. }
                | Instr::MapMatch { .. }
                | Instr::MapSetInt { .. }
                | Instr::IterInit { .. }
                | Instr::IterNext { .. }
                | Instr::MakeWeak { .. }
                | Instr::Upgrade { .. }
                | Instr::CallNativeT { .. }
        ) {
            check_collection_op(st, gen, ft, instr, state, fi, pcu)?;
            continue;
        }
        let params = &ft.params;
        match *instr {
            Instr::LoadConst { .. } | Instr::Jump { .. } => {}
            Instr::Return { src } => {
                let proven = check_return(
                    state,
                    params,
                    ft.ret,
                    src.map(|r| r.0),
                    generic,
                    fi,
                    pcu,
                    obligations,
                )?;
                if proven {
                    evidence.set_boundary(fi, pc);
                }
            }
            Instr::Move { src, .. } => {
                require_init(state, params, src.0, fi, pcu)?;
                if matches!(
                    classify(state, src.0, params),
                    Some(AbsTy::Ty(VTy::C(t))) if InlineScalar::of(t).is_some()
                ) {
                    evidence.set_scalar_move(fi, pc);
                }
            }
            // Format 13: `IntBits` requires two `Int` operands, as `IntArith` (its sub-operation was validated at
            // decode; a module built in memory can only hold a valid `IntBitsOp`).
            Instr::IntArith { a, b, .. }
            | Instr::IntBits { a, b, .. }
            | Instr::IntCmp { a, b, .. } => {
                require_ty(
                    state,
                    params,
                    a.0,
                    ValTy::Int,
                    generic,
                    fi,
                    pcu,
                    obligations,
                )?;
                require_ty(
                    state,
                    params,
                    b.0,
                    ValTy::Int,
                    generic,
                    fi,
                    pcu,
                    obligations,
                )?;
            }
            Instr::FloatArith { a, b, .. } | Instr::FloatCmp { a, b, .. } => {
                require_ty(
                    state,
                    params,
                    a.0,
                    ValTy::Float,
                    generic,
                    fi,
                    pcu,
                    obligations,
                )?;
                require_ty(
                    state,
                    params,
                    b.0,
                    ValTy::Float,
                    generic,
                    fi,
                    pcu,
                    obligations,
                )?;
            }
            Instr::NegInt { a, .. } => {
                require_ty(
                    state,
                    params,
                    a.0,
                    ValTy::Int,
                    generic,
                    fi,
                    pcu,
                    obligations,
                )?;
            }
            Instr::NegFloat { a, .. } => {
                require_ty(
                    state,
                    params,
                    a.0,
                    ValTy::Float,
                    generic,
                    fi,
                    pcu,
                    obligations,
                )?;
            }
            Instr::Not { a, .. } => {
                require_ty(
                    state,
                    params,
                    a.0,
                    ValTy::Bool,
                    generic,
                    fi,
                    pcu,
                    obligations,
                )?;
            }
            Instr::BoolEq { a, b, .. } => {
                require_ty(
                    state,
                    params,
                    a.0,
                    ValTy::Bool,
                    generic,
                    fi,
                    pcu,
                    obligations,
                )?;
                require_ty(
                    state,
                    params,
                    b.0,
                    ValTy::Bool,
                    generic,
                    fi,
                    pcu,
                    obligations,
                )?;
            }
            Instr::StrEq { a, b, .. } => {
                require_ty(
                    state,
                    params,
                    a.0,
                    ValTy::Str,
                    generic,
                    fi,
                    pcu,
                    obligations,
                )?;
                require_ty(
                    state,
                    params,
                    b.0,
                    ValTy::Str,
                    generic,
                    fi,
                    pcu,
                    obligations,
                )?;
            }
            Instr::JumpIfFalse { cond, .. } => {
                require_ty(
                    state,
                    params,
                    cond.0,
                    ValTy::Bool,
                    generic,
                    fi,
                    pcu,
                    obligations,
                )?;
            }
            Instr::Call {
                base,
                argc,
                func: callee,
                ref targs,
                ..
            } => {
                let call_targs_empty = targs.is_empty();
                // Index/arity/arg-range validated structurally; here, args must be initialized and
                // their types reconciled against the callee's declared parameters — substituted with the
                // call's type arguments (in this scope) for a generic callee.
                require_args_init(state, params, base.0, argc, fi, pcu)?;
                // Positive evidence is possible only for a non-generic callee (its closed signature, no call
                // signature substitution) called from a non-generic function.
                let mut nongeneric_callee = false;
                let callee_params: Vec<VTy> = match ft.call_sigs.get(&pc) {
                    Some((ps, _)) => ps.clone(),
                    None => match st.nongen.get(callee.0 as usize).and_then(|s| s.as_ref()) {
                        Some((ps, _)) => {
                            nongeneric_callee = true;
                            ps.iter().map(|v| VTy::C(*v)).collect()
                        }
                        None => {
                            return Err(VerifyError::TypeArityMismatch {
                                what: "generic callee without a substituted call signature",
                            })
                        }
                    },
                };
                let all_typed = check_call_arg_types(
                    state,
                    params,
                    base.0,
                    argc,
                    &callee_params,
                    generic,
                    fi,
                    pcu,
                    obligations,
                )?;
                if all_typed && nongeneric_callee && !generic && call_targs_empty {
                    evidence.set_boundary(fi, pc);
                }
                // The result type is statically known (callee's declared return) → no obligation.
            }
            Instr::CallNative {
                native, base, argc, ..
            } => {
                if st
                    .native_rets
                    .get(native.0 as usize)
                    .copied()
                    .flatten()
                    .is_none()
                {
                    return Err(VerifyError::NativeReturnUnresolved { func: fi, pc: pcu });
                }
                require_args_init(state, params, base.0, argc, fi, pcu)?;
                // An argument with an abstract static type must provide the native's required
                // capabilities (e.g. `print` needs `Printable`): its concrete type is only known per
                // instantiation, so the requirement is discharged statically through the bounds.
                let need = st
                    .natives
                    .get(native.0 as usize)
                    .map_or(CapabilityBits::empty(), |s| s.arg_caps);
                let declared = st.natives.param_types(native.0 as usize);
                for i in 0..u32::from(argc) {
                    let arg = classify(state, base.0 + i, &ft.params);
                    let param = declared.and_then(|ps| ps.get(i as usize)).copied();
                    // A handle parameter accepts exactly its handle type — a statically known `Handle(h)` — and nothing
                    // else, including a merged `Unknown` (which is never a handle: a join with a handle-bearing value is a
                    // `HandleConflict`, rejected by the central read check).
                    if let Some(ValTy::Handle(h)) = param {
                        if arg != Some(AbsTy::Ty(VTy::C(ValTy::Handle(h)))) {
                            return Err(VerifyError::HandleConfinement {
                                what: "a native handle parameter receives a value of another type",
                            });
                        }
                    }
                    // A merged non-handle `Unknown` argument keeps its inherited run-time check (the native's contract).
                    let Some(AbsTy::Ty(t)) = arg else {
                        continue;
                    };
                    // A handle-bearing value (a handle, or an acquisition wrapper) reaches a native only as an argument
                    // for a parameter of exactly its handle type.
                    if !matches!(param, Some(ValTy::Handle(_)))
                        && vty_handle_bearing(&gen.uni.frozen.entries, t)
                    {
                        return Err(VerifyError::HandleConfinement {
                            what: "a handle-bearing value is passed to a native parameter that is not its handle type",
                        });
                    }
                    // An argument with an abstract static type must provide the native's required capabilities (e.g.
                    // `print` needs `Printable`): its concrete type is only known per instantiation. A concrete argument's
                    // type is checked by the native at run time, except that a handle-bearing one is rejected above.
                    if gen.is_abstract(&ft.sc, t) && !gen.caps_of(&mut ft.sc, t)?.contains(need) {
                        return Err(VerifyError::CapabilityNotAvailable {
                            what: "native argument of an abstract type lacks a required capability",
                        });
                    }
                    // An opaque value has exactly its declared capabilities: an argument statically of an opaque value
                    // type that does not declare the native's required capability is refused here (the run-time check
                    // remains for values whose type was not proven).
                    if matches!(t, VTy::C(ValTy::Opaque(_)))
                        && !gen.caps_of(&mut ft.sc, t)?.contains(need)
                    {
                        return Err(VerifyError::CapabilityNotAvailable {
                            what: "native argument of an opaque value type lacks a required capability",
                        });
                    }
                }
                // Native parameter types are not in the signature (e.g. variadic `print` accepts any
                // printable argument, BC-05); the VM checks each argument against the native's runtime
                // contract. Recorded as one aggregate obligation per call (BC-04 bulk accounting).
                if argc > 0 {
                    obligations.push(VmObligation::CallArgumentTypes {
                        func: fi,
                        pc: pcu,
                        base: base.0,
                        argc,
                    });
                }
                // The native result type is known from the registry → no obligation.
            }
            Instr::ValueEq { a, b, .. } => {
                check_value_op(
                    gen,
                    ft,
                    state,
                    a.0,
                    b.0,
                    CapabilityBits::EQUATABLE,
                    "ValueEq",
                    fi,
                    pcu,
                )?;
            }
            Instr::ValueCmp { a, b, .. } => {
                check_value_op(
                    gen,
                    ft,
                    state,
                    a.0,
                    b.0,
                    CapabilityBits::COMPARABLE,
                    "ValueCmp",
                    fi,
                    pcu,
                )?;
            }
            Instr::CallIndirect { base, argc, callee } => {
                // The callee's static type must be a known function type: an unknown or merged type fails
                // closed (no runtime-only fallback for the callee itself).
                require_init(state, params, callee.0, fi, pcu)?;
                let parts = match classify(state, callee.0, params) {
                    Some(AbsTy::Ty(t)) => Some((t, gen.func_parts(&ft.sc, t))),
                    _ => None,
                };
                let (cparams, _) = match parts {
                    Some((_, Some(p))) => p,
                    Some((t, None)) => {
                        return Err(VerifyError::TypeMismatch {
                            func: fi,
                            pc: pcu,
                            expected: "function",
                            found: t.name(),
                        })
                    }
                    _ => {
                        return Err(VerifyError::TypeMismatch {
                            func: fi,
                            pc: pcu,
                            expected: "function",
                            found: "unknown (merged control-flow join)",
                        })
                    }
                };
                if cparams.len() != usize::from(argc) {
                    return Err(VerifyError::ArityMismatch {
                        func: fi,
                        pc: pcu,
                        expected: cparams.len() as u32,
                        found: u32::from(argc),
                    });
                }
                require_args_init(state, params, base.0, argc, fi, pcu)?;
                let proven_indirect = check_call_arg_types(
                    state,
                    params,
                    base.0,
                    argc,
                    &cparams,
                    generic,
                    fi,
                    pcu,
                    obligations,
                )?;
                // Positive evidence for an indirect call: the argument types are proven against the callee
                // value's static function type; the runtime still checks that the value's signature identity equals it.
                if proven_indirect {
                    evidence.set_boundary(fi, pc);
                }
            }
            Instr::MakeFunc { .. } => {}
            Instr::LoadSelf { .. } => {
                // The active callee's type is its signature (identity), which the closure interned for every executable
                // instance containing `LoadSelf`; an absent identity fails closed.
                if ft.self_ty.is_none() {
                    return Err(VerifyError::InstanceMalformed {
                        what: "signature identity absent from the frozen universe",
                    });
                }
            }
            Instr::CleanupPushDispose { handle, ty } => {
                // The operand holds exactly the handle type whose disposer the entry runs.
                require_init(state, params, handle.0, fi, pcu)?;
                match classify(state, handle.0, params) {
                    Some(AbsTy::Ty(VTy::C(ValTy::Handle(h)))) if h == ty => {}
                    _ => {
                        return Err(VerifyError::CleanupEntryType {
                            func: fi,
                            pc: pcu,
                            what: "disposal operand is not a handle of the entry's handle type",
                        })
                    }
                }
            }
            Instr::CleanupRun { ctx, .. } => {
                if let Some(c) = ctx {
                    require_init(state, params, c.0, fi, pcu)?;
                    if !matches!(
                        classify(state, c.0, params),
                        Some(AbsTy::Ty(VTy::C(ValTy::Error)))
                    ) {
                        return Err(VerifyError::CleanupEntryType {
                            func: fi,
                            pc: pcu,
                            what: "cleanup-run context is not an Error",
                        });
                    }
                }
            }
            Instr::ErrAppend {
                primary, secondary, ..
            } => {
                for r in [primary, secondary] {
                    require_init(state, params, r.0, fi, pcu)?;
                    if !matches!(
                        classify(state, r.0, params),
                        Some(AbsTy::Ty(VTy::C(ValTy::Error)))
                    ) {
                        return Err(VerifyError::CleanupEntryType {
                            func: fi,
                            pc: pcu,
                            what: "error aggregation operand is not an Error",
                        });
                    }
                }
            }
            Instr::MakeClosure {
                func: body,
                ref caps,
                ..
            }
            | Instr::CleanupPushClosure {
                func: body,
                ref caps,
                ..
            } => {
                // Every capture operand is definitely initialized and has exactly its slot's type — a value of it for a
                // value slot, a cell of it for a cell slot: the closure's environment is fixed and well typed from
                // creation on (an unknown or merged type fails closed). A cell in a value slot, or a non-cell in a cell
                // slot, is a cell misuse.
                let expected: &[VTy] = ft.site_caps.get(&pc).map_or(&[], Vec::as_slice);
                if expected.len() != caps.len() {
                    return Err(VerifyError::ClosureContract {
                        func: fi,
                        pc: pcu,
                        what: "capture operand count != closure body capture-slot count",
                    });
                }
                let slots = st
                    .module
                    .functions
                    .get(body.0 as usize)
                    .map_or(&[][..], |b| b.captures.as_slice());
                for (k, (r, want)) in caps.iter().zip(expected).enumerate() {
                    require_init(state, params, r.0, fi, pcu)?;
                    let cell_slot = slots
                        .get(k)
                        .is_some_and(|c| c.kind == crate::CaptureKind::Cell);
                    match (cell_slot, classify(state, r.0, params)) {
                        (false, Some(AbsTy::Ty(t))) | (true, Some(AbsTy::Cell(t)))
                            if t == *want => {}
                        (false, Some(AbsTy::Cell(_) | AbsTy::CellConflict))
                        | (true, Some(AbsTy::Ty(_) | AbsTy::Unknown | AbsTy::CellConflict)) => {
                            return Err(VerifyError::CellMisuse { func: fi, pc: pcu })
                        }
                        _ => {
                            return Err(VerifyError::ClosureContract {
                                func: fi,
                                pc: pcu,
                                what: "capture operand type != capture slot type",
                            })
                        }
                    }
                }
            }
            // The slot index was range-checked by the pre-pass; the result is the slot's type.
            Instr::GetCapture { .. } => {}
            // A new cell: its initial content has exactly the element type (a cell or a merged register was rejected
            // above; an unknown value fails closed).
            Instr::CellNew { src, ty, .. } => {
                require_init(state, params, src.0, fi, pcu)?;
                let elem = typeref_vty(gen, ft, ty);
                match (elem, classify(state, src.0, params)) {
                    (Some(e), Some(AbsTy::Ty(t))) if t == e => {}
                    (_, found) => {
                        return Err(VerifyError::TypeMismatch {
                            func: fi,
                            pc: pcu,
                            expected: elem.map_or("cell element type", |e| e.name()),
                            found: found.map_or("uninitialized", absty_name),
                        })
                    }
                }
            }
            // Format v9: the opened register holds a value of exactly the element type (as `CellNew`'s source); the
            // static open-capable contract (`check_open_registers`) was established before the dataflow.
            Instr::UpvalOpen { src, ty, .. } => {
                require_init(state, params, src.0, fi, pcu)?;
                let elem = typeref_vty(gen, ft, ty);
                match (elem, classify(state, src.0, params)) {
                    (Some(e), Some(AbsTy::Ty(t))) if t == e => {}
                    (_, found) => {
                        return Err(VerifyError::TypeMismatch {
                            func: fi,
                            pc: pcu,
                            expected: elem.map_or("cell element type", |e| e.name()),
                            found: found.map_or("uninitialized", absty_name),
                        })
                    }
                }
            }
            // Checked statically (`check_open_registers`) and in the prepass (closure body, cell slot).
            Instr::UpvalClose { .. } | Instr::GetUpval { .. } => {}
            // The new content is a value of exactly the slot's element type.
            Instr::SetUpval { idx, src } => {
                require_init(state, params, src.0, fi, pcu)?;
                let Some(&e) = ft.cap_tys.get(usize::from(idx)) else {
                    return Err(VerifyError::GetCaptureInvalid { func: fi, pc: pcu });
                };
                match classify(state, src.0, params) {
                    Some(AbsTy::Ty(t)) if t == e => {}
                    Some(AbsTy::Cell(_) | AbsTy::CellConflict) => {
                        return Err(VerifyError::CellMisuse { func: fi, pc: pcu })
                    }
                    found => {
                        return Err(VerifyError::TypeMismatch {
                            func: fi,
                            pc: pcu,
                            expected: e.name(),
                            found: found.map_or("uninitialized", absty_name),
                        })
                    }
                }
            }
            // The cell operand must be a cell (never a value or a merged register).
            Instr::CellGet { cell, .. } => {
                require_init(state, params, cell.0, fi, pcu)?;
                if !matches!(classify(state, cell.0, params), Some(AbsTy::Cell(_))) {
                    return Err(VerifyError::CellMisuse { func: fi, pc: pcu });
                }
            }
            // The cell operand must be a cell, and the new content a value of exactly its element type (a cell of
            // cells is a misuse; an unknown value fails closed).
            Instr::CellSet { cell, src } => {
                require_init(state, params, cell.0, fi, pcu)?;
                require_init(state, params, src.0, fi, pcu)?;
                let Some(AbsTy::Cell(e)) = classify(state, cell.0, params) else {
                    return Err(VerifyError::CellMisuse { func: fi, pc: pcu });
                };
                match classify(state, src.0, params) {
                    Some(AbsTy::Ty(t)) if t == e => {}
                    Some(AbsTy::Cell(_) | AbsTy::CellConflict) => {
                        return Err(VerifyError::CellMisuse { func: fi, pc: pcu })
                    }
                    found => {
                        return Err(VerifyError::TypeMismatch {
                            func: fi,
                            pc: pcu,
                            expected: e.name(),
                            found: found.map_or("uninitialized", absty_name),
                        })
                    }
                }
            }
            // Composite ops carry operand vectors and are checked by `check_composite_op` before this
            // match; they never reach here.
            Instr::NewRecord { .. }
            | Instr::GetField { .. }
            | Instr::SetField { .. }
            | Instr::NewEnum { .. }
            | Instr::GetTag { .. }
            | Instr::GetPayload { .. }
            | Instr::MatchDispatch { .. }
            | Instr::CompositeEq { .. } => {}
            // Format v8: checked by `check_collection_op` before this match; they never reach here.
            Instr::CollNew { .. }
            | Instr::CollExtend { .. }
            | Instr::IndexGet { .. }
            | Instr::IndexSet { .. }
            | Instr::Len { .. }
            | Instr::CollKey { .. }
            | Instr::MapMatch { .. }
            | Instr::MapSetInt { .. }
            | Instr::IterInit { .. }
            | Instr::IterNext { .. }
            | Instr::MakeWeak { .. }
            | Instr::Upgrade { .. }
            | Instr::CallNativeT { .. } => {}
        }
    }
    Ok(())
}

/// Checks a collection or weak-reference instruction's operands (format v8): every operand is initialized and has
/// **exactly** the required type (closed: entry identity; generic: canonical symbolic identity) — collection values
/// carry no runtime type identity, so an unknown type is never accepted and nothing is left to the VM.
#[allow(clippy::too_many_lines)]
fn check_collection_op<'m>(
    st: &FnStatic<'m>,
    gen: &mut Gen<'m, '_>,
    ft: &mut FnTypes<'m>,
    instr: &Instr,
    state: &FrameMap,
    fi: u32,
    pc: u32,
) -> Result<(), VerifyError> {
    use crate::CollCtor as C;
    let err = |what| VerifyError::CollectionContract { func: fi, pc, what };
    // The exact known type of an initialized register.
    let ty_of = |r: u32| -> Result<VTy, VerifyError> {
        require_init(state, &ft.params, r, fi, pc)?;
        match classify(state, r, &ft.params) {
            Some(AbsTy::Ty(t)) => Ok(t),
            Some(AbsTy::Cell(_) | AbsTy::CellConflict) => {
                Err(VerifyError::CellMisuse { func: fi, pc })
            }
            Some(AbsTy::Iter { .. }) => Err(VerifyError::IterStateMisuse { func: fi, pc }),
            Some(AbsTy::HandleConflict) => Err(VerifyError::HandleConfinement {
                what: "a register that merges a handle-bearing value with another type is read",
            }),
            Some(AbsTy::Unknown) | None => Err(err("operand type is not exactly known")),
        }
    };
    let expect = |r: u32, want: VTy, what| -> Result<(), VerifyError> {
        if ty_of(r)? == want {
            Ok(())
        } else {
            Err(err(what))
        }
    };
    let coll_of = |r: u32| -> Result<(C, Vec<VTy>), VerifyError> {
        let t = ty_of(r)?;
        gen.coll_parts(&ft.sc, t)
            .ok_or_else(|| err("operand is not a collection"))
    };
    let int = VTy::C(ValTy::Int);
    match *instr {
        Instr::CollNew { ty, .. } => {
            let t = match ty {
                TypeRef::Instance(i) => VTy::C(ValTy::Coll(i)),
                TypeRef::Open(e) => *ft
                    .open_tys
                    .get(&e)
                    .ok_or_else(|| err("open-TypeExpr index out of range"))?,
            };
            match gen.coll_parts(&ft.sc, t) {
                Some((c, _)) if c.is_collection() => {}
                _ => return Err(err("construction type is not a list, map or set type")),
            }
        }
        Instr::CollExtend { coll, base, count } => {
            let (c, a) = coll_of(coll.0)?;
            let n = u32::from(count);
            let regs = |i: u32| base.0.checked_add(i).ok_or_else(|| err("window overflows"));
            match c {
                C::List | C::Set => {
                    for i in 0..n {
                        expect(regs(i)?, a[0], "element type differs from the collection's")?;
                    }
                }
                C::Map => {
                    // The map window is `2·count` registers (key, value interleaved): it must fit the frame.
                    if u64::from(base.0) + 2 * u64::from(n) > u64::from(st.func.num_registers) {
                        return Err(VerifyError::ArgRangeOutOfFrame { func: fi, pc });
                    }
                    for i in 0..n {
                        expect(regs(2 * i)?, a[0], "key type differs from the map's")?;
                        expect(regs(2 * i + 1)?, a[1], "value type differs from the map's")?;
                    }
                }
                C::Weak => return Err(err("a weak reference is not extensible")),
            }
        }
        Instr::IndexGet { coll, key, .. } => match coll_of(coll.0)? {
            (C::List, _) => expect(key.0, int, "list index is not an Int")?,
            (C::Map, a) => expect(key.0, a[0], "key type differs from the map's")?,
            _ => return Err(err("index read on a set or weak reference")),
        },
        // Format 12: exactly a `Map<Int, val>` receiver (`val` an inline scalar), an `Int` key and a `val` source.
        Instr::MapSetInt { map, key, src, val } => match coll_of(map.0)? {
            (C::Map, a) => {
                if a.first() != Some(&int) {
                    return Err(err(
                        "typed map index write on a map whose key type is not Int",
                    ));
                }
                expect(key.0, int, "typed map index write key is not an Int")?;
                let want = match val {
                    crate::PrimTy::Unit => ValTy::Unit,
                    crate::PrimTy::Bool => ValTy::Bool,
                    crate::PrimTy::Int => ValTy::Int,
                    crate::PrimTy::Float => ValTy::Float,
                    _ => return Err(err("map index write value type is not an inline scalar")),
                };
                if a.get(1) != Some(&VTy::C(want)) {
                    return Err(err(
                        "typed map index write value type differs from the map's",
                    ));
                }
                expect(src.0, VTy::C(want), "value type differs from the map's")?;
            }
            _ => return Err(err("typed map index write on a value that is not a map")),
        },
        Instr::IndexSet { coll, key, src } => match coll_of(coll.0)? {
            (C::List, a) => {
                expect(key.0, int, "list index is not an Int")?;
                expect(src.0, a[0], "element type differs from the list's")?;
            }
            (C::Map, a) => {
                expect(key.0, a[0], "key type differs from the map's")?;
                expect(src.0, a[1], "value type differs from the map's")?;
            }
            _ => return Err(err("index write on a set or weak reference")),
        },
        Instr::Len { coll, .. } if !coll_of(coll.0)?.0.is_collection() => {
            return Err(err("length of a weak reference"));
        }
        // Format 10: the key must have exactly the collection's key (element) type, as the catalog
        // member's signature requires of its window argument; a map operation needs a map, a set operation a set.
        Instr::CollKey { op, coll, key, .. } => match (op.on_map(), op.on_list(), coll_of(coll.0)?)
        {
            (true, false, (C::Map, a)) => expect(key.0, a[0], "key type differs from the map's")?,
            (false, false, (C::Set, a)) => {
                expect(key.0, a[0], "element type differs from the set's")?
            }
            // `List.push`: the pushed value has exactly the list's element type.
            (false, true, (C::List, a)) => {
                expect(key.0, a[0], "element type differs from the list's")?
            }
            _ => return Err(err("collection key operation on the wrong collection kind")),
        },
        // Format 11: a map whose key type is exactly the key's and whose value type is exactly the declared
        // inline scalar `val` (the catalog member's signature, with the `Option` payload the instruction yields).
        Instr::MapMatch { map, key, val, .. } => match coll_of(map.0)? {
            (C::Map, a) => {
                expect(key.0, a[0], "key type differs from the map's")?;
                let want = match val {
                    crate::PrimTy::Unit => ValTy::Unit,
                    crate::PrimTy::Bool => ValTy::Bool,
                    crate::PrimTy::Int => ValTy::Int,
                    crate::PrimTy::Float => ValTy::Float,
                    _ => return Err(err("map match value type is not an inline scalar")),
                };
                if a.get(1) != Some(&VTy::C(want)) {
                    return Err(err("map match value type differs from the map's"));
                }
            }
            _ => return Err(err("map match on a value that is not a map")),
        },
        Instr::IterInit { coll, mode, .. } => {
            let (c, _) = coll_of(coll.0)?;
            if !iter_mode_ok(Some(c), mode) {
                return Err(err("iteration mode does not apply to the collection kind"));
            }
        }
        Instr::IterNext {
            state: sw, dst2, ..
        } => {
            // The three state registers hold one iteration's state, intact, on every incoming path.
            let slot = |i: u32| classify(state, sw.0 + i, &ft.params);
            let Some(AbsTy::Iter {
                coll,
                mode,
                slot: 0,
            }) = slot(0)
            else {
                return Err(VerifyError::IterStateMisuse { func: fi, pc });
            };
            for i in 1..3u8 {
                if slot(u32::from(i))
                    != Some(AbsTy::Iter {
                        coll,
                        mode,
                        slot: i,
                    })
                {
                    return Err(VerifyError::IterStateMisuse { func: fi, pc });
                }
            }
            if mode.yields_pair() != dst2.is_some() {
                return Err(err("second destination present iff the mode yields pairs"));
            }
        }
        Instr::MakeWeak { src, .. } if !coll_of(src.0)?.0.is_collection() => {
            return Err(err("a weak reference names a list, map or set"));
        }
        Instr::Upgrade { src, ty, .. } => {
            let (c, a) = coll_of(src.0)?;
            if c != C::Weak {
                return Err(err("upgrade of a value that is not a weak reference"));
            }
            let declared = match ty {
                TypeRef::Instance(i) => VTy::C(ValTy::Composite(i)),
                TypeRef::Open(e) => *ft
                    .open_tys
                    .get(&e)
                    .ok_or_else(|| err("open-TypeExpr index out of range"))?,
            };
            let option = intrinsic_def(&st.module.type_defs, crate::Intrinsic::Option)
                .ok_or_else(|| err("the module declares no Option intrinsic"))?;
            let want = gen.mk_app_ty(&mut ft.sc, option, vec![a[0]])?;
            if declared != want {
                return Err(err(
                    "upgrade result type is not Option of the weak reference's target",
                ));
            }
        }
        Instr::CallNativeT {
            native,
            base,
            argc,
            ret,
            ..
        } => {
            let ps = st.natives.param_sig(native.0 as usize).ok_or_else(|| {
                err("a typed native call names a native without a parametric signature")
            })?;
            if usize::from(argc) != ps.params.len() {
                return Err(err(
                    "argument count differs from the native's parametric signature",
                ));
            }
            // Every argument exactly typed, then matched against its pattern.
            let mut tys = Vec::with_capacity(ps.params.len());
            for i in 0..u32::from(argc) {
                tys.push(ty_of(base.0 + i)?);
            }
            let mut bind = vec![None; ps.tparams.len()];
            for (p, t) in ps.params.iter().zip(&tys) {
                if !match_nty(gen, &ft.sc, p, *t, &mut bind) {
                    return Err(VerifyError::NativeSignatureMismatch {
                        func: fi,
                        pc,
                        what: "an argument does not match the native's parameter pattern",
                    });
                }
            }
            for (k, need) in ps.tparams.iter().enumerate() {
                let t = bind[k].ok_or_else(|| err("a type parameter is not bound at this site"))?;
                if !gen.caps_of(&mut ft.sc, t)?.contains(*need) {
                    return Err(VerifyError::BoundNotSatisfied {
                        what: "a native type argument does not satisfy its bound",
                    });
                }
            }
            let defs = ResultDefs {
                option: intrinsic_def(&st.module.type_defs, crate::Intrinsic::Option),
                result: intrinsic_def(&st.module.type_defs, crate::Intrinsic::Result),
            };
            let want = subst_nty(gen, &mut ft.sc, &ps.ret, &bind, defs)?
                .ok_or_else(|| err("the native's return type cannot be formed in this module"))?;
            if typeref_vty(gen, ft, ret) != Some(want) {
                return Err(VerifyError::NativeSignatureMismatch {
                    func: fi,
                    pc,
                    what:
                        "the declared return type differs from the native's signature at this site",
                });
            }
        }
        _ => {}
    }
    Ok(())
}

/// The error for a read of a register whose type is a conflicting control-flow join inside a generic
/// function body: the shared body has no runtime fallback for an abstract type, so the join is rejected.
fn conflicting_join() -> VerifyError {
    VerifyError::OperandTypeMismatch {
        what: "conflicting control-flow join in a generic function body",
    }
}

/// Validates a `Return` against the function's declared return type (BC-02, all forms). `src` is the
/// returned register index, or `None` for a value-less return (which yields `Unit` at runtime). The
/// returned type must equal the declared one exactly (a type parameter is not interchangeable with any
/// other type).
#[allow(clippy::too_many_arguments)]
fn check_return(
    state: &FrameMap,
    params: &[VTy],
    ret: VTy,
    src: Option<u32>,
    generic: bool,
    fi: u32,
    pc: u32,
    obligations: &mut Vec<VmObligation>,
) -> Result<bool, VerifyError> {
    match src {
        // A value-less return produces `Unit`. Valid iff the function's declared return is `Unit`
        // (the compiler emits this as the implicit/explicit Unit return); otherwise a value is
        // missing for a non-Unit function.
        None => {
            if ret == VTy::C(ValTy::Unit) {
                Ok(!generic)
            } else {
                Err(VerifyError::MissingReturnValue { func: fi, pc })
            }
        }
        Some(r) => match classify(state, r, params) {
            Some(AbsTy::Cell(_) | AbsTy::CellConflict) => {
                Err(VerifyError::CellMisuse { func: fi, pc })
            }
            Some(AbsTy::Iter { .. }) => Err(VerifyError::IterStateMisuse { func: fi, pc }),
            // Rejected earlier by the central read check; kept explicit (defense in depth).
            Some(AbsTy::HandleConflict) => Err(VerifyError::HandleConfinement {
                what: "a register that merges a handle-bearing value with another type is read",
            }),
            Some(AbsTy::Ty(t)) => {
                if t == ret {
                    // Proven: the returned value's static type is exactly the declared (closed) return type.
                    Ok(!generic && matches!(ret, VTy::C(_)))
                } else {
                    Err(VerifyError::ReturnTypeMismatch {
                        func: fi,
                        pc,
                        expected: ret.name(),
                        found: t.name(),
                    })
                }
            }
            // Returned value's type not statically known (a join conflict): in a non-generic function the
            // VM checks it against the concrete declared return at runtime; in a generic body it is rejected.
            Some(AbsTy::Unknown) => match ret {
                VTy::C(expected) if !generic && !matches!(expected, ValTy::Coll(_)) => {
                    obligations.push(VmObligation::DynamicTypeCheck {
                        func: fi,
                        pc,
                        reg: r,
                        expected,
                    });
                    Ok(false)
                }
                _ => Err(conflicting_join()),
            },
            None => Err(VerifyError::UseOfUninitializedRegister {
                func: fi,
                pc,
                reg: r,
            }),
        },
    }
}

/// Reconciles each direct-call argument register against the callee's declared parameter type (in the
/// caller's scope). A statically-known mismatch is a hard error; in a non-generic caller, an argument whose
/// type is not statically known is recorded once as an aggregate [`VmObligation::CallArgumentTypes`] for
/// the VM to check at runtime; in a generic caller it is rejected.
#[allow(clippy::too_many_arguments)]
fn check_call_arg_types(
    state: &FrameMap,
    params: &[VTy],
    base: u32,
    argc: u16,
    callee_params: &[VTy],
    generic: bool,
    fi: u32,
    pc: u32,
    obligations: &mut Vec<VmObligation>,
) -> Result<bool, VerifyError> {
    let mut any_unknown = false;
    for i in 0..u32::from(argc) {
        // `base + argc <= num_registers <= u32::MAX` was established structurally, so `base + i`
        // cannot overflow. `callee_params.len() == argc` (arity checked structurally; signature/arity
        // consistency checked up front), so the index is in range; fail closed otherwise.
        let Some(&expected) = callee_params.get(i as usize) else {
            return Err(VerifyError::ArityMismatch {
                func: fi,
                pc,
                expected: callee_params.len() as u32,
                found: u32::from(argc),
            });
        };
        match classify(state, base + i, params) {
            Some(AbsTy::Cell(_) | AbsTy::CellConflict) => {
                return Err(VerifyError::CellMisuse { func: fi, pc })
            }
            Some(AbsTy::Iter { .. }) => return Err(VerifyError::IterStateMisuse { func: fi, pc }),
            Some(AbsTy::HandleConflict) => {
                return Err(VerifyError::HandleConfinement {
                    what: "a register that merges a handle-bearing value with another type is read",
                })
            }
            Some(AbsTy::Ty(t)) => {
                if t != expected {
                    return Err(VerifyError::CallArgTypeMismatch {
                        func: fi,
                        pc,
                        arg: i,
                        expected: expected.name(),
                        found: t.name(),
                    });
                }
            }
            Some(AbsTy::Unknown) => {
                if generic || !matches!(expected, VTy::C(v) if !matches!(v, ValTy::Coll(_))) {
                    return Err(conflicting_join());
                }
                any_unknown = true;
            }
            None => {
                // Already reported by require_args_init; keep the invariant explicit.
                return Err(VerifyError::UseOfUninitializedRegister {
                    func: fi,
                    pc,
                    reg: base + i,
                });
            }
        }
    }
    if any_unknown {
        obligations.push(VmObligation::CallArgumentTypes {
            func: fi,
            pc,
            base,
            argc,
        });
        return Ok(false);
    }
    // Every argument's static type is exactly its (closed) parameter type: positive evidence, reported to the caller.
    Ok(callee_params.iter().all(|t| matches!(t, VTy::C(_))))
}

fn require_init(
    state: &FrameMap,
    params: &[VTy],
    r: u32,
    fi: u32,
    pc: u32,
) -> Result<(), VerifyError> {
    match classify(state, r, params) {
        Some(_) => Ok(()),
        None => Err(VerifyError::UseOfUninitializedRegister {
            func: fi,
            pc,
            reg: r,
        }),
    }
}

fn require_args_init(
    state: &FrameMap,
    params: &[VTy],
    base: u32,
    argc: u16,
    fi: u32,
    pc: u32,
) -> Result<(), VerifyError> {
    for off in 0..u32::from(argc) {
        require_init(state, params, base + off, fi, pc)?;
    }
    Ok(())
}

/// Requires register `r` to be initialized, and — when its type is statically known — to equal the
/// concrete type `want`. An `Unknown` type (a join conflict) is recorded as a VM obligation in a
/// non-generic function and rejected in a generic body. A known-but-wrong type is a hard error.
#[allow(clippy::too_many_arguments)]
fn require_ty(
    state: &FrameMap,
    params: &[VTy],
    r: u32,
    want: ValTy,
    generic: bool,
    fi: u32,
    pc: u32,
    obligations: &mut Vec<VmObligation>,
) -> Result<(), VerifyError> {
    match classify(state, r, params) {
        Some(AbsTy::Cell(_) | AbsTy::CellConflict) => Err(VerifyError::CellMisuse { func: fi, pc }),
        Some(AbsTy::Iter { .. }) => Err(VerifyError::IterStateMisuse { func: fi, pc }),
        Some(AbsTy::HandleConflict) => Err(VerifyError::HandleConfinement {
            what: "a register that merges a handle-bearing value with another type is read",
        }),
        Some(AbsTy::Ty(t)) => {
            if t == VTy::C(want) {
                Ok(())
            } else {
                Err(VerifyError::TypeMismatch {
                    func: fi,
                    pc,
                    expected: want.name(),
                    found: t.name(),
                })
            }
        }
        // Initialized but type not statically known (a join conflict). A collection type cannot be checked at run
        // time (no element types are carried), so a join against one is rejected.
        Some(AbsTy::Unknown) => {
            if generic || matches!(want, ValTy::Coll(_)) {
                return Err(conflicting_join());
            }
            obligations.push(VmObligation::DynamicTypeCheck {
                func: fi,
                pc,
                reg: r,
                expected: want,
            });
            Ok(())
        }
        None => Err(VerifyError::UseOfUninitializedRegister {
            func: fi,
            pc,
            reg: r,
        }),
    }
}

// ---- helpers ----------------------------------------------------------------------------

/// All register operands of an instruction (for frame-bounds checking). Call argument windows are
/// bounds-checked separately via `base + argc`.
fn registers_of(instr: &Instr) -> Vec<u32> {
    match instr {
        Instr::LoadConst { dst, .. } => vec![dst.0],
        Instr::Move { dst, src } => vec![dst.0, src.0],
        Instr::IntArith { dst, a, b, .. }
        | Instr::IntBits { dst, a, b, .. }
        | Instr::FloatArith { dst, a, b, .. } => {
            vec![dst.0, a.0, b.0]
        }
        Instr::NegInt { dst, a } | Instr::NegFloat { dst, a } | Instr::Not { dst, a } => {
            vec![dst.0, a.0]
        }
        Instr::IntCmp { dst, a, b, .. }
        | Instr::FloatCmp { dst, a, b, .. }
        | Instr::BoolEq { dst, a, b, .. }
        | Instr::StrEq { dst, a, b, .. }
        | Instr::CompositeEq { dst, a, b, .. }
        | Instr::ValueEq { dst, a, b, .. }
        | Instr::ValueCmp { dst, a, b, .. } => vec![dst.0, a.0, b.0],
        Instr::Jump { .. } => vec![],
        Instr::JumpIfFalse { cond, .. } => vec![cond.0],
        Instr::Call { base, dst, .. } | Instr::CallNative { base, dst, .. } => vec![base.0, dst.0],
        Instr::Return { src } => src.map(|r| vec![r.0]).unwrap_or_default(),
        // Composite ops (v3): include every register operand for frame-bounds checking.
        Instr::NewRecord {
            dst, field_regs, ..
        } => {
            let mut v = vec![dst.0];
            v.extend(field_regs.iter().map(|r| r.0));
            v
        }
        Instr::GetField { dst, src, .. } => vec![dst.0, src.0],
        Instr::SetField { target, value, .. } => vec![target.0, value.0],
        Instr::NewEnum { dst, arg_regs, .. } => {
            let mut v = vec![dst.0];
            v.extend(arg_regs.iter().map(|r| r.0));
            v
        }
        Instr::GetTag { dst, src } => vec![dst.0, src.0],
        Instr::GetPayload { dst, src, .. } => vec![dst.0, src.0],
        Instr::MatchDispatch { scrutinee, .. } => vec![scrutinee.0],
        // Functions and closures (v5).
        Instr::MakeFunc { dst, .. } | Instr::GetCapture { dst, .. } | Instr::LoadSelf { dst } => {
            vec![dst.0]
        }
        Instr::MakeClosure { dst, caps, .. } => {
            let mut v = vec![dst.0];
            v.extend(caps.iter().map(|r| r.0));
            v
        }
        Instr::CallIndirect { base, callee, .. } => vec![base.0, callee.0],
        Instr::CellNew { dst, src, .. } => vec![dst.0, src.0],
        Instr::CellGet { dst, cell } => vec![dst.0, cell.0],
        Instr::CellSet { cell, src } => vec![cell.0, src.0],
        Instr::UpvalOpen { dst, src, .. } => vec![dst.0, src.0],
        Instr::UpvalClose { reg } => vec![reg.0],
        Instr::GetUpval { dst, .. } => vec![dst.0],
        Instr::SetUpval { src, .. } => vec![src.0],
        Instr::CleanupPushClosure { caps, .. } => caps.iter().map(|r| r.0).collect(),
        Instr::CleanupPushDispose { handle, .. } => vec![handle.0],
        Instr::CleanupRun { dst, ctx } => {
            let mut v = vec![dst.0];
            v.extend(ctx.iter().map(|r| r.0));
            v
        }
        Instr::ErrAppend {
            dst,
            primary,
            secondary,
        } => vec![dst.0, primary.0, secondary.0],
        Instr::CollNew { dst, .. } => vec![dst.0],
        Instr::CollExtend { coll, base, .. } => vec![coll.0, base.0],
        Instr::IndexGet { dst, coll, key } => vec![dst.0, coll.0, key.0],
        Instr::IndexSet { coll, key, src }
        | Instr::MapSetInt {
            map: coll,
            key,
            src,
            ..
        } => vec![coll.0, key.0, src.0],
        Instr::Len { dst, coll } => vec![dst.0, coll.0],
        Instr::CollKey { dst, coll, key, .. } => vec![dst.0, coll.0, key.0],
        Instr::MapMatch { map, key, dst, .. } => {
            let mut v = vec![map.0, key.0];
            v.extend(dst.iter().map(|r| r.0));
            v
        }
        Instr::IterInit { state, coll, .. } => vec![state.0, coll.0],
        Instr::IterNext {
            state, dst, dst2, ..
        } => {
            let mut v = vec![state.0, dst.0];
            v.extend(dst2.iter().map(|r| r.0));
            v
        }
        Instr::MakeWeak { dst, src } | Instr::Upgrade { dst, src, .. } => vec![dst.0, src.0],
        Instr::CallNativeT { dst, base, .. } => vec![dst.0, base.0],
    }
}

#[cfg(test)]
#[path = "verify_block_tests.rs"]
mod block_tests;

#[cfg(test)]
#[path = "verify_call_window_tests.rs"]
mod call_window_tests;

#[cfg(test)]
#[path = "verify_window_range_tests.rs"]
mod window_range_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        CodeOffset, Const, ConstIdx, FuncIdx, Instr, IntBitsOp, NativeIdx, NumBinOp, PrimTy, Reg,
    };

    #[test]
    fn a_reachable_instruction_without_a_computed_state_is_rejected() {
        // The read/type pass looks every reachable block's entry state up through `reachable_in_state`. A missing
        // state (not produced by the verifier's own analysis, which covers every reachable block) is rejected
        // with a controlled error naming the instruction, never read as the empty map, which would stand for the bare
        // parameter baseline. An index past the states is rejected the same way.
        let mut written = FrameMap::new();
        written.insert(9, AbsTy::Ty(VTy::C(ValTy::Int)));
        let states = vec![Some(FrameMap::new()), None, Some(written)];
        assert!(reachable_in_state(&states, 4, 0).is_ok_and(|m| m.len() == 0));
        assert!(reachable_in_state(&states, 4, 2).is_ok_and(|m| m.len() == 1));
        assert_eq!(
            reachable_in_state(&states, 4, 1).err(),
            Some(VerifyError::IncompleteAnalysis { func: 4, pc: 1 })
        );
        assert_eq!(
            reachable_in_state(&states, 4, 3).err(),
            Some(VerifyError::IncompleteAnalysis { func: 4, pc: 3 })
        );
        assert_eq!(
            VerifyError::IncompleteAnalysis { func: 4, pc: 1 }.to_string(),
            "function 4 instr 1: the dataflow analysis computed no state for this reachable instruction"
        );
    }

    // ---- builders ----------------------------------------------------------------------

    /// A registry with a single `print`-like native at index 0 (variadic, returns Unit).
    fn print_registry() -> NativeRegistry {
        NativeRegistry::from_sigs(vec![NativeSig {
            arity: NativeArity::AtLeast(0),
            ret: NativeRet::Val(ValTy::Unit),
            arg_caps: CapabilityBits::PRINTABLE,
        }])
    }

    /// A parametric-signature catalog is validated exactly: every malformed shape is refused for its own reason, a
    /// well-formed one is accepted (the check runs on every verification and is allocation-free).
    #[test]
    fn parametric_native_catalogs_are_validated_exactly() {
        use crate::CollCtor as C;
        let list = |t: NTy| NTy::Coll(C::List, vec![t]);
        let one = |sig: ParamSig, arity: u16| {
            NativeRegistry::from_sigs(vec![NativeSig {
                arity: NativeArity::Fixed(arity),
                ret: NativeRet::Val(ValTy::Unit),
                arg_caps: CapabilityBits::empty(),
            }])
            .with_param_sigs(vec![Some(sig)])
        };
        let sig = |n: usize, params: Vec<NTy>, ret: NTy| ParamSig {
            tparams: vec![CapabilityBits::empty(); n],
            params,
            ret,
        };
        let why = |r: NativeRegistry| match check_native_catalog(&r) {
            Err(VerifyError::NativeCatalogMalformed { what }) => what,
            other => panic!("expected a malformed catalog, got {other:?}"),
        };
        // Accepted: `fn<T>(List<T>, T) -> Option<T>`, and two parameters bound in a map.
        assert_eq!(
            check_native_catalog(&one(
                sig(
                    1,
                    vec![list(NTy::TParam(0)), NTy::TParam(0)],
                    NTy::Option(Box::new(NTy::TParam(0)))
                ),
                2
            )),
            Ok(())
        );
        assert_eq!(
            check_native_catalog(&one(
                sig(
                    2,
                    vec![NTy::Coll(C::Map, vec![NTy::TParam(0), NTy::TParam(1)])],
                    NTy::Leaf(ValTy::Int)
                ),
                1
            )),
            Ok(())
        );
        assert!(why(one(
            sig(1, vec![list(NTy::TParam(0))], NTy::Leaf(ValTy::Unit)),
            2
        ))
        .contains("arity differs"));
        assert!(why(one(
            sig(
                1,
                vec![NTy::Option(Box::new(NTy::TParam(0)))],
                NTy::Leaf(ValTy::Unit)
            ),
            1
        ))
        .contains("parameter pattern is malformed"));
        assert!(why(one(
            sig(0, vec![NTy::Leaf(ValTy::Int)], NTy::Coll(C::List, vec![])),
            1
        ))
        .contains("return pattern is malformed"));
        // `T` occurs only bare, never inside a collection parameter: not bound.
        assert!(
            why(one(sig(1, vec![NTy::TParam(0)], NTy::Leaf(ValTy::Unit)), 1))
                .contains("not bound inside")
        );
        // `T` bound only in the return: not bound either.
        assert!(why(one(
            sig(1, vec![NTy::Leaf(ValTy::Int)], list(NTy::TParam(0))),
            1
        ))
        .contains("not bound inside"));
        // An index past the signature's type parameters, in a parameter and in the return.
        assert!(why(one(
            sig(
                1,
                vec![list(NTy::TParam(0)), list(NTy::TParam(1))],
                NTy::Leaf(ValTy::Unit)
            ),
            2
        ))
        .contains("out of range"));
        assert!(
            why(one(sig(1, vec![list(NTy::TParam(0))], NTy::TParam(3)), 1))
                .contains("out of range")
        );
        // Nesting past the depth bound.
        let deep = list(list(list(list(list(NTy::TParam(0))))));
        assert!(why(one(sig(1, vec![deep], NTy::Leaf(ValTy::Unit)), 1))
            .contains("parameter pattern is malformed"));
        // Composite results without type parameters: `fn(String) -> Result<Option<String>, Error>` and
        // `fn(String) -> List<String>` are accepted.
        let s = || NTy::Leaf(ValTy::Str);
        let res = |a: NTy, e: NTy| NTy::Result(Box::new(a), Box::new(e));
        assert_eq!(
            check_native_catalog(&one(
                sig(
                    0,
                    vec![s()],
                    res(NTy::Option(Box::new(s())), NTy::Leaf(ValTy::Error))
                ),
                1
            )),
            Ok(())
        );
        assert_eq!(
            check_native_catalog(&one(sig(0, vec![s()], list(s())), 1)),
            Ok(())
        );
        // A `Result` whose error is not `Error`, a `Result` in a parameter, a handle leaf, and a `Result` nested
        // past the depth bound are refused.
        assert!(
            why(one(sig(0, vec![s()], res(s(), s())), 1)).contains("return pattern is malformed")
        );
        assert!(why(one(
            sig(
                0,
                vec![res(s(), NTy::Leaf(ValTy::Error))],
                NTy::Leaf(ValTy::Unit)
            ),
            1
        ))
        .contains("parameter pattern is malformed"));
        assert!(why(one(sig(0, vec![s()], NTy::Leaf(ValTy::Handle(0))), 1))
            .contains("return pattern is malformed"));
        let deep_res = res(list(list(list(list(s())))), NTy::Leaf(ValTy::Error));
        assert!(why(one(sig(0, vec![s()], deep_res), 1)).contains("return pattern is malformed"));
        let ok_res = res(list(list(list(s()))), NTy::Leaf(ValTy::Error));
        assert_eq!(
            check_native_catalog(&one(sig(0, vec![s()], ok_res), 1)),
            Ok(())
        );
    }

    /// Type-parameter counts around every word boundary of the binding check (63, 64, 65, 127, 128, 255, 256) are
    /// accepted when each parameter is bound inside a collection parameter; 257 can never be (a `TParam` names at most
    /// 256); an index one past the declared count is out of range at each boundary.
    #[test]
    fn parametric_signatures_have_no_type_parameter_cap_below_the_index_range() {
        use crate::CollCtor as C;
        let reg = |tparams: usize, params: Vec<NTy>| {
            NativeRegistry::from_sigs(vec![NativeSig {
                arity: NativeArity::Fixed(params.len() as u16),
                ret: NativeRet::Val(ValTy::Unit),
                arg_caps: CapabilityBits::empty(),
            }])
            .with_param_sigs(vec![Some(ParamSig {
                tparams: vec![CapabilityBits::empty(); tparams],
                params,
                ret: NTy::Leaf(ValTy::Unit),
            })])
        };
        let bound = |n: usize| {
            (0..n)
                .map(|k| NTy::Coll(C::List, vec![NTy::TParam(k as u8)]))
                .collect::<Vec<_>>()
        };
        for n in [1usize, 63, 64, 65, 127, 128, 255, 256] {
            assert_eq!(
                check_native_catalog(&reg(n, bound(n))),
                Ok(()),
                "{n} bound type parameters"
            );
            // One fewer bound: the last parameter is not bound.
            assert!(
                matches!(check_native_catalog(&reg(n, bound(n - 1))),
                    Err(VerifyError::NativeCatalogMalformed { what }) if what.contains("not bound")),
                "{n} declared, {} bound",
                n - 1
            );
            if n < 256 {
                let mut ps = bound(n);
                ps.push(NTy::Coll(C::List, vec![NTy::TParam(n as u8)]));
                assert!(
                    matches!(check_native_catalog(&reg(n, ps)),
                        Err(VerifyError::NativeCatalogMalformed { what }) if what.contains("out of range")),
                    "index {n} with {n} declared"
                );
            }
        }
        // 257 declared: at most 256 can be named, so one is never bound.
        assert!(matches!(check_native_catalog(&reg(257, bound(256))),
            Err(VerifyError::NativeCatalogMalformed { what }) if what.contains("not bound")));
    }

    fn empty_registry() -> NativeRegistry {
        NativeRegistry::new()
    }

    fn one_fn(arity: u16, num_registers: u32, code: Vec<Instr>) -> BytecodeModule {
        let mut m = BytecodeModule::new();
        let mut f = FunctionChunk::new("f", arity);
        f.num_registers = num_registers;
        f.code = code;
        seed_instances(&mut m);
        m.functions.push(f);
        m
    }

    fn int_const_module(code: Vec<Instr>, num_registers: u32) -> BytecodeModule {
        let mut m = BytecodeModule::new();
        m.consts.intern(Const::Int(1)); // ConstIdx(0)
        let mut f = FunctionChunk::new("f", 0);
        f.num_registers = num_registers;
        f.code = code;
        seed_instances(&mut m);
        m.functions.push(f);
        m
    }

    /// Seeds the v4 module instance table: one canonical `App(i, [])` per (non-generic) type def, so a
    /// `TypeRef::Instance(i)` construction resolves to the instance of type-def `i` (instance id ==
    /// type-def index). A no-op for a module with no type defs. Call it after the type defs are pushed
    /// and before `verify` (these tests verify the in-memory module directly, not via decode).
    fn seed_instances(m: &mut BytecodeModule) {
        if !m.closed.is_empty() {
            return; // idempotent: already seeded
        }
        for i in 0..m.type_defs.len() as u32 {
            m.closed.push(crate::ClosedEntry::from(InstanceEntry {
                base: i,
                args: vec![],
            }));
        }
    }

    #[test]
    fn cyclic_type_def_is_rejected() {
        use crate::TypeDef;
        // record Node { next: Node } — direct self-reference is rejected.
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "Node".to_string(),
            params: vec![],
            fields: vec![(
                "next".to_string(),
                TypeExpr::App {
                    base: 0,
                    args: vec![],
                },
            )],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        });
        assert!(matches!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::TypeDefMalformed { .. }
        ));
    }

    #[test]
    fn indirect_cyclic_type_def_is_rejected() {
        use crate::TypeDef;
        // A → B → A (indirect recursion) is rejected.
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "A".to_string(),
            params: vec![],
            fields: vec![(
                "b".to_string(),
                TypeExpr::App {
                    base: 1,
                    args: vec![],
                },
            )],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        });
        m.type_defs.push(TypeDef::Record {
            name: "B".to_string(),
            params: vec![],
            fields: vec![(
                "a".to_string(),
                TypeExpr::App {
                    base: 0,
                    args: vec![],
                },
            )],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        });
        assert!(matches!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::TypeDefMalformed { .. }
        ));
    }

    #[test]
    fn new_record_wrong_field_type_is_rejected() {
        use crate::TypeDef;
        // record P { x: Int } but the constructor supplies a Bool ⇒ composite contract violation.
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "P".to_string(),
            params: vec![],
            fields: vec![("x".to_string(), TypeExpr::Prim(PrimTy::Int))],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        });
        let kb = m.consts.intern(Const::Bool(true));
        let mut f = FunctionChunk::new("main", 0);
        f.num_registers = 2;
        f.code = vec![
            Instr::LoadConst { dst: Reg(1), k: kb },
            Instr::NewRecord {
                dst: Reg(0),
                ty: TypeRef::Instance(0),
                field_regs: vec![Reg(1)], // Bool, but field x is Int
            },
            Instr::Return { src: None },
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        assert!(matches!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::CompositeContract { .. }
        ));
    }

    #[test]
    fn wrong_nominal_type_in_field_is_rejected() {
        use crate::TypeDef;
        // Two distinct record types with identical structure. Constructing `Holder { p: Point }` with a
        // `Thing` value (a different nominal type, even structurally identical) is rejected — nominal
        // identity, not structure, governs (I2). This is the composite-vs-composite mismatch case.
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "Point".to_string(),
            params: vec![],
            fields: vec![("x".to_string(), TypeExpr::Prim(PrimTy::Int))],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        }); // index 0
        m.type_defs.push(TypeDef::Record {
            name: "Thing".to_string(),
            params: vec![],
            fields: vec![("x".to_string(), TypeExpr::Prim(PrimTy::Int))],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        }); // index 1 — same shape, different nominal type
        m.type_defs.push(TypeDef::Record {
            name: "Holder".to_string(),
            params: vec![],
            fields: vec![(
                "p".to_string(),
                TypeExpr::App {
                    base: 0,
                    args: vec![],
                },
            )],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        }); // index 2: p: Point
        let ki = m.consts.intern(Const::Int(1));
        let mut f = FunctionChunk::new("main", 0);
        f.num_registers = 3;
        f.code = vec![
            Instr::LoadConst { dst: Reg(1), k: ki },
            Instr::NewRecord {
                dst: Reg(0),
                ty: TypeRef::Instance(1),
                field_regs: vec![Reg(1)],
            }, // a Thing (Composite(1))
            Instr::NewRecord {
                dst: Reg(2),
                ty: TypeRef::Instance(2),
                field_regs: vec![Reg(0)], // Holder.p expects Point(0), given Thing(1)
            },
            Instr::Return { src: None },
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        assert!(matches!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::CompositeContract { .. }
        ));
    }

    #[test]
    fn composite_eq_same_type_verifies() {
        use crate::TypeDef;
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "Point".to_string(),
            params: vec![],
            fields: vec![("x".to_string(), TypeExpr::Prim(PrimTy::Int))],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        });
        let ki = m.consts.intern(Const::Int(1));
        let mut f = FunctionChunk::new("main", 0);
        f.num_registers = 4;
        f.code = vec![
            Instr::LoadConst { dst: Reg(0), k: ki },
            Instr::NewRecord {
                dst: Reg(1),
                ty: TypeRef::Instance(0),
                field_regs: vec![Reg(0)],
            },
            Instr::NewRecord {
                dst: Reg(2),
                ty: TypeRef::Instance(0),
                field_regs: vec![Reg(0)],
            },
            Instr::CompositeEq {
                ne: false,
                dst: Reg(3),
                a: Reg(1),
                b: Reg(2),
            },
            Instr::Return { src: None },
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        assert!(verify(
            &crate::test_imported(&m, &empty_registry()),
            &empty_registry()
        )
        .is_ok());
    }

    #[test]
    fn composite_eq_different_types_is_rejected() {
        use crate::TypeDef;
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "A".to_string(),
            params: vec![],
            fields: vec![("x".to_string(), TypeExpr::Prim(PrimTy::Int))],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        }); // 0
        m.type_defs.push(TypeDef::Record {
            name: "B".to_string(),
            params: vec![],
            fields: vec![("x".to_string(), TypeExpr::Prim(PrimTy::Int))],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        }); // 1 — different nominal type
        let ki = m.consts.intern(Const::Int(1));
        let mut f = FunctionChunk::new("main", 0);
        f.num_registers = 4;
        f.code = vec![
            Instr::LoadConst { dst: Reg(0), k: ki },
            Instr::NewRecord {
                dst: Reg(1),
                ty: TypeRef::Instance(0),
                field_regs: vec![Reg(0)],
            },
            Instr::NewRecord {
                dst: Reg(2),
                ty: TypeRef::Instance(1),
                field_regs: vec![Reg(0)],
            },
            Instr::CompositeEq {
                ne: false,
                dst: Reg(3),
                a: Reg(1),
                b: Reg(2),
            }, // A vs B
            Instr::Return { src: None },
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        assert!(matches!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::CompositeContract { .. }
        ));
    }

    #[test]
    fn composite_eq_on_non_composite_is_rejected() {
        let m = int_const_module(
            vec![
                Instr::LoadConst {
                    dst: Reg(0),
                    k: crate::ConstIdx(0),
                },
                Instr::CompositeEq {
                    ne: false,
                    dst: Reg(1),
                    a: Reg(0),
                    b: Reg(0),
                },
                Instr::Return { src: None },
            ],
            2,
        );
        assert!(matches!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::CompositeContract { .. }
        ));
    }

    #[test]
    fn get_field_on_non_record_is_rejected() {
        // GetField on an Int operand ⇒ composite contract violation (operand is not a composite).
        let m = int_const_module(
            vec![
                Instr::LoadConst {
                    dst: Reg(0),
                    k: crate::ConstIdx(0),
                },
                Instr::GetField {
                    dst: Reg(1),
                    src: Reg(0),
                    field_idx: 0,
                },
                Instr::Return { src: None },
            ],
            2,
        );
        assert!(matches!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::CompositeContract { .. }
        ));
    }

    #[test]
    fn new_record_bad_typedef_index_is_rejected() {
        // NewRecord referencing a non-existent type-def ⇒ rejected (opacity: no forged nominal id).
        // (The decoder also rejects this; here it is built directly to exercise the verifier path.)
        let mut m = BytecodeModule::new();
        let mut f = FunctionChunk::new("main", 0);
        f.num_registers = 1;
        f.code = vec![
            Instr::NewRecord {
                dst: Reg(0),
                ty: TypeRef::Instance(5), // no type-defs exist
                field_regs: vec![],
            },
            Instr::Return { src: None },
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        assert!(matches!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::CompositeContract { .. }
        ));
    }

    /// Sets the v4 signature of the module's first function, keeping `arity` consistent with the
    /// declared parameter-type count. Hand-built fixtures must declare authoritative signatures.
    fn sig0(m: &mut BytecodeModule, params: Vec<TypeExpr>, ret: TypeExpr) {
        let f = &mut m.functions[0];
        f.arity = params.len() as u16;
        f.params_ty = params;
        f.ret_ty = ret;
    }

    // ---- valid modules (directly constructed, without the decoder) ----------------------

    #[test]
    fn minimal_function_verifies() {
        let m = one_fn(0, 0, vec![Instr::Return { src: None }]);
        assert!(verify(
            &crate::test_imported(&m, &empty_registry()),
            &empty_registry()
        )
        .is_ok());
    }

    #[test]
    fn init_on_all_paths_verifies_and_exposes_module() {
        // if r0 { r1 := k } else { r1 := k }; return r1  — r1 initialized on both paths.
        let m = int_const_module(
            vec![
                Instr::JumpIfFalse {
                    cond: Reg(0),
                    target: CodeOffset(3),
                },
                Instr::LoadConst {
                    dst: Reg(1),
                    k: ConstIdx(0),
                },
                Instr::Jump {
                    target: CodeOffset(4),
                },
                Instr::LoadConst {
                    dst: Reg(1),
                    k: ConstIdx(0),
                },
                Instr::Return { src: Some(Reg(1)) },
            ],
            2,
        );
        // r0 is read as a Bool condition → make it a Bool parameter (v2 typed baseline); the function
        // returns an Int (r1), so its declared return type is Int.
        let mut m = m;
        sig0(
            &mut m,
            vec![TypeExpr::Prim(PrimTy::Bool)],
            TypeExpr::Prim(PrimTy::Int),
        );
        let reg = empty_registry();
        let v = verify(&m, &reg).expect("verifies");
        assert!(std::ptr::eq(v.module(), &m));
        assert!(
            std::ptr::eq(v.natives(), &reg),
            "witness binds the registry"
        );
    }

    #[test]
    fn valid_infinite_loop_with_backedge_verifies() {
        // r0 := true; while r0 { } ; return   — a structurally valid (non-terminating) loop.
        let mut m = BytecodeModule::new();
        m.consts.intern(Const::Bool(true)); // ConstIdx(0)
        let mut f = FunctionChunk::new("f", 0);
        f.num_registers = 1;
        f.code = vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(0),
            },
            Instr::JumpIfFalse {
                cond: Reg(0),
                target: CodeOffset(3),
            },
            Instr::Jump {
                target: CodeOffset(1),
            }, // backedge → infinite loop while r0
            Instr::Return { src: None },
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        assert!(verify(
            &crate::test_imported(&m, &empty_registry()),
            &empty_registry()
        )
        .is_ok());
    }

    #[test]
    fn valid_recursion_verifies() {
        // fn f(a: Int) -> Int { return f(a) }  — direct recursion; the argument (a copy of the Int
        // parameter) matches the callee's declared Int parameter, and the call result matches Int.
        let mut m = one_fn(
            1,
            2,
            vec![
                Instr::Move {
                    dst: Reg(1),
                    src: Reg(0),
                }, // copy param into the arg slot
                Instr::Call {
                    func: FuncIdx(0),
                    base: Reg(1),
                    argc: 1,
                    dst: Reg(1),

                    targs: Vec::new(),
                },
                Instr::Return { src: Some(Reg(1)) },
            ],
        );
        sig0(
            &mut m,
            vec![TypeExpr::Prim(PrimTy::Int)],
            TypeExpr::Prim(PrimTy::Int),
        );
        assert!(verify(
            &crate::test_imported(&m, &empty_registry()),
            &empty_registry()
        )
        .is_ok());
    }

    #[test]
    fn param_typed_use_is_statically_resolved_under_v2() {
        // fn add(a: Int, b: Int) -> Int { return a + b }  — under v2 (ADR-0025) the parameters are
        // typed from the signature, so IntArith on them is proven statically and the return matches
        // Int. No dynamic-type-check obligation remains (this is the C13 / KL-0014 closure at the
        // static level: what the v1 format left as a runtime obligation is now statically settled).
        let mut m = one_fn(
            2,
            3,
            vec![
                Instr::IntArith {
                    op: NumBinOp::Add,
                    dst: Reg(2),
                    a: Reg(0),
                    b: Reg(1),
                },
                Instr::Return { src: Some(Reg(2)) },
            ],
        );
        sig0(
            &mut m,
            vec![TypeExpr::Prim(PrimTy::Int), TypeExpr::Prim(PrimTy::Int)],
            TypeExpr::Prim(PrimTy::Int),
        );
        let reg = empty_registry();
        let __imp2 = crate::test_imported(&m, &reg);
        let v = verify(&__imp2, &reg).expect("verifies");
        assert!(
            v.obligations().is_empty(),
            "typed parameters need no runtime obligation under v2, got {:?}",
            v.obligations()
        );
    }

    #[test]
    fn param_used_at_wrong_type_is_statically_rejected() {
        // fn f(a: Str) -> Str { return a + a }  — a is declared Str but IntArith requires Int; under
        // v2 the parameter baseline is typed, so this is a *statically known-wrong* use → hard error,
        // not a deferred obligation.
        let mut m = one_fn(
            1,
            2,
            vec![
                Instr::IntArith {
                    op: NumBinOp::Add,
                    dst: Reg(1),
                    a: Reg(0),
                    b: Reg(0),
                },
                Instr::Return { src: Some(Reg(1)) },
            ],
        );
        sig0(
            &mut m,
            vec![TypeExpr::Prim(PrimTy::Str)],
            TypeExpr::Prim(PrimTy::Str),
        );
        assert_eq!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::TypeMismatch {
                func: 0,
                pc: 0,
                expected: "Int",
                found: "Str",
            }
        );
    }

    /// Format 13: `IntBits` requires both operands `Int` (a `Float` or `Bool` operand in either position is a static
    /// type mismatch at the instruction) and writes an `Int` (returning it as a `Float` is refused at the return).
    #[test]
    fn int_bits_requires_int_operands_and_writes_an_int() {
        let reg = empty_registry();
        let module = |op: IntBitsOp, pa: PrimTy, pb: PrimTy, ret: PrimTy| {
            let mut m = one_fn(
                2,
                3,
                vec![
                    Instr::IntBits {
                        op,
                        dst: Reg(2),
                        a: Reg(0),
                        b: Reg(1),
                    },
                    Instr::Return { src: Some(Reg(2)) },
                ],
            );
            sig0(
                &mut m,
                vec![TypeExpr::Prim(pa), TypeExpr::Prim(pb)],
                TypeExpr::Prim(ret),
            );
            m
        };
        for op in IntBitsOp::ALL {
            let ok = module(op, PrimTy::Int, PrimTy::Int, PrimTy::Int);
            let imported = crate::test_imported(&ok, &reg);
            let v = verify(&imported, &reg).expect("Int operands verify");
            assert!(v.obligations().is_empty(), "{op:?}: {:?}", v.obligations());
            for (pa, pb, found) in [
                (PrimTy::Float, PrimTy::Int, "Float"),
                (PrimTy::Int, PrimTy::Float, "Float"),
                (PrimTy::Bool, PrimTy::Int, "Bool"),
                (PrimTy::Int, PrimTy::Bool, "Bool"),
            ] {
                let bad = module(op, pa, pb, PrimTy::Int);
                assert_eq!(
                    verify(&crate::test_imported(&bad, &reg), &reg).unwrap_err(),
                    VerifyError::TypeMismatch {
                        func: 0,
                        pc: 0,
                        expected: "Int",
                        found,
                    },
                    "{op:?} with operands {pa:?}, {pb:?}"
                );
            }
            // Returned as a `Float`, the result is refused exactly as an `IntArith` result in the same place: both
            // write an `Int`.
            let float_ret = module(op, PrimTy::Int, PrimTy::Int, PrimTy::Float);
            let mut arith_ret = float_ret.clone();
            arith_ret.functions[0].code[0] = Instr::IntArith {
                op: NumBinOp::Add,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            };
            let bits_err = verify(&crate::test_imported(&float_ret, &reg), &reg).unwrap_err();
            let arith_err = verify(&crate::test_imported(&arith_ret, &reg), &reg).unwrap_err();
            assert_eq!(bits_err, arith_err, "{op:?}: the result is an Int");
        }
    }

    #[test]
    fn signature_arity_inconsistency_is_rejected() {
        // Declared parameter count (2) disagrees with arity (1): rejected before any dataflow.
        let mut m = one_fn(0, 1, vec![Instr::Return { src: None }]);
        m.functions[0].arity = 1;
        m.functions[0].params_ty = vec![TypeExpr::Prim(PrimTy::Int), TypeExpr::Prim(PrimTy::Int)];
        assert_eq!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::SignatureArityMismatch {
                func: 0,
                declared_params: 2,
                arity: 1,
            }
        );
    }

    #[test]
    fn call_argument_wrong_type_is_statically_rejected() {
        // f0 calls f1(x: Str) with an Int argument (a loaded Int constant): the argument's static type
        // disagrees with the callee's declared parameter → hard error (v2 direct-call reconciliation).
        let mut m = BytecodeModule::new();
        m.consts.intern(Const::Int(1)); // ConstIdx(0)
        let mut f0 = FunctionChunk::new("f0", 0);
        f0.num_registers = 1;
        f0.ret_ty = TypeExpr::Prim(PrimTy::Unit);
        f0.code = vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(0),
            },
            Instr::Call {
                func: FuncIdx(1),
                base: Reg(0),
                argc: 1,
                dst: Reg(0),

                targs: Vec::new(),
            },
            Instr::Return { src: None },
        ];
        let mut f1 = FunctionChunk::new("f1", 1);
        f1.num_registers = 1;
        f1.params_ty = vec![TypeExpr::Prim(PrimTy::Str)];
        f1.ret_ty = TypeExpr::Prim(PrimTy::Str);
        f1.code = vec![Instr::Return { src: Some(Reg(0)) }];
        m.functions.push(f0);
        m.functions.push(f1);
        assert_eq!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::CallArgTypeMismatch {
                func: 0,
                pc: 1,
                arg: 0,
                expected: "Str",
                found: "Int",
            }
        );
    }

    #[test]
    fn return_wrong_type_is_statically_rejected() {
        // fn f() -> Int { return <Int const as Str?> }  — declare ret Str but return an Int const.
        let mut m = int_const_module(
            vec![
                Instr::LoadConst {
                    dst: Reg(0),
                    k: ConstIdx(0),
                },
                Instr::Return { src: Some(Reg(0)) },
            ],
            1,
        );
        sig0(&mut m, vec![], TypeExpr::Prim(PrimTy::Str)); // declared return Str, but r0 is an Int constant
        assert_eq!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::ReturnTypeMismatch {
                func: 0,
                pc: 1,
                expected: "Str",
                found: "Int",
            }
        );
    }

    #[test]
    fn missing_return_value_in_non_unit_function_is_rejected() {
        // fn f() -> Int { return }  — a value-less return in a non-Unit function.
        let mut m = one_fn(0, 0, vec![Instr::Return { src: None }]);
        sig0(&mut m, vec![], TypeExpr::Prim(PrimTy::Int));
        assert_eq!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::MissingReturnValue { func: 0, pc: 0 }
        );
    }

    #[test]
    fn native_call_verifies() {
        // print(r0) where r0 is a loaded constant.
        let m = int_const_module(
            vec![
                Instr::LoadConst {
                    dst: Reg(0),
                    k: ConstIdx(0),
                },
                Instr::CallNative {
                    native: NativeIdx(0),
                    base: Reg(0),
                    argc: 1,
                    dst: Reg(1),
                },
                Instr::Return { src: None },
            ],
            2,
        );
        assert!(verify(
            &crate::test_imported(&m, &print_registry()),
            &print_registry()
        )
        .is_ok());
    }

    // ---- invalid modules ----------------------------------------------------------------

    #[test]
    fn read_of_uninitialized_register_rejected() {
        let m = one_fn(0, 1, vec![Instr::Return { src: Some(Reg(0)) }]);
        assert_eq!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::UseOfUninitializedRegister {
                func: 0,
                pc: 0,
                reg: 0
            }
        );
    }

    #[test]
    fn init_on_only_one_path_rejected() {
        // if r0 { r1 := k } else { } ; return r1  — r1 initialized on only one path.
        let mut m = int_const_module(
            vec![
                Instr::JumpIfFalse {
                    cond: Reg(0),
                    target: CodeOffset(3),
                },
                Instr::LoadConst {
                    dst: Reg(1),
                    k: ConstIdx(0),
                },
                Instr::Jump {
                    target: CodeOffset(4),
                },
                Instr::Move {
                    dst: Reg(0),
                    src: Reg(0),
                }, // else branch: does not initialize r1
                Instr::Return { src: Some(Reg(1)) },
            ],
            2,
        );
        sig0(
            &mut m,
            vec![TypeExpr::Prim(PrimTy::Bool)],
            TypeExpr::Prim(PrimTy::Int),
        ); // r0 is a Bool parameter (initialized)
        assert_eq!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::UseOfUninitializedRegister {
                func: 0,
                pc: 4,
                reg: 1
            }
        );
    }

    #[test]
    fn register_out_of_frame_rejected() {
        let m = one_fn(0, 1, vec![Instr::Return { src: Some(Reg(5)) }]);
        assert!(matches!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::RegisterOutOfFrame { reg: 5, .. }
        ));
    }

    #[test]
    fn const_index_out_of_range_rejected() {
        // Empty pool, LoadConst references ConstIdx(9).
        let m = one_fn(
            0,
            1,
            vec![
                Instr::LoadConst {
                    dst: Reg(0),
                    k: ConstIdx(9),
                },
                Instr::Return { src: None },
            ],
        );
        assert_eq!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::ConstIndexOutOfRange { func: 0, pc: 0 }
        );
    }

    #[test]
    fn invalid_arg_range_rejected() {
        // base + argc overflows the frame (1 + 5 > 2).
        let m = one_fn(
            0,
            2,
            vec![
                Instr::CallNative {
                    native: NativeIdx(0),
                    base: Reg(1),
                    argc: 5,
                    dst: Reg(0),
                },
                Instr::Return { src: None },
            ],
        );
        assert_eq!(
            verify(
                &crate::test_imported(&m, &print_registry()),
                &print_registry()
            )
            .unwrap_err(),
            VerifyError::ArgRangeOutOfFrame { func: 0, pc: 0 }
        );
    }

    #[test]
    fn call_arity_mismatch_rejected() {
        // f0 calls f1 (arity 1) with 0 arguments.
        let mut m = BytecodeModule::new();
        let mut f0 = FunctionChunk::new("f0", 0);
        f0.num_registers = 1;
        f0.code = vec![
            Instr::Call {
                func: FuncIdx(1),
                base: Reg(0),
                argc: 0,
                dst: Reg(0),

                targs: Vec::new(),
            },
            Instr::Return { src: None },
        ];
        let mut f1 = FunctionChunk::new("f1", 1);
        f1.params_ty = vec![TypeExpr::Prim(PrimTy::Int)];
        f1.num_registers = 1;
        f1.code = vec![Instr::Return { src: None }];
        m.functions.push(f0);
        m.functions.push(f1);
        assert_eq!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::ArityMismatch {
                func: 0,
                pc: 0,
                expected: 1,
                found: 0
            }
        );
    }

    #[test]
    fn native_arity_mismatch_rejected() {
        // A fixed-arity-2 native called with 1 argument.
        let nat = NativeRegistry::from_sigs(vec![NativeSig {
            arity: NativeArity::Fixed(2),
            ret: NativeRet::Val(ValTy::Unit),
            arg_caps: CapabilityBits::empty(),
        }]);
        let m = one_fn(
            0,
            2,
            vec![
                Instr::CallNative {
                    native: NativeIdx(0),
                    base: Reg(0),
                    argc: 1,
                    dst: Reg(1),
                },
                Instr::Return { src: None },
            ],
        );
        assert_eq!(
            verify(&crate::test_imported(&m, &nat), &nat).unwrap_err(),
            VerifyError::ArityMismatch {
                func: 0,
                pc: 0,
                expected: 2,
                found: 1
            }
        );
    }

    #[test]
    fn invalid_native_index_rejected() {
        let m = one_fn(
            0,
            1,
            vec![
                Instr::CallNative {
                    native: NativeIdx(3),
                    base: Reg(0),
                    argc: 0,
                    dst: Reg(0),
                },
                Instr::Return { src: None },
            ],
        );
        assert_eq!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::NativeIndexOutOfRange { func: 0, pc: 0 }
        );
    }

    #[test]
    fn invalid_jump_target_rejected() {
        let m = one_fn(
            0,
            0,
            vec![Instr::Jump {
                target: CodeOffset(9),
            }],
        );
        assert_eq!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::JumpTargetOutOfRange {
                func: 0,
                pc: 0,
                target: 9
            }
        );
    }

    #[test]
    fn invalid_fallthrough_rejected() {
        // A non-terminator at the end: execution would fall off the code.
        let m = int_const_module(
            vec![Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(0),
            }],
            1,
        );
        assert_eq!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::InvalidFallthrough { func: 0, pc: 0 }
        );
    }

    #[test]
    fn unreachable_but_structurally_invalid_is_rejected() {
        // Instruction 1 is unreachable (after Return) yet structurally invalid (bad const index):
        // structural validity applies to every instruction.
        let m = one_fn(
            0,
            1,
            vec![
                Instr::Return { src: None },
                Instr::LoadConst {
                    dst: Reg(0),
                    k: ConstIdx(9),
                },
            ],
        );
        assert_eq!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::ConstIndexOutOfRange { func: 0, pc: 1 }
        );
    }

    #[test]
    fn verifiable_type_mismatch_rejected() {
        // Two Int constants compared with StrEq → statically known wrong type.
        let m = int_const_module(
            vec![
                Instr::LoadConst {
                    dst: Reg(0),
                    k: ConstIdx(0),
                },
                Instr::LoadConst {
                    dst: Reg(1),
                    k: ConstIdx(0),
                },
                Instr::StrEq {
                    ne: false,
                    dst: Reg(2),
                    a: Reg(0),
                    b: Reg(1),
                },
                Instr::Return { src: None },
            ],
            3,
        );
        assert_eq!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::TypeMismatch {
                func: 0,
                pc: 2,
                expected: "Str",
                found: "Int"
            }
        );
    }

    #[test]
    fn verifier_budget_rejects_excessive_instructions() {
        // A module whose total instruction count exceeds the budget is rejected before the analysis.
        let m = one_fn(
            0,
            1,
            vec![
                Instr::Return { src: None },
                Instr::Return { src: None },
                Instr::Return { src: None },
            ],
        );
        let limits = VerifyLimits {
            max_total_instructions: 2,
            ..VerifyLimits::default()
        };
        assert_eq!(
            verify_with_limits(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry(),
                &limits
            )
            .unwrap_err(),
            VerifyError::ResourceLimitExceeded {
                what: "total instructions"
            }
        );
    }

    #[test]
    fn verifier_work_and_instruction_totals_are_exact() {
        // `r0 := 1; return` is one block. The positive boundary evidence is charged first: one 64-bit word per bitset (boundary, scalar Move)
        // and one function: 3. The fixpoint charges 1 for the block visit, 1 per instruction transferred (2) and 1 for the
        // insertion of r0 into the empty state: 4. The read/type pass charges 1 per instruction (2), then replays pc 0 to
        // rebuild the state of pc 1: 1 for the transfer and 1 for the insertion (2): 4. v7: the call-window rule charges
        // the same module-wide counter 1 per instruction for its leader pass (2), 1 for the single block's visit, and 1
        // per instruction (2; no reads, no successors): 5. 16 units in all. The module has 2 instructions.
        let m = int_const_module(
            vec![
                Instr::LoadConst {
                    dst: Reg(0),
                    k: ConstIdx(0),
                },
                Instr::Return { src: None },
            ],
            1,
        );
        let lim = |work: u64, instrs: u64| VerifyLimits {
            max_fixpoint_work: work,
            max_total_instructions: instrs,
            ..VerifyLimits::default()
        };
        let reg = empty_registry();
        assert_eq!(evidence_words(&m), 3);
        assert_eq!(call_free_call_window_work(&m), 5);
        assert!(verify_with_limits(&crate::test_imported(&m, &reg), &reg, &lim(16, 2)).is_ok());
        let __imp3 = crate::test_imported(&m, &reg);
        let what = |w: u64| match verify_with_limits(&__imp3, &reg, &lim(w, 2)).unwrap_err() {
            VerifyError::ResourceLimitExceeded { what } => what,
            other => panic!("{other:?}"),
        };
        for w in 1..=2 {
            assert_eq!(what(w), "boundary evidence work", "{w}");
        }
        for w in 3..=6 {
            assert_eq!(what(w), "fixpoint work", "{w}");
        }
        for w in 7..=10 {
            assert_eq!(what(w), "read/type analysis work", "{w}");
        }
        for w in 11..=15 {
            assert_eq!(what(w), "call-window analysis work", "{w}");
        }
        assert_eq!(
            verify_with_limits(&crate::test_imported(&m, &reg), &reg, &lim(16, 1)).unwrap_err(),
            VerifyError::ResourceLimitExceeded {
                what: "total instructions"
            }
        );
    }

    #[test]
    fn verifier_budget_accounts_for_call_site_argument_work() {
        // BC-04: the read/type pass scans each call's argument window (initialization +
        // types), so a call with many arguments is charged against the verifier work budget. The
        // fixpoint for this module is tiny, so a budget that admits the fixpoint but not the call-site
        // scan is rejected specifically as "read/type analysis work".
        const N: u16 = 50;
        let mut m = BytecodeModule::new();
        // Caller f0(a0..a49: Int) -> Unit { f1(a0..a49); return }  — passes its own parameters.
        let mut f0 = FunctionChunk::new("f0", N);
        f0.params_ty = vec![TypeExpr::Prim(PrimTy::Int); N as usize];
        f0.ret_ty = TypeExpr::Prim(PrimTy::Unit);
        f0.num_registers = u32::from(N) + 1;
        f0.code = vec![
            Instr::Call {
                func: FuncIdx(1),
                base: Reg(0),
                argc: N,
                dst: Reg(u32::from(N)),
                targs: Vec::new(),
            },
            Instr::Return { src: None },
        ];
        // Callee f1(p0..p49: Int) -> Int { return p0 }
        let mut f1 = FunctionChunk::new("f1", N);
        f1.params_ty = vec![TypeExpr::Prim(PrimTy::Int); N as usize];
        f1.ret_ty = TypeExpr::Prim(PrimTy::Int);
        f1.num_registers = u32::from(N);
        f1.code = vec![Instr::Return { src: Some(Reg(0)) }];
        m.functions.push(f0);
        m.functions.push(f1);

        // Generous budget: verifies.
        assert!(verify(
            &crate::test_imported(&m, &empty_registry()),
            &empty_registry()
        )
        .is_ok());
        // A budget that admits the (tiny) fixpoint but not the call-site argument scan is rejected.
        let limits = VerifyLimits {
            max_fixpoint_work: 60,
            ..VerifyLimits::default()
        };
        assert_eq!(
            verify_with_limits(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry(),
                &limits
            )
            .unwrap_err(),
            VerifyError::ResourceLimitExceeded {
                what: "read/type analysis work"
            }
        );
    }

    #[test]
    fn verifier_budget_rejects_excessive_fixpoint_work() {
        // A loop makes the fixpoint iterate; a tiny work budget stops it with a controlled error.
        let mut m = BytecodeModule::new();
        m.consts.intern(Const::Bool(true));
        let mut f = FunctionChunk::new("f", 0);
        f.num_registers = 1;
        f.code = vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(0),
            },
            Instr::JumpIfFalse {
                cond: Reg(0),
                target: CodeOffset(3),
            },
            Instr::Jump {
                target: CodeOffset(0),
            },
            Instr::Return { src: None },
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        // The boundary evidence's charge (taken first) fits exactly; the fixpoint then exceeds the budget.
        let limits = VerifyLimits {
            max_fixpoint_work: evidence_words(&m),
            ..VerifyLimits::default()
        };
        assert_eq!(
            verify_with_limits(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry(),
                &limits
            )
            .unwrap_err(),
            VerifyError::ResourceLimitExceeded {
                what: "fixpoint work"
            }
        );
    }

    #[test]
    fn empty_function_rejected() {
        let m = one_fn(0, 0, vec![]);
        assert_eq!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::EmptyFunctionCode { func: 0 }
        );
    }

    #[test]
    fn error_displays_human_readable() {
        let e = VerifyError::UseOfUninitializedRegister {
            func: 1,
            pc: 2,
            reg: 3,
        };
        assert!(e.to_string().contains("uninitialized register r3"));
    }

    // ---- resource safety — no allocation proportional to num_registers ------------

    #[test]
    fn huge_num_registers_with_uninit_read_is_rejected_cheaply() {
        // A directly-constructed module declaring the maximum frame and reading a never-written
        // high register. The sparse analysis must reject it with a controlled error and WITHOUT
        // allocating a frame of u32::MAX registers (this test would OOM under a dense frame).
        let m = one_fn(
            0,
            u32::MAX,
            vec![Instr::Return {
                src: Some(Reg(u32::MAX - 1)),
            }],
        );
        assert_eq!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::UseOfUninitializedRegister {
                func: 0,
                pc: 0,
                reg: u32::MAX - 1
            }
        );
    }

    #[test]
    fn huge_num_registers_with_valid_high_register_is_cheap() {
        // Writing then reading a very high register index is fine and allocates O(1) map entries,
        // not O(num_registers).
        let r = 3_000_000_000u32;
        let mut m = int_const_module(
            vec![
                Instr::LoadConst {
                    dst: Reg(r),
                    k: ConstIdx(0),
                },
                Instr::Return { src: Some(Reg(r)) },
            ],
            u32::MAX,
        );
        sig0(&mut m, vec![], TypeExpr::Prim(PrimTy::Int)); // returns an Int constant
        assert!(verify(
            &crate::test_imported(&m, &empty_registry()),
            &empty_registry()
        )
        .is_ok());
    }

    // ---- dataflow / fixed-point correctness ---------------------------------------

    #[test]
    fn loop_body_write_does_not_justify_first_iteration_read() {
        // while cond { use r1 (uninitialized on the first iteration); r1 := k }
        // The later write must NOT justify the earlier read on the first iteration.
        let mut m = BytecodeModule::new();
        m.consts.intern(Const::Bool(true)); // 0
        m.consts.intern(Const::Int(1)); // 1
        let mut f = FunctionChunk::new("f", 0);
        f.num_registers = 3;
        f.code = vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(0),
            }, // 0: cond := true
            Instr::JumpIfFalse {
                cond: Reg(0),
                target: CodeOffset(5),
            }, // 1: exit
            Instr::Move {
                dst: Reg(2),
                src: Reg(1),
            }, // 2: read r1 (uninit on 1st iter)
            Instr::LoadConst {
                dst: Reg(1),
                k: ConstIdx(1),
            }, // 3: r1 := k (too late)
            Instr::Jump {
                target: CodeOffset(1),
            }, // 4: backedge
            Instr::Return { src: None }, // 5
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        assert_eq!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::UseOfUninitializedRegister {
                func: 0,
                pc: 2,
                reg: 1
            }
        );
    }

    #[test]
    fn backedge_to_entry_preserves_parameter_init() {
        // fn f(p: Bool) { while p { } }  — the entry instruction is the loop header; the backedge to
        // instruction 0 must keep the parameter initialized.
        let mut m = one_fn(
            1,
            1,
            vec![
                Instr::JumpIfFalse {
                    cond: Reg(0),
                    target: CodeOffset(2),
                }, // 0: header reads param p
                Instr::Jump {
                    target: CodeOffset(0),
                }, // 1: backedge to entry
                Instr::Return { src: None }, // 2
            ],
        );
        sig0(
            &mut m,
            vec![TypeExpr::Prim(PrimTy::Bool)],
            TypeExpr::Prim(PrimTy::Unit),
        );
        assert!(verify(
            &crate::test_imported(&m, &empty_registry()),
            &empty_registry()
        )
        .is_ok());
    }

    #[test]
    fn backedge_to_entry_does_not_justify_header_read() {
        // Infinite loop whose header reads r0 (not a parameter), written only by the header itself.
        // On the first iteration r0 is uninitialized → rejected; the backedge must not corrupt the
        // entry state into appearing initialized.
        let m = one_fn(
            0,
            1,
            vec![
                Instr::NegInt {
                    dst: Reg(0),
                    a: Reg(0),
                }, // 0: reads r0 (uninit 1st iter)
                Instr::Jump {
                    target: CodeOffset(0),
                }, // 1: backedge
            ],
        );
        assert_eq!(
            verify(
                &crate::test_imported(&m, &empty_registry()),
                &empty_registry()
            )
            .unwrap_err(),
            VerifyError::UseOfUninitializedRegister {
                func: 0,
                pc: 0,
                reg: 0
            }
        );
    }

    #[test]
    fn nested_joins_with_multiple_predecessors_verify() {
        // Two sequential diamonds; r1 is initialized on every path, and several instructions have
        // multiple predecessors (joins at 4 and 7).
        let m = {
            let mut m = BytecodeModule::new();
            m.consts.intern(Const::Int(1)); // 0
            let mut f = FunctionChunk::new("f", 1); // r0 = Bool param (condition)
            f.params_ty = vec![TypeExpr::Prim(PrimTy::Bool)];
            f.ret_ty = TypeExpr::Prim(PrimTy::Int); // returns r1 (an Int constant)
            f.num_registers = 2;
            f.code = vec![
                Instr::JumpIfFalse {
                    cond: Reg(0),
                    target: CodeOffset(3),
                }, // 0
                Instr::LoadConst {
                    dst: Reg(1),
                    k: ConstIdx(0),
                }, // 1
                Instr::Jump {
                    target: CodeOffset(4),
                }, // 2
                Instr::LoadConst {
                    dst: Reg(1),
                    k: ConstIdx(0),
                }, // 3
                Instr::JumpIfFalse {
                    cond: Reg(0),
                    target: CodeOffset(6),
                }, // 4 (join of 2,3)
                Instr::Jump {
                    target: CodeOffset(7),
                }, // 5
                Instr::Move {
                    dst: Reg(1),
                    src: Reg(1),
                }, // 6 (reads r1, init on all paths)
                Instr::Return { src: Some(Reg(1)) }, // 7 (join of 5,6)
            ];
            seed_instances(&mut m);
            m.functions.push(f);
            m
        };
        assert!(verify(
            &crate::test_imported(&m, &empty_registry()),
            &empty_registry()
        )
        .is_ok());
    }

    // ---- dynamic type obligations -------------------------------------------------

    #[test]
    fn native_call_records_argument_obligation_but_not_return() {
        // A native call records a CallArgumentTypes obligation (the native's parameter types are not
        // in the signature — `print` is variadic/any, BC-05 — so the VM checks arguments at runtime).
        // Under v2 the result type is known from the registry, so **no** CallReturnType is emitted.
        let m = int_const_module(
            vec![
                Instr::LoadConst {
                    dst: Reg(0),
                    k: ConstIdx(0),
                },
                Instr::CallNative {
                    native: NativeIdx(0),
                    base: Reg(0),
                    argc: 1,
                    dst: Reg(1),
                },
                Instr::Return { src: None },
            ],
            2,
        );
        let reg = print_registry();
        let __imp4 = crate::test_imported(&m, &reg);
        let v = verify(&__imp4, &reg).expect("verifies");
        assert!(v.obligations().iter().any(|o| matches!(
            o,
            VmObligation::CallArgumentTypes {
                func: 0,
                pc: 1,
                base: 0,
                argc: 1
            }
        )));
        assert!(
            !v.obligations()
                .iter()
                .any(|o| matches!(o, VmObligation::CallReturnType { .. })),
            "v2 does not emit CallReturnType (result type is statically known)"
        );
    }

    #[test]
    fn dynamic_type_check_obligation_identifies_operand() {
        // Under v2, parameters and call results are typed, so the only statically-unknown value is a
        // join of two different concrete types. Here r1 is Int on one branch and Str on the other;
        // using it in IntArith at the join is not statically provable → a DynamicTypeCheck obligation
        // (expected Int) identifies the operand for the VM to check at runtime.
        let mut m = BytecodeModule::new();
        m.consts.intern(Const::Int(1)); // ConstIdx(0) : Int
        m.consts.intern(Const::Str("x".to_string())); // ConstIdx(1) : Str
        let mut f = FunctionChunk::new("f", 1); // r0 = Bool condition parameter
        f.params_ty = vec![TypeExpr::Prim(PrimTy::Bool)];
        f.ret_ty = TypeExpr::Prim(PrimTy::Unit);
        f.num_registers = 3;
        f.code = vec![
            Instr::JumpIfFalse {
                cond: Reg(0),
                target: CodeOffset(3),
            }, // 0
            Instr::LoadConst {
                dst: Reg(1),
                k: ConstIdx(0),
            }, // 1: r1 := Int
            Instr::Jump {
                target: CodeOffset(4),
            }, // 2
            Instr::LoadConst {
                dst: Reg(1),
                k: ConstIdx(1),
            }, // 3: r1 := Str
            Instr::IntArith {
                op: NumBinOp::Add,
                dst: Reg(2),
                a: Reg(1),
                b: Reg(1),
            }, // 4: join of Int|Str → Unknown → obligation
            Instr::Return { src: None }, // 5
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        let reg = empty_registry();
        let __imp5 = crate::test_imported(&m, &reg);
        let v = verify(&__imp5, &reg).expect("verifies");
        assert!(v.obligations().iter().any(|o| matches!(
            o,
            VmObligation::DynamicTypeCheck {
                func: 0,
                pc: 4,
                reg: 1,
                expected: ValTy::Int
            }
        )));
    }
}

#[cfg(test)]
mod dead_reg_bound_tests {
    use super::*;
    use crate::{CodeOffset, Reg};

    fn jif(t: u32) -> Instr {
        Instr::JumpIfFalse {
            cond: Reg(1),
            target: CodeOffset(t),
        }
    }
    fn mov(d: u32, s: u32) -> Instr {
        Instr::Move {
            dst: Reg(d),
            src: Reg(s),
        }
    }

    /// Every adversarial shape stays within `DEAD_REG_QUERY_UNITS` (the c14 bound), measured by the exact operation
    /// counter: (a) a diamond chain where every node is reached from two predecessors (duplicate pops), (b) a cycle of
    /// conditional jumps back to the start, (c) many edges to one target, (d) a dispatch with `DEAD_REG_MAX_VISITS - 1`
    /// arms to the same pc, (e) a long straight line that exhausts the visit bound. The OLD bound (512 + 64*64 = 4,608)
    /// is checked too, to show the shapes that exceeded it.
    #[test]
    fn every_query_shape_stays_within_the_unit_bound() {
        let mut shapes: Vec<(&str, Vec<Instr>)> = Vec::new();
        // (a) diamonds: each block jif to the next-next, so every pc is pushed twice.
        let mut a = Vec::new();
        for i in 0..120u32 {
            a.push(jif(i + 2));
        }
        a.push(Instr::Return { src: None });
        a.push(Instr::Return { src: None });
        shapes.push(("diamond chain", a));
        // (b) a cycle: every instruction jumps back to 0 conditionally.
        let b: Vec<Instr> = (0..100u32)
            .map(|_| jif(0))
            .chain([Instr::Return { src: None }])
            .collect();
        shapes.push(("cycle", b));
        // (c) many edges to one target: 63 conditional jumps to the same final pc.
        let mut c: Vec<Instr> = (0..63u32).map(|_| jif(63)).collect();
        c.push(Instr::Return { src: None });
        shapes.push(("fan-in", c));
        // (d) a wide dispatch to one pc, repeated.
        let arms: Vec<(u16, CodeOffset)> = (0..(DEAD_REG_MAX_VISITS as u16 - 1))
            .map(|k| (k, CodeOffset(1)))
            .collect();
        let d = vec![
            Instr::MatchDispatch {
                scrutinee: Reg(1),
                arms: arms.clone(),
                default: CodeOffset(1),
            },
            Instr::MatchDispatch {
                scrutinee: Reg(1),
                arms,
                default: CodeOffset(2),
            },
            Instr::Return { src: None },
        ];
        shapes.push(("wide dispatch", d));
        // (f) a straight prefix fills `visited`, then dispatches whose arms all point back at visited pcs:
        // every arm is pushed, popped and scanned against the whole visited set before being discarded as a duplicate.
        let mut f: Vec<Instr> = (0..40u32).map(|i| mov(2, 3 + (i % 5))).collect();
        // Arm 0 (pushed first, popped last) continues to the next dispatch; arms 1.. and the default point back at visited
        // pcs and are popped first, each scanned against the whole visited set before being discarded.
        for k in 0..12u32 {
            let mut arms: Vec<(u16, CodeOffset)> = vec![(0, CodeOffset(41 + k))];
            arms.extend(
                (1..(DEAD_REG_MAX_VISITS as u16 - 1)).map(|j| (j, CodeOffset(u32::from(j) % 40))),
            );
            f.push(Instr::MatchDispatch {
                scrutinee: Reg(1),
                arms,
                default: CodeOffset(k % 40),
            });
        }
        f.push(Instr::Return { src: None });
        shapes.push(("back-edge dispatches", f));
        // (e) straight line longer than the visit bound.
        let e: Vec<Instr> = (0..200u32).map(|i| mov(2, 3 + (i % 5))).collect();
        shapes.push(("straight line", e));
        let old = DEAD_REG_MAX_WORK + (DEAD_REG_MAX_VISITS * DEAD_REG_MAX_VISITS) as u64;
        let mut over_old = Vec::new();
        for (name, code) in &shapes {
            let _ = register_dead_from(code, 0, 9, DEAD_REG_MAX_VISITS);
            let ops = dead_reg_query_ops();
            assert!(
                ops <= DEAD_REG_QUERY_UNITS,
                "{name}: {ops} operations > bound {DEAD_REG_QUERY_UNITS}"
            );
            eprintln!("{name}: {ops} operations");
            if ops > old {
                over_old.push((*name, ops));
            }
        }
        // The diamond and fan-in shapes pop duplicates; at least one shape shows why the old bound was not a bound.
        eprintln!("shapes above the old bound {old}: {over_old:?}");
        assert!(
            !over_old.is_empty(),
            "the back-edge shape demonstrates the old bound was not a bound"
        );
    }
}
