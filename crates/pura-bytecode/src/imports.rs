//! Native identity (format v13): the natives and catalog handle types a module uses, each recorded with the identity
//! of the contract the module was compiled against, and their binding to a native registry.
//!
//! A native call instruction carries the native's **index** in the host's catalog. An index says where an operation
//! is, not which operation it is: two catalogs can place different operations with the same signature at the same
//! index (for example `Map.get` and `Map.remove`). A v13 module therefore lists, for every native index it calls, the
//! identity it expects there — the catalog's qualified name and the contract version — and for every handle type it
//! relies on, the type's identity. Verification binds the module to the registry by comparing those identities
//! **before any instruction runs**: an import that names another operation, another contract version or an index the
//! registry does not have is refused, and so is a call of an index the module did not import. A program that chooses
//! one operation rather than another of the same signature is accepted: it imports the one it calls.
//!
//! The binding is positional: the instruction operand stays the catalog index, so execution does not look anything up
//! (no indirection is added to the native call). A catalog whose order changed is refused, not remapped.
//!
//! An identity names a contract. It does not authenticate a module, prove where it came from or make it trusted.

use std::collections::BTreeSet;

use crate::verify::{NTy, NativeRegistry, NativeRet, ValTy, VerifyError};
use crate::{BytecodeModule, ClosedArg, ClosedEntry, Instr, PrimTy, TypeExpr};

/// The longest name an import may carry, in bytes (a supported ceiling of the format).
pub const MAX_IMPORT_NAME_BYTES: u32 = 256;

/// The most native imports a module may list (a native index is below the catalog size, itself at most `u16::MAX`
/// natives, so no valid module lists more).
pub const MAX_NATIVE_IMPORTS: u32 = 1 << 16;

/// The most handle-type imports a module may list (a handle type id is a `u16`).
pub const MAX_HANDLE_IMPORTS: u32 = 1 << 16;

/// The most opaque value-type imports a module may list (a value type id is a `u16`).
pub const MAX_VALUE_TYPE_IMPORTS: u32 = 1 << 16;

/// The most catalog-type imports (handle types and value types together) the encoded section may list.
pub const MAX_TYPE_IMPORTS: u32 = MAX_HANDLE_IMPORTS + MAX_VALUE_TYPE_IMPORTS;

/// The identity of a native operation or of a catalog type: the qualified catalog name and the contract version.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct ContractId {
    pub name: String,
    pub version: u16,
}

impl ContractId {
    #[must_use]
    pub fn new(name: impl Into<String>, version: u16) -> Self {
        ContractId {
            name: name.into(),
            version,
        }
    }
}

impl std::fmt::Display for ContractId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}@{}", self.name, self.version)
    }
}

/// A native the module calls: its index in the catalog and the identity the module expects at that index.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct NativeImport {
    pub index: u32,
    pub id: ContractId,
}

/// A catalog handle type the module relies on: its id in the catalog and the identity the module expects for it.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct HandleImport {
    pub handle: u16,
    pub id: ContractId,
}

/// A catalog opaque value type the module relies on: its id in the catalog and the identity the module expects for it.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct ValueTypeImport {
    pub ty: u16,
    pub id: ContractId,
}

/// The imports of a module (format v13). Every list is in strictly increasing order of index (resp. id).
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Imports {
    pub natives: Vec<NativeImport>,
    pub handle_types: Vec<HandleImport>,
    /// The opaque value types the module names anywhere (types, signatures, contracts of imported natives).
    pub value_types: Vec<ValueTypeImport>,
}

/// Why [`Imports::required`] could not build a module's imports.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ImportError {
    /// The module calls a native index the registry does not have.
    UnknownNative { index: u32 },
    /// The module relies on a handle type id the registry does not have.
    UnknownHandleType { handle: u16 },
    /// The module names a value type the registry does not have.
    UnknownValueType { ty: u16 },
}

impl std::fmt::Display for ImportError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ImportError::UnknownNative { index } => {
                write!(
                    f,
                    "the module calls native {index}, which the registry does not have"
                )
            }
            ImportError::UnknownHandleType { handle } => write!(
                f,
                "the module relies on handle type {handle}, which the registry does not have"
            ),
            ImportError::UnknownValueType { ty } => write!(
                f,
                "the module names value type {ty}, which the registry does not have"
            ),
        }
    }
}

impl std::error::Error for ImportError {}

/// The native indices the module's instructions call, and the handle types its cleanup instructions dispose.
fn used(module: &BytecodeModule) -> (BTreeSet<u32>, BTreeSet<u16>) {
    let mut natives = BTreeSet::new();
    let mut handles = BTreeSet::new();
    for f in &module.functions {
        for i in &f.code {
            match *i {
                Instr::CallNative { native, .. } | Instr::CallNativeT { native, .. } => {
                    natives.insert(native.0);
                }
                Instr::CleanupPushDispose { ty, .. } => {
                    handles.insert(ty);
                }
                _ => {}
            }
        }
    }
    (natives, handles)
}

fn nty_handles(t: &NTy, out: &mut impl FnMut(u16)) {
    match t {
        NTy::Leaf(v) => leaf_handle(*v, out),
        NTy::TParam(_) => {}
        NTy::Coll(_, args) => args.iter().for_each(|a| nty_handles(a, out)),
        NTy::Option(a) => nty_handles(a, out),
        NTy::Result(a, e) => {
            nty_handles(a, out);
            nty_handles(e, out);
        }
    }
}

fn leaf_handle(v: ValTy, out: &mut impl FnMut(u16)) {
    if let ValTy::Handle(id) = v {
        out(id);
    }
}

fn nty_values(t: &NTy, out: &mut impl FnMut(u16)) {
    match t {
        NTy::Leaf(ValTy::Opaque(id)) => out(*id),
        NTy::Leaf(_) | NTy::TParam(_) => {}
        NTy::Coll(_, args) => args.iter().for_each(|a| nty_values(a, out)),
        NTy::Option(a) => nty_values(a, out),
        NTy::Result(a, e) => {
            nty_values(a, out);
            nty_values(e, out);
        }
    }
}

fn leaf_value(v: ValTy, out: &mut impl FnMut(u16)) {
    if let ValTy::Opaque(id) = v {
        out(id);
    }
}

/// Every opaque value type the contract of native `idx` names.
pub(crate) fn contract_values(natives: &NativeRegistry, idx: usize, out: &mut impl FnMut(u16)) {
    if let Some(sig) = natives.get(idx) {
        match sig.ret {
            NativeRet::Val(a) | NativeRet::Option(a) => leaf_value(a, out),
            NativeRet::Result(a, b) => {
                leaf_value(a, out);
                leaf_value(b, out);
            }
        }
    }
    if let Some(ps) = natives.param_types(idx) {
        ps.iter().for_each(|p| leaf_value(*p, out));
    }
    if let Some(ps) = natives.param_sig(idx) {
        ps.params.iter().for_each(|p| nty_values(p, out));
        nty_values(&ps.ret, out);
    }
}

/// Every opaque value type a type expression names. Iterative (an explicit work list), so a type expression of any
/// depth — an in-memory module is not bounded by the decoder — cannot exhaust the host stack; the work is one visit per
/// node of the expression.
fn te_values(t: &TypeExpr, out: &mut impl FnMut(u16)) {
    let mut work: Vec<&TypeExpr> = vec![t];
    while let Some(t) = work.pop() {
        match t {
            TypeExpr::Prim(PrimTy::Opaque(id)) => out(*id),
            TypeExpr::Prim(_) | TypeExpr::Param(_) => {}
            TypeExpr::App { args, .. } | TypeExpr::Coll { args, .. } => work.extend(args.iter()),
            TypeExpr::Func { params, ret } => {
                work.extend(params.iter());
                work.push(ret);
            }
        }
    }
}

fn arg_values(a: &ClosedArg, out: &mut impl FnMut(u16)) {
    if let ClosedArg::Prim(PrimTy::Opaque(id)) = a {
        out(*id);
    }
}

/// Every opaque value type the module names in any type position: type definitions, closed entries, function
/// signatures, open type tables, capture slots and the type arguments of instructions. This is the whole set of
/// places a module's types are written (no other part of a module holds a type).
pub(crate) fn module_values(module: &BytecodeModule, out: &mut impl FnMut(u16)) {
    for d in &module.type_defs {
        crate::verify_generic::slots(d).for_each(|t| te_values(t, out));
    }
    for e in &module.closed {
        match e {
            ClosedEntry::Instance(i) => i.args.iter().for_each(|a| arg_values(a, out)),
            ClosedEntry::Func(f) => {
                f.params.iter().for_each(|a| arg_values(a, out));
                arg_values(&f.ret, out);
            }
            ClosedEntry::Coll(c) => c.args.iter().for_each(|a| arg_values(a, out)),
        }
    }
    for f in &module.functions {
        f.params_ty.iter().for_each(|t| te_values(t, out));
        te_values(&f.ret_ty, out);
        f.type_exprs.iter().for_each(|t| te_values(t, out));
        f.captures.iter().for_each(|c| te_values(&c.ty, out));
        for i in &f.code {
            match i {
                Instr::Call { targs, .. }
                | Instr::MakeFunc { targs, .. }
                | Instr::MakeClosure { targs, .. }
                | Instr::CleanupPushClosure { targs, .. } => {
                    targs.iter().for_each(|t| te_values(t, out));
                }
                _ => {}
            }
        }
    }
}

/// Every handle type named by the contract of native `idx` of `natives` (its result, its fixed parameters and its
/// parametric signature), and the handle types it disposes.
pub(crate) fn contract_handles(natives: &NativeRegistry, idx: usize, out: &mut impl FnMut(u16)) {
    if let Some(sig) = natives.get(idx) {
        match sig.ret {
            NativeRet::Val(a) | NativeRet::Option(a) => leaf_handle(a, out),
            NativeRet::Result(a, b) => {
                leaf_handle(a, out);
                leaf_handle(b, out);
            }
        }
    }
    if let Some(ps) = natives.param_types(idx) {
        ps.iter().for_each(|p| leaf_handle(*p, out));
    }
    if let Some(ps) = natives.param_sig(idx) {
        ps.params.iter().for_each(|p| nty_handles(p, out));
        nty_handles(&ps.ret, out);
    }
}

impl Imports {
    /// The imports `module` needs against `natives`: every native index its instructions call, with the registry's
    /// identity at that index; and every handle type its cleanup instructions dispose or the contract of an imported
    /// native names, with the registry's identity for it. This is how a compiler that knows the registry it compiled
    /// against records it in the module.
    ///
    /// # Errors
    /// When the module calls an index, or relies on a handle type, that `natives` does not have.
    pub fn required(
        module: &BytecodeModule,
        natives: &NativeRegistry,
    ) -> Result<Imports, ImportError> {
        let (used_natives, mut used_handles) = used(module);
        let mut used_values = BTreeSet::new();
        module_values(module, &mut |v| {
            used_values.insert(v);
        });
        let mut out = Imports::default();
        for index in used_natives {
            let id = natives
                .identity(index as usize)
                .ok_or(ImportError::UnknownNative { index })?;
            contract_handles(natives, index as usize, &mut |h| {
                used_handles.insert(h);
            });
            contract_values(natives, index as usize, &mut |v| {
                used_values.insert(v);
            });
            out.natives.push(NativeImport {
                index,
                id: id.clone(),
            });
        }
        for handle in used_handles {
            let id = natives
                .handle_identity(handle)
                .ok_or(ImportError::UnknownHandleType { handle })?;
            out.handle_types.push(HandleImport {
                handle,
                id: id.clone(),
            });
        }
        for ty in used_values {
            let id = natives
                .value_type_identity(ty)
                .ok_or(ImportError::UnknownValueType { ty })?;
            out.value_types.push(ValueTypeImport { ty, id: id.clone() });
        }
        Ok(out)
    }

    /// Whether native `index` is imported (the list is checked sorted before this is used).
    pub(crate) fn has_native(&self, index: u32) -> bool {
        self.natives
            .binary_search_by_key(&index, |i| i.index)
            .is_ok()
    }

    /// Whether handle type `handle` is imported (the list is checked sorted before this is used).
    pub(crate) fn has_handle(&self, handle: u16) -> bool {
        self.handle_types
            .binary_search_by_key(&handle, |i| i.handle)
            .is_ok()
    }

    pub(crate) fn has_value_type(&self, ty: u16) -> bool {
        self.value_types.binary_search_by_key(&ty, |i| i.ty).is_ok()
    }
}

fn check_name(id: &ContractId) -> Result<(), VerifyError> {
    if id.name.is_empty() || id.name.len() > MAX_IMPORT_NAME_BYTES as usize {
        return Err(VerifyError::ImportsMalformed {
            what: "an import name is empty or longer than the supported maximum",
        });
    }
    Ok(())
}

/// Binds the module's imports to `natives` (format v13). Runs before any function is verified, so a module bound to
/// another catalog is refused before any instruction-dependent work, and long before any instruction runs.
///
/// Every list is bounded by the registry before it is walked: a sorted list of distinct indices below the registry's
/// size cannot be longer than the registry.
/// Every opaque value type the module names in a type position is imported: a module's opaque value types are bound
/// to the catalog's by identity, never by number alone, and every value-type id the rest of the verification looks up
/// (capabilities, conformance) is a registry id. Runs after the structural pre-pass has bounded the depth of every
/// serialized type expression (the walk recurses along a type expression) and before any capability is derived.
pub(crate) fn check_value_type_uses(module: &BytecodeModule) -> Result<(), VerifyError> {
    let imports = &module.imports;
    let mut missing = None;
    module_values(module, &mut |v| {
        if missing.is_none() && !imports.has_value_type(v) {
            missing = Some(v);
        }
    });
    match missing {
        Some(ty) => Err(VerifyError::ValueTypeNotImported { ty }),
        None => Ok(()),
    }
}

pub(crate) fn check_imports(
    module: &BytecodeModule,
    natives: &NativeRegistry,
) -> Result<(), VerifyError> {
    let imports = &module.imports;
    if imports.natives.len() > natives.len() {
        return Err(VerifyError::NativeImportUnbound {
            index: imports.natives.last().map_or(0, |i| i.index),
        });
    }
    if imports.handle_types.len() > natives.handle_type_count() {
        return Err(VerifyError::HandleImportUnbound {
            handle: imports.handle_types.last().map_or(0, |i| i.handle),
        });
    }
    if imports.value_types.len() > natives.value_type_count() {
        return Err(VerifyError::ValueTypeImportUnbound {
            ty: imports.value_types.last().map_or(0, |i| i.ty),
        });
    }
    let mut prev: Option<u32> = None;
    for imp in &imports.natives {
        if prev.is_some_and(|p| p >= imp.index) {
            return Err(VerifyError::ImportsMalformed {
                what: "native imports are not in strictly increasing index order",
            });
        }
        prev = Some(imp.index);
        check_name(&imp.id)?;
        let found = natives
            .identity(imp.index as usize)
            .ok_or(VerifyError::NativeImportUnbound { index: imp.index })?;
        if *found != imp.id {
            return Err(VerifyError::NativeIdentityMismatch {
                index: imp.index,
                expected: imp.id.clone(),
                found: found.clone(),
            });
        }
    }
    let mut prev: Option<u16> = None;
    for imp in &imports.handle_types {
        if prev.is_some_and(|p| p >= imp.handle) {
            return Err(VerifyError::ImportsMalformed {
                what: "handle-type imports are not in strictly increasing id order",
            });
        }
        prev = Some(imp.handle);
        check_name(&imp.id)?;
        let found = natives
            .handle_identity(imp.handle)
            .ok_or(VerifyError::HandleImportUnbound { handle: imp.handle })?;
        if *found != imp.id {
            return Err(VerifyError::HandleIdentityMismatch {
                handle: imp.handle,
                expected: imp.id.clone(),
                found: found.clone(),
            });
        }
    }
    let mut prev: Option<u16> = None;
    for imp in &imports.value_types {
        if prev.is_some_and(|p| p >= imp.ty) {
            return Err(VerifyError::ImportsMalformed {
                what: "value-type imports are not in strictly increasing id order",
            });
        }
        prev = Some(imp.ty);
        check_name(&imp.id)?;
        let found = natives
            .value_type_identity(imp.ty)
            .ok_or(VerifyError::ValueTypeImportUnbound { ty: imp.ty })?;
        if *found != imp.id {
            return Err(VerifyError::ValueTypeIdentityMismatch {
                ty: imp.ty,
                expected: imp.id.clone(),
                found: found.clone(),
            });
        }
    }
    // Every value type the contract of an imported native names is imported (the module's own type positions are
    // checked by `check_value_type_uses` once their depth is validated).
    let mut missing = None;
    for imp in &imports.natives {
        contract_values(natives, imp.index as usize, &mut |v| {
            if missing.is_none() && !imports.has_value_type(v) {
                missing = Some(v);
            }
        });
    }
    if let Some(ty) = missing {
        return Err(VerifyError::ValueTypeNotImported { ty });
    }
    // Every handle type the contract of an imported native names is imported too: a handle value reaches a module
    // only through a native, so the module's handle types are bound to the catalog's by identity, not by number.
    for imp in &imports.natives {
        let mut missing = None;
        contract_handles(natives, imp.index as usize, &mut |h| {
            if missing.is_none() && !imports.has_handle(h) {
                missing = Some(h);
            }
        });
        if let Some(handle) = missing {
            return Err(VerifyError::HandleNotImported { handle });
        }
    }
    Ok(())
}
