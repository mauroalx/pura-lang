//! Native identity (format v13): a module is bound to the registry by the identity of every native it calls, before
//! any instruction runs. These tests separate the two facts that same-signature natives raise:
//!
//! 1. two legitimate programs may call different operations that share a signature — both are accepted;
//! 2. a registry whose operation at an index is not the one the module was compiled against is refused, even when its
//!    contract at that index is equal (the case contract comparison alone could not tell apart).

use pura_bytecode::{
    decode, encode, verify, BytecodeModule, Const, ContractId, DecodeError, FunctionChunk, Imports,
    Instr, NativeIdx, NativeImport, NativeRegistry, NativeSig, ParamSig, PrimTy, Reg, TypeExpr,
    ValTy, VerifyError, BYTECODE_FORMAT_VERSION,
};
use pura_natives::{Catalog, Native};

const CATALOG: Catalog = Catalog::language(false);

/// `main() -> Int { error_<op>(error("x")) }`, built against `catalog`, with the imports its registry requires.
fn module(catalog: Catalog, op: Native) -> BytecodeModule {
    let mut m = BytecodeModule::new();
    let k = m.consts.intern(Const::Str("x".into()));
    let mut f = FunctionChunk::new("main", 0);
    f.ret_ty = TypeExpr::Prim(PrimTy::Int);
    f.num_registers = 2;
    let err = catalog.index_of(Native::Error).unwrap();
    let idx = catalog.index_of(op).unwrap();
    f.code = vec![
        Instr::LoadConst { dst: Reg(0), k },
        Instr::CallNative {
            native: NativeIdx(err),
            base: Reg(0),
            argc: 1,
            dst: Reg(0),
        },
        Instr::CallNative {
            native: NativeIdx(idx),
            base: Reg(0),
            argc: 1,
            dst: Reg(1),
        },
        Instr::Return { src: Some(Reg(1)) },
    ];
    m.functions.push(f);
    m.imports = Imports::required(&m, &NativeRegistry::of_catalog(catalog)).unwrap();
    m
}

/// `reg` with natives `i` and `j` exchanged: contracts, parameter types, parametric signatures and identities move
/// together (a catalog that lists the two natives in the other order).
fn reordered(reg: &NativeRegistry, i: usize, j: usize) -> NativeRegistry {
    let n = reg.len();
    let mut sigs: Vec<NativeSig> = (0..n).map(|k| *reg.get(k).unwrap()).collect();
    let mut params: Vec<Vec<ValTy>> = (0..n)
        .map(|k| reg.param_types(k).unwrap().to_vec())
        .collect();
    let mut psigs: Vec<Option<ParamSig>> = (0..n).map(|k| reg.param_sig(k).cloned()).collect();
    let mut ids: Vec<ContractId> = (0..n).map(|k| reg.identity(k).unwrap().clone()).collect();
    let handle_ids = (0..reg.handle_type_count())
        .map(|h| reg.handle_identity(h as u16).unwrap().clone())
        .collect();
    sigs.swap(i, j);
    params.swap(i, j);
    psigs.swap(i, j);
    ids.swap(i, j);
    NativeRegistry::from_parts(sigs, reg.handle_types().to_vec())
        .with_param_types(params)
        .with_param_sigs(psigs)
        .with_identities(ids, handle_ids)
}

/// `reg` with only the identity of native `i` replaced: same contracts everywhere, another operation bound at `i`.
fn rebound(reg: &NativeRegistry, i: usize, id: ContractId) -> NativeRegistry {
    let n = reg.len();
    let mut ids: Vec<ContractId> = (0..n).map(|k| reg.identity(k).unwrap().clone()).collect();
    let handle_ids = (0..reg.handle_type_count())
        .map(|h| reg.handle_identity(h as u16).unwrap().clone())
        .collect();
    ids[i] = id;
    reg.clone().with_identities(ids, handle_ids)
}

fn at(n: Native) -> usize {
    CATALOG.index_of(n).unwrap() as usize
}

#[test]
fn legitimate_operation_a_is_accepted() {
    let reg = NativeRegistry::of_catalog(CATALOG);
    let m = module(CATALOG, Native::ErrorSecondaryCount);
    assert_eq!(
        m.imports.natives,
        vec![
            NativeImport {
                index: at(Native::Error) as u32,
                id: ContractId::new("error", 1)
            },
            NativeImport {
                index: at(Native::ErrorSecondaryCount) as u32,
                id: ContractId::new("error_secondary_count", 1)
            },
        ]
    );
    assert!(verify(&m, &reg).is_ok());
}

#[test]
fn legitimate_operation_b_with_the_same_signature_is_accepted() {
    let reg = NativeRegistry::of_catalog(CATALOG);
    // The two operations have equal contracts; choosing the other one is a different, legitimate program.
    assert_eq!(
        reg.get(at(Native::ErrorSecondaryCount)),
        reg.get(at(Native::ErrorOmittedCount))
    );
    let m = module(CATALOG, Native::ErrorOmittedCount);
    assert!(verify(&m, &reg).is_ok());
}

#[test]
fn an_incompatible_reordering_is_refused() {
    let reg = NativeRegistry::of_catalog(CATALOG);
    // `error_message` (Error -> String) and `error_secondary_count` (Error -> Int) exchanged.
    let (i, j) = (at(Native::ErrorMessage), at(Native::ErrorSecondaryCount));
    let other = reordered(&reg, i, j);
    let m = module(CATALOG, Native::ErrorSecondaryCount);
    assert_eq!(
        verify(&m, &other).map(|_| ()),
        Err(VerifyError::NativeIdentityMismatch {
            index: j as u32,
            expected: ContractId::new("error_secondary_count", 1),
            found: ContractId::new("error_message", 1),
        })
    );
}

#[test]
fn an_altered_identity_is_refused() {
    let reg = NativeRegistry::of_catalog(CATALOG);
    let mut m = module(CATALOG, Native::ErrorSecondaryCount);
    m.imports.natives[1].id.name = "error_secondary_total".into();
    assert_eq!(
        verify(&m, &reg).map(|_| ()),
        Err(VerifyError::NativeIdentityMismatch {
            index: at(Native::ErrorSecondaryCount) as u32,
            expected: ContractId::new("error_secondary_total", 1),
            found: ContractId::new("error_secondary_count", 1),
        })
    );
}

#[test]
fn an_incompatible_contract_version_is_refused() {
    let reg = NativeRegistry::of_catalog(CATALOG);
    let mut m = module(CATALOG, Native::ErrorSecondaryCount);
    m.imports.natives[1].id.version = 2;
    assert!(matches!(
        verify(&m, &reg),
        Err(VerifyError::NativeIdentityMismatch { index, .. }) if index == at(Native::ErrorSecondaryCount) as u32
    ));
    // The host side: a host whose contract for the operation moved to version 2 refuses a module compiled for 1.
    let i = at(Native::ErrorSecondaryCount);
    let v2 = rebound(&reg, i, ContractId::new("error_secondary_count", 2));
    let m = module(CATALOG, Native::ErrorSecondaryCount);
    assert!(matches!(
        verify(&m, &v2),
        Err(VerifyError::NativeIdentityMismatch { index, .. }) if index == i as u32
    ));
}

#[test]
fn a_same_signature_registry_bound_to_the_wrong_operation_is_refused() {
    let reg = NativeRegistry::of_catalog(CATALOG);
    let (i, j) = (
        at(Native::ErrorSecondaryCount),
        at(Native::ErrorOmittedCount),
    );
    let swapped = reordered(&reg, i, j);
    // Contract by contract the swapped registry is the original one (what a contract-only comparison sees) ...
    for k in 0..reg.len() {
        assert_eq!(reg.get(k), swapped.get(k));
        assert_eq!(reg.param_types(k), swapped.param_types(k));
        assert_eq!(reg.param_sig(k), swapped.param_sig(k));
    }
    // ... but it binds other operations, so it is not the registry the module was verified against ...
    assert_ne!(reg, swapped);
    // ... and a module compiled against the original is refused by it, for the operation it calls.
    let m = module(CATALOG, Native::ErrorSecondaryCount);
    assert_eq!(
        verify(&m, &swapped).map(|_| ()),
        Err(VerifyError::NativeIdentityMismatch {
            index: i as u32,
            expected: ContractId::new("error_secondary_count", 1),
            found: ContractId::new("error_omitted_count", 1),
        })
    );
}

#[test]
fn a_missing_required_operation_is_refused() {
    // The module calls `Map.get` of the language catalog; a host without the collection natives lacks it.
    let full = NativeRegistry::of_catalog(CATALOG);
    let get = CATALOG.index_of(Native::MapGet).unwrap();
    let mut m = module(CATALOG, Native::ErrorSecondaryCount);
    m.imports.natives.push(NativeImport {
        index: get,
        id: full.identity(get as usize).unwrap().clone(),
    });
    let small = NativeRegistry::of_catalog(CATALOG.without_collections());
    assert!(small.len() <= get as usize);
    assert_eq!(
        verify(&m, &small).map(|_| ()),
        Err(VerifyError::NativeImportUnbound { index: get })
    );
    // A call of a native the module does not import is refused at the instruction.
    let mut m = module(CATALOG, Native::ErrorSecondaryCount);
    m.imports.natives.remove(1);
    assert_eq!(
        verify(&m, &full).map(|_| ()),
        Err(VerifyError::NativeNotImported {
            func: 0,
            pc: 2,
            index: at(Native::ErrorSecondaryCount) as u32
        })
    );
}

#[test]
fn malformed_imports_are_refused() {
    let reg = NativeRegistry::of_catalog(CATALOG);
    let mut m = module(CATALOG, Native::ErrorSecondaryCount);
    m.imports.natives.swap(0, 1);
    assert!(matches!(
        verify(&m, &reg),
        Err(VerifyError::ImportsMalformed { .. })
    ));
    let mut m = module(CATALOG, Native::ErrorSecondaryCount);
    let dup = m.imports.natives[1].clone();
    m.imports.natives.push(dup);
    assert!(matches!(
        verify(&m, &reg),
        Err(VerifyError::ImportsMalformed { .. })
    ));
    // An empty name, and a name one byte over the ceiling (a module built in memory, never decoded): refused before
    // the name is compared.
    for name in [
        String::new(),
        "e".repeat(pura_bytecode::MAX_IMPORT_NAME_BYTES as usize + 1),
    ] {
        let mut m = module(CATALOG, Native::ErrorSecondaryCount);
        m.imports.natives[1].id.name = name;
        assert!(matches!(
            verify(&m, &reg),
            Err(VerifyError::ImportsMalformed { .. })
        ));
    }
    // More imports than the registry has natives: refused before the list is walked.
    let mut m = module(CATALOG, Native::ErrorSecondaryCount);
    m.imports.natives = (0..=reg.len() as u32)
        .map(|index| NativeImport {
            index,
            id: ContractId::new("x", 1),
        })
        .collect();
    assert!(matches!(
        verify(&m, &reg),
        Err(VerifyError::NativeImportUnbound { .. })
    ));
}

#[test]
fn an_incompatible_bytecode_format_is_refused() {
    let m = module(CATALOG, Native::ErrorSecondaryCount);
    let bytes = encode(&m).unwrap();
    // The imports survive the round trip.
    let back = decode(&bytes).unwrap();
    assert_eq!(back.imports, m.imports);
    assert!(verify(&back, &NativeRegistry::of_catalog(CATALOG)).is_ok());
    assert_eq!(BYTECODE_FORMAT_VERSION, 13);
    for version in [12u16, 14, 0, u16::MAX] {
        let mut b = bytes.clone();
        b[4..6].copy_from_slice(&version.to_le_bytes());
        assert_eq!(
            decode(&b).map(|_| ()),
            Err(DecodeError::UnsupportedVersion {
                found: version,
                expected: 13
            }),
            "version {version}"
        );
    }
}

#[test]
fn import_names_are_bounded_when_decoded() {
    let mut m = module(CATALOG, Native::ErrorSecondaryCount);
    m.imports.natives[1].id.name = "n".repeat(pura_bytecode::MAX_IMPORT_NAME_BYTES as usize + 1);
    let bytes = encode(&m).unwrap();
    assert_eq!(
        decode(&bytes).map(|_| ()),
        Err(DecodeError::LimitExceeded {
            what: "import-name length"
        })
    );
    // At the ceiling the name decodes (and verification refuses it as another identity).
    m.imports.natives[1].id.name = "n".repeat(pura_bytecode::MAX_IMPORT_NAME_BYTES as usize);
    let back = decode(&encode(&m).unwrap()).unwrap();
    assert!(matches!(
        verify(&back, &NativeRegistry::of_catalog(CATALOG)),
        Err(VerifyError::NativeIdentityMismatch { .. })
    ));
}

#[test]
fn handle_types_are_bound_by_identity() {
    // The conformance catalog: `test_open` returns `Result<TestFile, Error>`; its import requires the handle type.
    let cat = Catalog::language(true);
    let reg = NativeRegistry::of_catalog(cat);
    let open = cat.index_of(Native::TestOpen).unwrap();
    let mut m = BytecodeModule::new();
    let k = m.consts.intern(Const::Str("f".into()));
    let mut f = FunctionChunk::new("main", 0);
    f.ret_ty = TypeExpr::Prim(PrimTy::Unit);
    f.num_registers = 1;
    f.code = vec![
        Instr::LoadConst { dst: Reg(0), k },
        Instr::CallNative {
            native: NativeIdx(open),
            base: Reg(0),
            argc: 1,
            dst: Reg(0),
        },
        Instr::Return { src: None },
    ];
    m.functions.push(f);
    let imports = Imports::required(&m, &reg).unwrap();
    assert_eq!(imports.handle_types.len(), 1);
    assert_eq!(imports.handle_types[0].handle, 0);
    assert_eq!(imports.handle_types[0].id, ContractId::new("TestFile", 1));
    // Dropping the handle import is refused, as is a handle import naming another type.
    let mut no_handle = m.clone();
    no_handle.imports = imports.clone();
    no_handle.imports.handle_types.clear();
    assert_eq!(
        verify(&no_handle, &reg).map(|_| ()),
        Err(VerifyError::HandleNotImported { handle: 0 })
    );
    // A handle import of the same type at another contract version is refused, and so is a registry whose type moved
    // to another version (the module was compiled for version 1). The error names the import's identity as expected
    // and the registry's as found.
    let mut v2 = m.clone();
    v2.imports = imports.clone();
    v2.imports.handle_types[0].id = ContractId::new("TestFile", 2);
    assert_eq!(
        verify(&v2, &reg).map(|_| ()),
        Err(VerifyError::HandleIdentityMismatch {
            handle: 0,
            expected: ContractId::new("TestFile", 2),
            found: ContractId::new("TestFile", 1),
        })
    );
    let n = reg.len();
    let ids: Vec<ContractId> = (0..n).map(|k| reg.identity(k).unwrap().clone()).collect();
    let mut handle_ids: Vec<ContractId> = (0..reg.handle_type_count())
        .map(|h| reg.handle_identity(h as u16).unwrap().clone())
        .collect();
    handle_ids[0] = ContractId::new("TestFile", 2);
    let reg_v2 = reg.clone().with_identities(ids, handle_ids);
    let mut current = m.clone();
    current.imports = imports.clone();
    assert_eq!(
        verify(&current, &reg_v2).map(|_| ()),
        Err(VerifyError::HandleIdentityMismatch {
            handle: 0,
            expected: ContractId::new("TestFile", 1),
            found: ContractId::new("TestFile", 2),
        })
    );
    // Control: with the registry the module was compiled for, the identities bind and verification proceeds past the
    // imports (this hand-built module then stops at its first function check, which is not an identity check).
    assert!(matches!(
        verify(&current, &reg),
        Err(VerifyError::NativeReturnUnresolved { .. })
    ));
    let mut wrong = m.clone();
    wrong.imports = imports;
    wrong.imports.handle_types[0].id = ContractId::new("TestLock", 1);
    assert_eq!(
        verify(&wrong, &reg).map(|_| ()),
        Err(VerifyError::HandleIdentityMismatch {
            handle: 0,
            expected: ContractId::new("TestLock", 1),
            found: ContractId::new("TestFile", 1),
        })
    );
}

#[test]
fn registry_identities_are_checked_with_the_catalog() {
    let reg = NativeRegistry::of_catalog(CATALOG);
    let m = module(CATALOG, Native::ErrorSecondaryCount);
    // A registry that repeats an identity, or does not name every native, is malformed.
    let i = at(Native::ErrorSecondaryCount);
    let dup = rebound(&reg, i, ContractId::new("error_omitted_count", 1));
    assert!(matches!(
        verify(&m, &dup),
        Err(VerifyError::NativeCatalogMalformed { .. })
    ));
    let short = reg.clone().with_identities(Vec::new(), Vec::new());
    assert!(matches!(
        verify(&m, &short),
        Err(VerifyError::NativeCatalogMalformed { .. })
    ));
}
