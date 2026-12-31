//! What happens to a native catalog that disagrees with the host a module runs on. A host is built only from the
//! declarative catalog, so a host cannot disagree with its own catalog; what can still be presented is a module
//! verified against **another** registry. Each case below alters the registry of a catalog in one way and checks that
//! the run is refused before execution with the exact error (`NativeRegistryMismatch`), or that the registry is
//! refused by the verifier (`NativeCatalogMalformed`). Every native carries its identity (bytecode v13), so natives of
//! one contract exchanged — which a comparison of contracts alone cannot see — are refused too.

use pura_bytecode::{
    verify, BytecodeModule, ContractId, FunctionChunk, HandleTypeSig, Imports, Instr, NativeIdx,
    NativeRegistry, NativeSig, ParamSig, PrimTy, Reg, TypeExpr, ValTy, VerifyError,
};
use pura_natives::{Catalog, Group, Native};
use pura_vm::{run, Limits, NativeHost, VmError};

fn trivial_module() -> BytecodeModule {
    let mut f = FunctionChunk::new("main", 0);
    f.ret_ty = TypeExpr::Prim(PrimTy::Unit);
    f.num_registers = 1;
    f.code = vec![Instr::Return { src: None }];
    let mut m = BytecodeModule::new();
    m.functions.push(f);
    m
}

type Row = (NativeSig, Vec<ValTy>, Option<ParamSig>, ContractId);

/// The contracts and identities of `reg`, one row per native, and its handle types.
fn rows(reg: &NativeRegistry) -> (Vec<Row>, Vec<HandleTypeSig>) {
    let rows = (0..reg.len())
        .map(|i| {
            (
                *reg.get(i).unwrap(),
                reg.param_types(i).unwrap().to_vec(),
                reg.param_sig(i).cloned(),
                reg.identity(i).unwrap().clone(),
            )
        })
        .collect();
    let handles = (0..reg.handle_type_count())
        .map(|id| *reg.handle_type(id as u16).unwrap())
        .collect();
    (rows, handles)
}

/// The registry of `rows` and `handles`. Handle types keep the identities of the catalog's handle types by position
/// (an alteration of the handle rows changes their contracts, not their names).
fn registry(rows: Vec<Row>, handles: Vec<HandleTypeSig>) -> NativeRegistry {
    let (mut sigs, mut params, mut psigs, mut ids) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for (s, p, ps, id) in rows {
        sigs.push(s);
        params.push(p);
        psigs.push(ps);
        ids.push(id);
    }
    let handle_ids = Catalog::CONFORMANCE
        .handle_types()
        .take(handles.len())
        .map(|h| ContractId::new(h.def().name, h.def().contract_version))
        .collect();
    // Value types are the catalog's (by position, like handle types): a catalog has them exactly when it has the shape
    // test natives, which the rows' identities show (the alterations below change natives, not value types).
    let has_shapes = ids.iter().any(|id: &ContractId| {
        Catalog::CONFORMANCE
            .natives()
            .any(|n| n.name() == id.name && n.def().group == Group::TestShapes)
    });
    let values: Vec<_> = Catalog::CONFORMANCE
        .value_types()
        .filter(|_| has_shapes)
        .collect();
    let value_caps = (0..values.len())
        .map(|i| {
            NativeRegistry::of_catalog(Catalog::CONFORMANCE)
                .value_type_caps(i as u16)
                .expect("a conformance value type")
        })
        .collect();
    let value_ids = values
        .iter()
        .map(|v| ContractId::new(v.def().name, v.def().contract_version))
        .collect();
    NativeRegistry::from_parts(sigs, handles)
        .with_param_types(params)
        .with_param_sigs(psigs)
        .with_identities(ids, handle_ids)
        .with_value_types(value_caps, value_ids)
}

/// How an altered registry is refused.
#[derive(Debug, PartialEq)]
enum Refused {
    /// By the verifier's catalog check, before any module is examined.
    Malformed,
    /// By the host, before execution: the module was verified against other contracts.
    Mismatch,
}

/// The refusal of the trivial module verified against `reg` and run on `host`; `None` when it runs.
fn refusal(reg: &NativeRegistry, host: &NativeHost) -> Option<Refused> {
    match verify(&trivial_module(), reg) {
        Err(VerifyError::NativeCatalogMalformed { .. }) => Some(Refused::Malformed),
        Err(e) => panic!("unexpected verification error: {e:?}"),
        Ok(_) => match run_against(reg, host) {
            Ok(()) => None,
            Err(VmError::NativeRegistryMismatch) => Some(Refused::Mismatch),
            Err(e) => panic!("unexpected run error: {e:?}"),
        },
    }
}

/// Runs the trivial module, verified against `reg`, on `host`.
fn run_against(reg: &NativeRegistry, host: &NativeHost) -> Result<(), VmError> {
    let m = trivial_module();
    let v = verify(&m, reg).expect("the altered registry is well-formed");
    let mut out = Vec::new();
    let r = run(&v, host, &mut out, &Limits::default()).map(|_| ());
    assert!(out.is_empty(), "nothing is written by a refused run");
    r
}

fn at(c: Catalog, n: Native) -> usize {
    c.index_of(n).unwrap() as usize
}

/// How a registry of `c` whose natives are shifted by one index is refused.
fn shifted(c: Catalog) -> Refused {
    if c.handle_type_count() > 0 {
        Refused::Malformed
    } else {
        Refused::Mismatch
    }
}

const HOSTS: [Catalog; 4] = [
    Catalog::STANDARD,
    Catalog::CONFORMANCE,
    Catalog::STANDARD.with_collections(),
    Catalog::CONFORMANCE.with_collections(),
];

/// The unaltered registry, rebuilt from its rows, is the host's: the cases below fail because of their alteration.
#[test]
fn the_rebuilt_registry_of_a_catalog_runs_on_its_host() {
    for c in HOSTS {
        let host = NativeHost::of_catalog(c).expect("a catalog without kernels");
        let (r, h) = rows(host.registry_ref());
        let same = registry(r, h);
        assert_eq!(&same, host.registry_ref());
        assert_eq!(run_against(&same, &host), Ok(()), "{c:?}");
    }
}

#[test]
fn a_missing_entry_is_refused() {
    for c in HOSTS {
        let host = NativeHost::of_catalog(c).expect("a catalog without kernels");
        // The last native removed (the limit minus one), and the first.
        let (mut r, h) = rows(host.registry_ref());
        r.pop();
        // A handle type's disposer may now be out of range only if it was the last native: it is not.
        assert_eq!(
            run_against(&registry(r, h), &host),
            Err(VmError::NativeRegistryMismatch),
            "{c:?}"
        );
        // The first native removed: every later index shifts. With handle types, their disposers now name
        // natives of another shape, which the verifier's catalog check refuses first.
        let (mut r, h) = rows(host.registry_ref());
        r.remove(0);
        assert_eq!(refusal(&registry(r, h), &host), Some(shifted(c)), "{c:?}");
    }
}

#[test]
fn a_duplicated_entry_is_refused() {
    for c in HOSTS {
        let host = NativeHost::of_catalog(c).expect("a catalog without kernels");
        // The last native listed twice (the limit plus one), and the first native listed twice: an identity repeated,
        // which the verifier's catalog check refuses before any module is examined.
        let (mut r, h) = rows(host.registry_ref());
        r.push(r.last().unwrap().clone());
        assert_eq!(
            refusal(&registry(r, h), &host),
            Some(Refused::Malformed),
            "{c:?}"
        );
        let (mut r, h) = rows(host.registry_ref());
        r.insert(0, r[0].clone());
        assert_eq!(
            refusal(&registry(r, h), &host),
            Some(Refused::Malformed),
            "{c:?}"
        );
        // The same contract listed twice under a new identity: the run is refused by the host.
        let (mut r, h) = rows(host.registry_ref());
        let mut extra = r.last().unwrap().clone();
        extra.3 = ContractId::new("extra", 1);
        r.push(extra);
        assert_eq!(
            run_against(&registry(r, h), &host),
            Err(VmError::NativeRegistryMismatch),
            "{c:?}"
        );
    }
}

/// Two natives of different contracts exchanged: refused. (`error` returns `Error`, `error_message` a `String`.)
#[test]
fn reordered_entries_of_different_contracts_are_refused() {
    for c in HOSTS {
        let host = NativeHost::of_catalog(c).expect("a catalog without kernels");
        let (mut r, h) = rows(host.registry_ref());
        r.swap(at(c, Native::Error), at(c, Native::ErrorMessage));
        assert_eq!(
            run_against(&registry(r, h), &host),
            Err(VmError::NativeRegistryMismatch),
            "{c:?}"
        );
    }
    // Two collection natives of different parametric signatures.
    let c = Catalog::language(false);
    let host = NativeHost::of_catalog(c).expect("a catalog without kernels");
    let (mut r, h) = rows(host.registry_ref());
    r.swap(at(c, Native::ListPush), at(c, Native::ListGet));
    assert_eq!(
        run_against(&registry(r, h), &host),
        Err(VmError::NativeRegistryMismatch)
    );
}

/// A contract of the same shape with one different fact: a type-parameter bound, a result leaf, a parameter leaf,
/// the variadic bound, a handle type's disposer or fallibility. Each is refused.
#[test]
fn a_wrong_signature_of_the_same_shape_is_refused() {
    use pura_bytecode::{CapabilityBits, NTy, NativeRet};
    let c = Catalog::CONFORMANCE.with_collections();
    let host = NativeHost::of_catalog(c).expect("a catalog without kernels");
    let altered = |f: &dyn Fn(&mut Vec<Row>, &mut Vec<HandleTypeSig>)| {
        let (mut r, mut h) = rows(host.registry_ref());
        f(&mut r, &mut h);
        registry(r, h)
    };
    let cases: Vec<(&str, NativeRegistry)> = vec![
        (
            "Set.insert without its Hashable bound",
            altered(&|r, _| {
                r[at(c, Native::SetInsert)].2.as_mut().unwrap().tparams[0] =
                    CapabilityBits::empty();
            }),
        ),
        (
            "Set.contains returning Unit",
            altered(&|r, _| {
                r[at(c, Native::SetContains)].2.as_mut().unwrap().ret = NTy::Leaf(ValTy::Unit);
            }),
        ),
        (
            "List.remove indexed by Bool",
            altered(&|r, _| {
                r[at(c, Native::ListRemove)].2.as_mut().unwrap().params[1] = NTy::Leaf(ValTy::Bool);
            }),
        ),
        (
            "error_message returning Int",
            altered(&|r, _| {
                r[at(c, Native::ErrorMessage)].0.ret = NativeRet::Val(ValTy::Int);
            }),
        ),
        (
            "error taking an Int",
            altered(&|r, _| r[at(c, Native::Error)].1 = vec![ValTy::Int]),
        ),
        (
            "print without the Printable bound",
            altered(&|r, _| r[at(c, Native::Print)].0.arg_caps = CapabilityBits::empty()),
        ),
        (
            "the two handle types exchanged",
            altered(&|_, h| h.swap(0, 1)),
        ),
    ];
    for (what, reg) in &cases[..6] {
        assert_ne!(reg, host.registry_ref(), "{what}");
        assert_eq!(
            run_against(reg, &host),
            Err(VmError::NativeRegistryMismatch),
            "{what}"
        );
    }
    // Exchanged handle types: each disposer no longer takes its own handle type, which the verifier's catalog check
    // refuses before any module is examined.
    let (what, reg) = &cases[6];
    assert!(
        matches!(
            verify(&trivial_module(), reg),
            Err(VerifyError::NativeCatalogMalformed { .. })
        ),
        "{what}"
    );
}

/// A handle type whose declared fallibility is not its disposer's is refused by the verifier's catalog check, and a
/// handle type whose disposer is another native of the same shape is refused by the host.
#[test]
fn a_wrong_handle_type_is_refused() {
    let c = Catalog::CONFORMANCE;
    let host = NativeHost::of_catalog(c).expect("a catalog without kernels");
    let (r, mut h) = rows(host.registry_ref());
    h[1].fallible = true;
    assert!(matches!(
        verify(&trivial_module(), &registry(r, h)),
        Err(VerifyError::NativeCatalogMalformed { .. })
    ));
    // `test_touch` has the shape of `test_unlock` (one `TestLock`, returns `Unit`): a well-formed catalog that names
    // it as the disposer is not the host's.
    let (r, mut h) = rows(host.registry_ref());
    assert_eq!(h[1].disposer as usize, at(c, Native::TestUnlock));
    h[1].disposer = c.index_of(Native::TestTouch).unwrap();
    assert_eq!(
        run_against(&registry(r, h), &host),
        Err(VmError::NativeRegistryMismatch)
    );
}

/// A module verified for one catalog does not run on the host of another: standard against conformance, with
/// against without the collection natives, in both directions.
#[test]
fn a_module_verified_for_another_catalog_is_refused() {
    for a in HOSTS {
        for b in HOSTS {
            let host = NativeHost::of_catalog(b).expect("a catalog without kernels");
            let reg = NativeRegistry::of_catalog(a);
            let expected = if a == b {
                Ok(())
            } else {
                Err(VmError::NativeRegistryMismatch)
            };
            assert_eq!(run_against(&reg, &host), expected, "{a:?} on {b:?}");
        }
    }
}

/// Natives of one contract exchanged (`Set.insert`/`Set.remove`, `Map.get`/`Map.remove`,
/// `error_secondary_count`/`error_omitted_count`): the contracts at every index are unchanged, but the operations bound
/// at the two indices are not the host's. Their identities differ, so the host refuses the run before execution, and a
/// module that calls one of them is refused by the verifier against the exchanged registry.
#[test]
fn natives_of_one_contract_exchanged_are_refused_by_identity() {
    let c = Catalog::language(false);
    let host = NativeHost::of_catalog(c).expect("a catalog without kernels");
    for (x, y) in [
        (Native::SetInsert, Native::SetRemove),
        (Native::SetRemove, Native::SetContains),
        (Native::MapGet, Native::MapRemove),
        (Native::ErrorSecondaryCount, Native::ErrorOmittedCount),
    ] {
        let (mut r, h) = rows(host.registry_ref());
        let (i, j) = (at(c, x), at(c, y));
        // Same contract (what a comparison of contracts sees) ...
        assert_eq!((&r[i].0, &r[i].1, &r[i].2), (&r[j].0, &r[j].1, &r[j].2));
        r.swap(i, j);
        let swapped = registry(r, h);
        // ... but other operations: not the host's registry, and the run is refused before anything executes.
        assert_ne!(&swapped, host.registry_ref(), "{x:?} {y:?}");
        assert_eq!(
            run_against(&swapped, &host),
            Err(VmError::NativeRegistryMismatch),
            "{x:?} {y:?}"
        );
        // The host's own order is the catalog's: each name is at its key's index.
        assert_eq!(host.name(i), Some(x.name()));
        assert_eq!(host.name(j), Some(y.name()));
    }
    // A module calling `error_secondary_count`, compiled against the host's catalog, is refused by the exchanged
    // registry at the call's import.
    let (mut r, h) = rows(host.registry_ref());
    let (i, j) = (
        at(c, Native::ErrorSecondaryCount),
        at(c, Native::ErrorOmittedCount),
    );
    r.swap(i, j);
    let swapped = registry(r, h);
    let mut m = BytecodeModule::new();
    let k = m.consts.intern(pura_bytecode::Const::Str("x".into()));
    let mut f = FunctionChunk::new("main", 0);
    f.ret_ty = TypeExpr::Prim(PrimTy::Unit);
    f.num_registers = 2;
    f.code = vec![
        Instr::LoadConst { dst: Reg(0), k },
        Instr::CallNative {
            native: NativeIdx(at(c, Native::Error) as u32),
            base: Reg(0),
            argc: 1,
            dst: Reg(0),
        },
        Instr::CallNative {
            native: NativeIdx(i as u32),
            base: Reg(0),
            argc: 1,
            dst: Reg(1),
        },
        Instr::Return { src: None },
    ];
    m.functions.push(f);
    m.imports = Imports::required(&m, host.registry_ref()).unwrap();
    assert!(verify(&m, host.registry_ref()).is_ok());
    assert_eq!(
        verify(&m, &swapped).map(|_| ()),
        Err(VerifyError::NativeIdentityMismatch {
            index: i as u32,
            expected: ContractId::new("error_secondary_count", 1),
            found: ContractId::new("error_omitted_count", 1),
        })
    );
}
