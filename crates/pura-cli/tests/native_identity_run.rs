//! Native identity (bytecode v13) through the whole pipeline: programs that choose different operations of the same
//! signature run, each with its own imports; a module bound to another catalog never runs a single instruction.

use pura_bytecode::{
    verify, BytecodeModule, Const, ContractId, FunctionChunk, Imports, Instr, NativeIdx,
    NativeRegistry, PrimTy, Reg, TypeExpr, VerifyError,
};
use pura_cli::{exit, run_source};
use pura_natives::{Catalog, Native};
use pura_vm::{run, Limits, NativeHost, VmError};

fn run_ok(src: &str) -> String {
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let code = run_source("prog.pr", src, &mut out, &mut err);
    let err = String::from_utf8(err).unwrap();
    assert_eq!(code, exit::SUCCESS, "stderr: {err}");
    assert!(err.is_empty(), "stderr: {err}");
    String::from_utf8(out).unwrap()
}

/// `Map.get` and `Map.remove` have the same signature; a program may call either.
#[test]
fn programs_choosing_operations_of_one_signature_both_run() {
    let prog = |op: &str| {
        format!(
            "fn main() {{\n    let m: Map<Int, Int> = [1: 10, 2: 20]\n    print(m.{op}(1))\n    print(m.get(1))\n}}\n"
        )
    };
    assert_eq!(run_ok(&prog("get")), "Option::Some(10)\nOption::Some(10)\n");
    assert_eq!(run_ok(&prog("remove")), "Option::Some(10)\nOption::None\n");
    let err = |op: &str| format!("fn main() {{\n    print(error_{op}_count(error(\"x\")))\n}}\n");
    assert_eq!(run_ok(&err("secondary")), "0\n");
    assert_eq!(run_ok(&err("omitted")), "0\n");
}

/// `print("start")` then `error_secondary_count(error("x"))`, built against `catalog` with its imports.
fn module(catalog: Catalog) -> BytecodeModule {
    let mut m = BytecodeModule::new();
    let start = m.consts.intern(Const::Str("start".into()));
    let x = m.consts.intern(Const::Str("x".into()));
    let mut f = FunctionChunk::new("main", 0);
    f.ret_ty = TypeExpr::Prim(PrimTy::Unit);
    f.num_registers = 2;
    let idx = |n: Native| NativeIdx(catalog.index_of(n).unwrap());
    f.code = vec![
        Instr::LoadConst {
            dst: Reg(0),
            k: start,
        },
        Instr::CallNative {
            native: idx(Native::Print),
            base: Reg(0),
            argc: 1,
            dst: Reg(0),
        },
        Instr::LoadConst { dst: Reg(0), k: x },
        Instr::CallNative {
            native: idx(Native::Error),
            base: Reg(0),
            argc: 1,
            dst: Reg(0),
        },
        Instr::CallNative {
            native: idx(Native::ErrorSecondaryCount),
            base: Reg(0),
            argc: 1,
            dst: Reg(1),
        },
        Instr::Return { src: None },
    ];
    m.functions.push(f);
    m.imports = Imports::required(&m, &NativeRegistry::of_catalog(catalog)).unwrap();
    m
}

#[test]
fn the_module_runs_on_the_host_it_was_built_for() {
    let c = Catalog::language(false);
    let host = NativeHost::of_catalog(c).expect("a catalog without kernels");
    let m = module(c);
    let v = verify(&m, host.registry_ref()).expect("verifies");
    let mut out = Vec::new();
    run(&v, &host, &mut out, &Limits::default()).expect("runs");
    assert_eq!(String::from_utf8(out).unwrap(), "start\n");
}

/// A host whose catalog places other natives at the module's indices: the conformance catalog inserts the test
/// resource natives before the collection natives, so every collection index differs; the standard catalog without
/// the collection natives lacks them. The module that calls only natives present at equal indices in both catalogs
/// still has the identity of each one checked.
#[test]
fn a_module_bound_to_another_catalog_runs_no_instruction() {
    let built = Catalog::language(false);
    // A module calling `Map.get` (index 15 in the language catalog) is refused by the conformance host, whose index 15
    // is another native, before anything runs.
    let get = built.index_of(Native::MapGet).unwrap();
    let mut m = module(built);
    m.imports.natives.push(pura_bytecode::NativeImport {
        index: get,
        id: ContractId::new("Map.get", 1),
    });
    let other = pura_cli::native_host(true).expect("the driver provides every kernel");
    let found = other.registry_ref().identity(get as usize).unwrap().clone();
    assert_ne!(found.name, "Map.get");
    assert_eq!(
        verify(&m, other.registry_ref()).map(|_| ()),
        Err(VerifyError::NativeIdentityMismatch {
            index: get,
            expected: ContractId::new("Map.get", 1),
            found,
        })
    );
    // A module verified against its own catalog and handed to a host of another catalog is refused when the run is
    // prepared: nothing is written, so not even the first `print` ran.
    let m = module(built);
    let reg = NativeRegistry::of_catalog(built);
    let v = verify(&m, &reg).expect("verifies against its catalog");
    for c in [
        Catalog::language(true),
        Catalog::STANDARD,
        Catalog::CONFORMANCE,
    ] {
        let host = NativeHost::with_services(
            c,
            pura_vm::HostServices {
                kernels: Some(&pura_std_kernels::KERNELS),
                platform: None,
            },
        )
        .expect("every kernel is provided");
        let mut out = Vec::new();
        assert_eq!(
            run(&v, &host, &mut out, &Limits::default()).map(|_| ()),
            Err(VmError::NativeRegistryMismatch),
            "{c:?}"
        );
        assert!(out.is_empty(), "{c:?}: no instruction ran");
    }
}
