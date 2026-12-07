//! The native catalog is one contract across the layers: semantic analysis types calls against it (identity =
//! position), the compiler states it as a bytecode registry, and the VM host implements it. For both the language
//! catalog and the conformance catalog, the host's registry must equal the compiler's (arity, return contracts,
//! capability requirements and the handle-type catalog), the names must agree position by position, and the catalog
//! must pass the verifier's own consistency check.

use pura_bytecode::{verify, BytecodeModule, FunctionChunk, Instr, PrimTy, TypeExpr};
use pura_vm::NativeHost;

fn trivial_module() -> BytecodeModule {
    let mut f = FunctionChunk::new("main", 0);
    f.ret_ty = TypeExpr::Prim(PrimTy::Unit);
    f.num_registers = 1;
    f.code = vec![Instr::Return { src: None }];
    let mut m = BytecodeModule::new();
    m.functions = vec![f];
    m
}

fn check(conformance: bool, host: &NativeHost) {
    let compiled = pura_compile::native_registry(conformance);
    assert_eq!(
        host.registry(),
        compiled,
        "host registry = compiler registry"
    );
    let catalog = pura_sema::native_catalog(conformance);
    assert_eq!(host.len(), catalog.len());
    for (i, d) in catalog.iter().enumerate() {
        assert_eq!(host.name(i), Some(d.name), "native {i}");
    }
    let handles = pura_sema::handle_catalog(conformance);
    assert_eq!(compiled.handle_type_count(), handles.len());
    for (id, h) in handles.iter().enumerate() {
        let sig = host.handle_type(id as u16).expect("declared handle type");
        assert_eq!(
            host.name(sig.disposer as usize),
            Some(h.disposer),
            "{}",
            h.name
        );
        assert_eq!(sig.fallible, h.fallible, "{}", h.name);
    }
    assert!(host.handle_type(handles.len() as u16).is_none());
    // The catalog passes the verifier's consistency check (checked before any module work).
    assert!(verify(&trivial_module(), &compiled).is_ok());
}

#[test]
fn the_language_catalog_agrees_across_layers() {
    let host = NativeHost::standard();
    check(false, &host);
    let names: Vec<&str> = pura_sema::native_catalog(false)
        .iter()
        .map(|d| d.name)
        .collect();
    assert_eq!(
        names,
        [
            "print",
            "error",
            "error_message",
            "error_secondary_count",
            "error_secondary",
            "error_omitted_count"
        ]
    );
    assert!(pura_sema::handle_catalog(false).is_empty());
}

#[test]
fn the_conformance_catalog_agrees_across_layers() {
    check(true, &NativeHost::conformance());
    // The conformance catalog extends the language catalog: same identities for the shared prefix.
    let lang = pura_sema::native_catalog(false);
    let conf = pura_sema::native_catalog(true);
    assert!(conf.len() > lang.len());
    for (a, b) in lang.iter().zip(&conf) {
        assert_eq!(a.name, b.name);
    }
    assert!(conf[lang.len()..].iter().all(|d| d.conformance_only));
}

#[test]
fn the_two_catalogs_are_distinct_registries() {
    // A module verified against one catalog cannot run on the other host (the runtime registry comparison).
    assert_ne!(
        NativeHost::standard().registry(),
        pura_compile::native_registry(true)
    );
    assert_ne!(
        NativeHost::conformance().registry(),
        pura_compile::native_registry(false)
    );
}
