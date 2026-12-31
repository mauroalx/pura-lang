//! The native catalog is one contract across the layers: semantic analysis resolves names in it, the compiler and the
//! verifier state it as a bytecode registry, and the VM host implements it. All of them are derived from the
//! declarative catalog; this test checks the derivations against each other for the language catalog and the
//! conformance catalog, with and without the collection natives.

use pura_bytecode::{
    verify, BytecodeModule, FunctionChunk, Instr, NativeRegistry, PrimTy, TypeExpr,
};
use pura_natives::{Catalog, Native};
use pura_vm::NativeHost;

fn trivial_module() -> BytecodeModule {
    let mut f = FunctionChunk::new("main", 0);
    f.ret_ty = TypeExpr::Prim(PrimTy::Unit);
    f.num_registers = 1;
    f.code = vec![Instr::Return { src: None }];
    let mut m = BytecodeModule::new();
    m.functions.push(f);
    m
}

/// The host of `catalog` has the catalog's registry and names, native by native, and the registry passes the
/// verifier's own catalog check.
fn check(catalog: Catalog, host: &NativeHost) {
    assert_eq!(host.catalog(), catalog);
    let registry = NativeRegistry::of_catalog(catalog);
    assert_eq!(host.registry(), registry);
    assert_eq!(host.registry_ref(), &registry);
    assert!(host.has_registry(&registry));
    assert_eq!(host.len(), catalog.len());
    for (i, native) in catalog.natives().enumerate() {
        assert_eq!(host.name(i), Some(native.name()), "native {i}");
        assert_eq!(catalog.index_of(native), Some(i as u32));
    }
    assert_eq!(host.name(catalog.len()), None);
    for (id, h) in catalog.handle_types().enumerate() {
        let sig = host.handle_type(id as u16).expect("a handle type");
        assert_eq!(Some(sig.disposer), catalog.index_of(h.def().disposer));
        assert_eq!(sig.fallible, h.def().fallible);
        assert!(host.is_disposer(sig.disposer));
    }
    assert!(host
        .handle_type(catalog.handle_type_count() as u16)
        .is_none());
    verify(&trivial_module(), &registry).expect("the catalog is well-formed");
}

#[test]
fn every_host_is_its_catalog() {
    check(Catalog::EMPTY, &NativeHost::new());
    check(Catalog::PRINT, &NativeHost::with_print());
    check(Catalog::STANDARD, &NativeHost::standard());
    check(Catalog::CONFORMANCE, &NativeHost::conformance());
    check(
        Catalog::EMPTY.with_collections(),
        &NativeHost::new().with_collections(),
    );
    check(
        Catalog::PRINT.with_collections(),
        &NativeHost::with_print().with_collections(),
    );
    check(
        Catalog::language(false),
        &NativeHost::standard().with_collections(),
    );
    check(
        Catalog::CONFORMANCE.with_collections(),
        &NativeHost::conformance().with_collections(),
    );
    let kernels = pura_vm::HostServices {
        kernels: Some(&pura_std_kernels::KERNELS),
        platform: None,
    };
    check(
        Catalog::CONFORMANCE_WITH_KERNELS,
        &NativeHost::with_services(Catalog::CONFORMANCE_WITH_KERNELS, kernels)
            .expect("the kernels are provided"),
    );
    check(
        Catalog::language(true),
        &pura_cli::native_host(true).expect("the driver provides every kernel"),
    );
}

/// The compiler's registry is the registry of the language catalog without the collection natives.
#[test]
fn the_compilers_registry_is_the_hosts() {
    assert_eq!(
        pura_compile::native_registry(false),
        NativeHost::standard().registry()
    );
    assert_eq!(
        pura_compile::native_registry(true),
        NativeHost::with_services(
            Catalog::CONFORMANCE_WITH_KERNELS,
            pura_vm::HostServices {
                kernels: Some(&pura_std_kernels::KERNELS),
                platform: None,
            },
        )
        .expect("the kernels are provided")
        .registry()
    );
}

/// A module verified against one catalog's registry does not belong to a host of another catalog: no two hosts
/// have equal registries.
#[test]
fn hosts_of_distinct_catalogs_do_not_share_a_registry() {
    let hosts = [
        NativeHost::new(),
        NativeHost::with_print(),
        NativeHost::standard(),
        NativeHost::conformance(),
        NativeHost::new().with_collections(),
        NativeHost::with_print().with_collections(),
        NativeHost::standard().with_collections(),
        NativeHost::conformance().with_collections(),
    ];
    for (i, a) in hosts.iter().enumerate() {
        for (j, b) in hosts.iter().enumerate() {
            assert_eq!(a.has_registry(b.registry_ref()), i == j, "{i} {j}");
        }
    }
}

/// The conformance catalog only adds natives after the language natives, and the collection natives follow.
#[test]
fn the_conformance_catalog_extends_the_language_catalog() {
    let lang: Vec<Native> = Catalog::STANDARD.natives().collect();
    let conf: Vec<Native> = Catalog::CONFORMANCE.natives().collect();
    assert_eq!(lang.len(), 6);
    assert_eq!(conf.len(), 23);
    assert_eq!(&conf[..lang.len()], &lang[..]);
    let names: Vec<&str> = lang.iter().map(|n| n.name()).collect();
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
    assert_eq!(Catalog::STANDARD.handle_type_count(), 0);
}
