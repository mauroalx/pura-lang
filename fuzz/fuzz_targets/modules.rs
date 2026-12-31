#![no_main]
//! Fuzz module resolution and multi-module semantic analysis (A4) with in-memory sources: the entry file, application
//! modules and one library, all taken from the input. Reaches path normalization, relative and aliased paths, discovery,
//! cycle detection and every resolution budget; then, for a resolved acyclic program, name binding (imports, aliases,
//! qualified names, re-exports, wildcard tiers, visibility), per-module prelude shadowing and the semantic checks over
//! all modules; then, for an analyzed program, constant evaluation, lowering into one bytecode module, verification
//! (where only the cleanup-depth and expanding-instantiation limits may refuse compiler output) and execution under
//! small explicit budgets (steps, frames, call depth, equality and resolution work), with output discarded. Small
//! limits keep each run fast. Must never panic, hang or exceed its budgets. Does not reach any filesystem: the
//! production source providers are not exercised here.
//!
//! Input layout: chunks separated by NUL bytes. Chunk 0 is the entry source. Every later chunk is `path\nsource`, where
//! `path` is a dot-separated logical path; a path starting with `lib:` goes to the library aliased `@lib`.
use libfuzzer_sys::fuzz_target;
use pura_modules::{
    resolve, AliasRecord, EntryInput, MemoryEntry, MemoryPackage, PackageId, PackageRecord,
    ResolutionLimits, ResolvedProgramInput,
};
use pura_compile::{evaluate_program_consts_with_budget, lower_program_with_budget, CompileUnit};
use pura_sema::{analyze_modules, AnalysisOptions, BindingLimits, UnitInput};

fuzz_target!(|data: &[u8]| {
    let mut chunks = data.split(|b| *b == 0);
    let entry = chunks.next().unwrap_or_default().to_vec();
    let mut app = MemoryPackage::new();
    let mut lib = MemoryPackage::new();
    for chunk in chunks.take(64) {
        let (head, body) = match chunk.iter().position(|b| *b == b'\n') {
            Some(i) => (&chunk[..i], chunk[i + 1..].to_vec()),
            None => (chunk, Vec::new()),
        };
        let Ok(head) = std::str::from_utf8(head) else { continue };
        if let Some(p) = head.strip_prefix("lib:") {
            lib = lib.with_bytes(p, body);
        } else {
            app = app.with_bytes(head, body);
        }
    }
    let lib_id = PackageId::Library { name: "lib".to_string(), disambiguator: String::new() };
    let input = ResolvedProgramInput {
        entry: EntryInput {
            display: "main.pr".to_string(),
            dir: vec!["app".to_string()],
            stem: "main".to_string(),
            source: Box::new(MemoryEntry::bytes(entry)),
        },
        packages: vec![
            PackageRecord { id: PackageId::Application, display_root: "src".to_string(), source: Box::new(app) },
            PackageRecord { id: lib_id.clone(), display_root: "lib".to_string(), source: Box::new(lib) },
        ],
        aliases: vec![AliasRecord {
            importer: PackageId::Application,
            alias: "lib".to_string(),
            target: lib_id,
        }],
    };
    let limits = ResolutionLimits {
        max_modules: 64,
        max_file_bytes: 64 << 10,
        max_total_source_bytes: 1 << 20,
        max_import_occurrences: 1024,
        max_failed_lookups: 16,
        max_binding_work: 4096,
        max_resolution_work: 1 << 16,
        ..ResolutionLimits::DEFAULT
    };
    let g = resolve(input, limits, 100);
    // Invariants: diagnostics stay within budget; an order exists only for a complete, resolved, acyclic graph, and then
    // it lists every module once with the entry last.
    assert!(g.diagnostics.items().len() <= 100);
    if let Some(order) = &g.order {
        assert!(g.complete);
        assert_eq!(order.len(), g.units.len());
        assert_eq!(order.last().copied(), Some(0));
        let mut seen = vec![false; g.units.len()];
        for &i in order {
            assert!(!seen[i]);
            seen[i] = true;
        }
        // Semantic analysis of the whole program, in canonical order. Every import target precedes its importer.
        let mut pos = vec![usize::MAX; g.units.len()];
        for (p, &u) in order.iter().enumerate() {
            pos[u] = p;
        }
        let mut units = Vec::with_capacity(order.len());
        for &u in order {
            let unit = &g.units[u];
            let mut targets = Vec::with_capacity(unit.targets.len());
            for t in &unit.targets {
                let r = t.expect("a complete graph resolves every import");
                let p = pos[g.index[g.module(r)]];
                assert!(p < pos[u], "an import target precedes its importer");
                targets.push(p);
            }
            units.push(UnitInput {
                canonical: unit.canonical.clone(),
                is_entry: u == 0,
                program: &unit.program,
                targets,
            });
        }
        let a = analyze_modules(
            &units,
            100,
            AnalysisOptions::default(),
            BindingLimits {
                max_binding_work: 4096,
                max_binding_bytes: 1 << 16,
                max_declaration_name_bytes: 1 << 20,
                max_lookup_work: 4096,
            },
        );
        assert!(a.diagnostics.items().len() <= 100);
        // A model exists exactly when no error was reported, and then its work counters respect the limits.
        assert_eq!(a.model.is_some(), !a.diagnostics.has_errors());
        if let Some(m) = &a.model {
            assert!(m.binding_work_used() <= 4096 && m.lookup_work_used() <= 4096);
            assert!(m.binding_bytes_used() <= 1 << 16);
            assert!(m.declaration_name_bytes_used() <= 1 << 20);
            // Lowering, verification and bounded execution of the whole program.
            let cunits: Vec<CompileUnit<'_>> = units
                .iter()
                .map(|u| CompileUnit { canonical: &u.canonical, is_entry: u.is_entry, program: u.program })
                .collect();
            let consts = evaluate_program_consts_with_budget(&cunits, m, 100);
            if consts.diagnostics.has_errors() {
                return;
            }
            let low = lower_program_with_budget(&cunits, m, &consts, "main.pr", 100);
            if low.diagnostics.has_errors() {
                return;
            }
            // The compiler's output must verify, except for the two static limits the language contract assigns to
            // the verifier rather than to the front end: more registered cleanup entries in one frame than the
            // verifier admits, and a generic instantiation that grows without bound. A program reaching either one
            // is analysed and lowered without a diagnostic and then refused before it runs (the conformance
            // programs `runtime/cleanup_depth_over_limit.pr` and `runtime/generic_prohibited_growth.pr`). Every
            // other verifier error on compiler output is a defect of the compiler or of the verifier.
            let host = pura_vm::NativeHost::standard().with_collections();
            let reg = host.registry();
            let v = match pura_bytecode::verify(&low.module, &reg) {
                Ok(v) => v,
                Err(
                    pura_bytecode::VerifyError::CleanupDepthExceeded { .. }
                    | pura_bytecode::VerifyError::ExpandingInstantiation { .. },
                ) => return,
                Err(e) => panic!("compiler output verifies: {e:?}"),
            };
            let limits = pura_vm::Limits {
                steps: pura_vm::StepPolicy::finite(20_000).expect("supported step budget"),
                max_call_depth: 64,
                max_frame_registers: 4096,
                max_total_registers: 65_536,
                max_eq_work: 1 << 14,
                max_resolve_work: 1 << 14,
                ..pura_vm::Limits::default()
            };
            let _ = pura_vm::run(&v, &host, &mut std::io::sink(), &limits);
        }
    }
});
