#![no_main]
//! Fuzz module resolution (A4) with in-memory sources: the entry file, application modules and one library, all taken
//! from the input. Reaches path normalization, relative and aliased paths, discovery, cycle detection and every
//! resolution budget (small limits keep each run fast). Must never panic, hang or exceed its budgets. Does not reach any
//! filesystem: the production source providers are not exercised here.
//!
//! Input layout: chunks separated by NUL bytes. Chunk 0 is the entry source. Every later chunk is `path\nsource`, where
//! `path` is a dot-separated logical path; a path starting with `lib:` goes to the library aliased `@lib`.
use libfuzzer_sys::fuzz_target;
use pura_modules::{
    resolve, AliasRecord, EntryInput, MemoryEntry, MemoryPackage, PackageId, PackageRecord,
    ResolutionLimits, ResolvedProgramInput,
};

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
    }
});
