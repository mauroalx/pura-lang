//! Multi-file resolution fixtures: `conformance/modules/<case>/`.
//!
//! A case holds `case.txt` and a source tree:
//! - `app/…` is the application package root; `libs/<alias>/…` is a library supplied under `@alias`;
//! - `case.txt` lines: `entry: <path under app/>`, `lib: <alias>`, then either `expect: <category:code>` lines (the exact
//!   diagnostics, in order) or `order: <canonical name>` lines (the exact compilation order of a clean resolution).
//!
//! The harness reads the fixture files into in-memory packages (it is test infrastructure, not a source provider) and
//! runs the production resolver on them.

use std::fs;
use std::path::{Path, PathBuf};

use pura_modules::{
    resolve, AliasRecord, EntryInput, MemoryEntry, MemoryPackage, PackageId, PackageRecord,
    ResolutionLimits, ResolvedProgramInput,
};

fn fixtures_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance/modules")
}

/// Every `.pr` file under `root`, as (logical path segments, bytes), in sorted order.
fn collect(root: &Path) -> Vec<(Vec<String>, Vec<u8>)> {
    let mut out = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let mut entries: Vec<_> = fs::read_dir(&dir)
            .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
            .map(|e| e.expect("dir entry").path())
            .collect();
        entries.sort();
        for p in entries {
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "pr") {
                let rel = p.strip_prefix(root).expect("under root");
                let mut segs: Vec<String> = rel
                    .iter()
                    .map(|c| c.to_string_lossy().into_owned())
                    .collect();
                if let Some(last) = segs.last_mut() {
                    *last = last.trim_end_matches(".pr").to_string();
                }
                out.push((segs, fs::read(&p).expect("read fixture")));
            }
        }
    }
    out.sort();
    out
}

fn package(root: &Path) -> MemoryPackage {
    let mut pkg = MemoryPackage::new();
    for (segs, bytes) in collect(root) {
        pkg = pkg.with_bytes(&segs.join("."), bytes);
    }
    pkg
}

fn run_case(dir: &Path) -> Result<(), String> {
    let spec = fs::read_to_string(dir.join("case.txt")).map_err(|e| e.to_string())?;
    let mut entry = None;
    let mut libs = Vec::new();
    let mut expect = Vec::new();
    let mut order = Vec::new();
    for line in spec
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
    {
        let (k, v) = line.split_once(':').ok_or(format!("bad line `{line}`"))?;
        let v = v.trim().to_string();
        match k.trim() {
            "entry" => entry = Some(v),
            "lib" => libs.push(v),
            "expect" => expect.push(v),
            "order" => order.push(v),
            other => return Err(format!("unknown key `{other}`")),
        }
    }
    let entry = entry.ok_or("missing `entry:`")?;
    let entry_path = dir.join("app").join(&entry);
    let rel: Vec<String> = Path::new(&entry)
        .iter()
        .map(|c| c.to_string_lossy().into_owned())
        .collect();
    let stem = rel
        .last()
        .cloned()
        .unwrap_or_default()
        .trim_end_matches(".pr")
        .to_string();
    let entry_dir = rel[..rel.len().saturating_sub(1)].to_vec();
    let mut packages = vec![PackageRecord {
        id: PackageId::Application,
        display_root: "app".to_string(),
        source: Box::new(package(&dir.join("app"))),
    }];
    let mut aliases = Vec::new();
    for alias in &libs {
        let id = PackageId::Library {
            name: alias.clone(),
            disambiguator: String::new(),
        };
        packages.push(PackageRecord {
            id: id.clone(),
            display_root: format!("libs/{alias}"),
            source: Box::new(package(&dir.join("libs").join(alias))),
        });
        aliases.push(AliasRecord {
            importer: PackageId::Application,
            alias: alias.clone(),
            target: id,
        });
    }
    let input = ResolvedProgramInput {
        entry: EntryInput {
            display: format!("app/{entry}"),
            dir: entry_dir,
            stem,
            source: Box::new(MemoryEntry::bytes(
                fs::read(&entry_path).map_err(|e| e.to_string())?,
            )),
        },
        packages,
        aliases,
    };
    let g = resolve(input, ResolutionLimits::DEFAULT, 100);
    let got = g.diagnostics.semantic_ids();
    if got != expect {
        let rendered: Vec<String> = g
            .diagnostics
            .items()
            .iter()
            .map(|d| d.render_in(&g.sources))
            .collect();
        return Err(format!(
            "diagnostics: expected {expect:?}, got {got:?}\n{}",
            rendered.join("\n")
        ));
    }
    if !order.is_empty() {
        let names: Vec<String> = g
            .order
            .as_ref()
            .ok_or("no order")?
            .iter()
            .map(|&i| g.units[i].canonical.clone())
            .collect();
        if names != order {
            return Err(format!("order: expected {order:?}, got {names:?}"));
        }
    }
    Ok(())
}

#[test]
fn module_fixtures() {
    let root = fixtures_root();
    let mut cases: Vec<PathBuf> = fs::read_dir(&root)
        .expect("conformance/modules")
        .map(|e| e.expect("entry").path())
        .filter(|p| p.is_dir())
        .collect();
    cases.sort();
    assert!(!cases.is_empty(), "no fixtures under {}", root.display());
    let mut failures = Vec::new();
    for c in &cases {
        if let Err(e) = run_case(c) {
            failures.push(format!("{}: {e}", c.display()));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}
