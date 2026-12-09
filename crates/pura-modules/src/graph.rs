//! Module discovery, the import graph, cycle detection and the canonical compilation order.
//!
//! Discovery reads one module at a time from an explicit worklist ordered by canonical module name, with no recursion.
//! Every budget is charged before the work it pays for. Diagnostics are ordered by (module canonical name, source
//! offset), so their order never depends on traversal or filesystem order.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use pura_ast::{ImportKind, Program};
use pura_diagnostics::{Category, Diagnostic, Diagnostics};
use pura_parser::parse_unit;
use pura_span::{FileId, SourceFile, SourceSet, Span};

use crate::ids::ModuleId;
use crate::input::{ResolvedProgramInput, ValidatedInput};
use crate::limits::{Budget, Dimension, ResolutionLimits};
use crate::resolve::{normalize, PathError};
use crate::source::SourceError;

/// Most edges shown for one import cycle; a longer cycle shows its first and last halves and the number elided.
pub const MD_CYCLE_EDGES: usize = 16;
/// Most import cycles reported; the rest are counted in one closing diagnostic.
pub const MD_CYCLES: usize = 16;

/// Module-resolution diagnostic codes.
pub mod codes {
    pub const NOT_FOUND: &str = "M0001";
    pub const INVALID_SEGMENT: &str = "M0002";
    pub const STD_UNAVAILABLE: &str = "M0003";
    pub const UNKNOWN_ALIAS: &str = "M0004";
    pub const REJECTED_SOURCE: &str = "M0005";
    pub const INVALID_UTF8: &str = "M0006";
    pub const IMPORT_CYCLE: &str = "M0007";
    pub const RESOLUTION_LIMIT: &str = "M0008";
    pub const INVALID_INPUT: &str = "M0010";
    pub const ESCAPES_ROOT: &str = "M0011";
    pub const IMPORTS_ENTRY: &str = "M0012";
    pub const ENTRY_DIR_NOT_LOGICAL: &str = "M0013";
    pub const FACILITY_UNAVAILABLE: &str = "M0014";
}

/// One discovered module.
pub struct ModuleUnit {
    pub id: ModuleId,
    pub canonical: String,
    /// How the module's file is shown in diagnostics.
    pub display: String,
    pub file: FileId,
    pub program: Program,
    /// The module each import declaration denotes, in `program.imports` order (`None` when it does not resolve). A
    /// reference into [`ModuleGraph::modules`]: an import costs one small index however long the module's path is.
    pub targets: Vec<Option<ModuleRef>>,
}

/// An index into [`ModuleGraph::modules`], the interned set of distinct module identities met during discovery.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ModuleRef(pub u32);

/// The result of module discovery.
pub struct ModuleGraph {
    /// Every read source file, sharing one global offset space.
    pub sources: SourceSet,
    /// Discovered modules; the entry is first.
    pub units: Vec<ModuleUnit>,
    /// Every distinct module identity an import resolved to (loaded or not), interned once; the entry is first.
    pub modules: Vec<ModuleId>,
    /// The unit of each loaded module.
    pub index: BTreeMap<ModuleId, usize>,
    /// The canonical compilation order (dependencies first, ties by canonical name, entry last). `None` when
    /// discovery was incomplete, an import did not resolve to a loaded module, or the graph has a cycle.
    pub order: Option<Vec<usize>>,
    pub diagnostics: Diagnostics,
    /// The `NodeId` the next parsed unit would get (`NodeId`s are unique across all units).
    pub next_node_id: u32,
    /// False when a limit stopped discovery early.
    pub complete: bool,
    /// The budget's final counters, for evidence: `(modules, source bytes, import occurrences, failed lookups, binding
    /// work, resolution work)`.
    pub counters: (u64, u64, u64, u64, u64, u64),
    /// The most module-attached diagnostics held at once during discovery (evidence for the collection bound).
    pub peak_held_diagnostics: usize,
    /// Why the entry file could not be loaded, when it could not (then no unit exists). A driver uses it to report
    /// input errors distinctly from compilation errors.
    pub entry_failure: Option<EntryFailure>,
}

/// Why the entry file could not be loaded.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum EntryFailure {
    /// The source provider refused or failed the read.
    Source(SourceError),
    /// The bytes are not valid UTF-8.
    InvalidUtf8,
    /// A resolution budget (source bytes, modules) was exceeded.
    Limit,
}

impl ModuleGraph {
    /// The identity behind a [`ModuleRef`].
    #[must_use]
    pub fn module(&self, r: ModuleRef) -> &ModuleId {
        &self.modules[r.0 as usize]
    }

    /// The identity import `k` of unit `unit` resolved to, if any.
    #[must_use]
    pub fn target(&self, unit: usize, k: usize) -> Option<&ModuleId> {
        self.units
            .get(unit)
            .and_then(|u| u.targets.get(k))
            .and_then(|t| t.map(|r| self.module(r)))
    }
}

enum Known {
    Loaded(usize),
    Pending,
    Failed(&'static str, String),
}

/// Diagnostics attached to a module, ordered by module canonical name; within a module, its lexical and syntax
/// diagnostics first, in the order the parser emitted them (single-file order, unchanged), then its discovery
/// diagnostics by source offset. The collection never holds more than twice the diagnostic budget: when it
/// reaches that, it is sorted and cut back to the budget, so a flood of failing imports cannot grow memory beyond what
/// the output can ever show.
struct Collector {
    /// `(unit index, class, offset, sequence, diagnostic)`: class 0 is parse (ordered by sequence), class 1 is
    /// discovery (ordered by offset, then sequence).
    keyed: Vec<(usize, u8, u32, u64, Diagnostic)>,
    tail: Vec<Diagnostic>,
    cap: usize,
    peak: usize,
    seq: u64,
}

impl Collector {
    /// A lexical or syntax diagnostic of a unit, kept in emission order.
    fn parse(&mut self, unit: usize, d: Diagnostic, units: &[ModuleUnit]) {
        self.push(unit, 0, d, units);
    }

    /// A discovery diagnostic at a site of a unit, kept in offset order.
    fn at(&mut self, unit: usize, d: Diagnostic, units: &[ModuleUnit]) {
        self.push(unit, 1, d, units);
    }

    fn push(&mut self, unit: usize, class: u8, d: Diagnostic, units: &[ModuleUnit]) {
        self.seq = self.seq.saturating_add(1);
        self.keyed.push((unit, class, d.span.lo, self.seq, d));
        self.peak = self.peak.max(self.keyed.len());
        if self.keyed.len() >= self.cap.saturating_mul(2).max(2) {
            self.compact(units);
        }
    }

    fn compact(&mut self, units: &[ModuleUnit]) {
        self.keyed.sort_by(|a, b| {
            let ka = units.get(a.0).map_or("", |u| u.canonical.as_str());
            let kb = units.get(b.0).map_or("", |u| u.canonical.as_str());
            let oa = if a.1 == 0 { 0 } else { a.2 };
            let ob = if b.1 == 0 { 0 } else { b.2 };
            ka.cmp(kb)
                .then(a.1.cmp(&b.1))
                .then(oa.cmp(&ob))
                .then(a.3.cmp(&b.3))
        });
        self.keyed.truncate(self.cap);
    }
}

fn module_error(code: &'static str, msg: impl Into<String>, span: Span) -> Diagnostic {
    Diagnostic::error(Category::Module, code, msg, span)
}

fn limit_message(d: Dimension) -> String {
    format!("module resolution limit reached: {}", d.describe())
}

fn path_error(e: &PathError) -> (&'static str, String) {
    match e {
        PathError::InvalidSegment(s) => (
            codes::INVALID_SEGMENT,
            format!("`{s}` is not a valid module name (lowercase ASCII letters, digits and `_`, starting with a letter; device names are reserved)"),
        ),
        PathError::StdUnavailable => (
            codes::STD_UNAVAILABLE,
            "standard library modules (`@std`) are not available".to_string(),
        ),
        PathError::UnknownAlias(a) => (codes::UNKNOWN_ALIAS, format!("unknown package alias `@{a}`")),
        PathError::EscapesRoot => (
            codes::ESCAPES_ROOT,
            "this relative path climbs above its package root".to_string(),
        ),
        PathError::ImportsEntry => (
            codes::IMPORTS_ENTRY,
            "the entry module cannot be imported".to_string(),
        ),
        PathError::EntryDirectoryNotLogical => (
            codes::ENTRY_DIR_NOT_LOGICAL,
            "a relative import needs the entry file's directory to be a valid module path".to_string(),
        ),
        PathError::Limit(d) => (codes::RESOLUTION_LIMIT, limit_message(*d)),
    }
}

fn source_error(e: &SourceError) -> (&'static str, String) {
    match e {
        SourceError::NotFound => (codes::NOT_FOUND, "module not found".to_string()),
        SourceError::Rejected { reason } => (
            codes::REJECTED_SOURCE,
            format!("source file rejected: {reason}"),
        ),
        SourceError::TooLarge => (
            codes::RESOLUTION_LIMIT,
            limit_message(Dimension::SourceBytes),
        ),
        SourceError::FacilityUnavailable => (
            codes::FACILITY_UNAVAILABLE,
            "a platform facility required for safe source access is unavailable".to_string(),
        ),
        SourceError::Io(m) => (codes::REJECTED_SOURCE, format!("source file rejected: {m}")),
    }
}

fn display_of(input: &ValidatedInput, id: &ModuleId) -> String {
    match id {
        ModuleId::Entry => input.entry.display.clone(),
        ModuleId::Path { package, path } => {
            let root = input
                .packages
                .get(package)
                .map_or("", |p| p.display_root.as_str());
            let rel = format!("{}.pr", path.join("/"));
            if root.is_empty() {
                rel
            } else {
                format!("{}/{rel}", root.trim_end_matches('/'))
            }
        }
    }
}

/// The binding work an import declaration performs at discovery: one association per selective item, one for a
/// whole-module or wildcard import (the wildcard's expansion is charged when export tables exist).
fn binding_units(kind: &ImportKind) -> u64 {
    match kind {
        ImportKind::Selective(items) => u64::try_from(items.len()).unwrap_or(u64::MAX),
        ImportKind::Whole { .. } | ImportKind::Wildcard { .. } => 1,
    }
}

/// Validates the limits and the input, then discovers every module reachable from the entry. `diag_budget` is the
/// compilation-wide diagnostic budget left for this stage.
#[must_use]
pub fn resolve(
    input: ResolvedProgramInput,
    limits: ResolutionLimits,
    diag_budget: usize,
) -> ModuleGraph {
    let mut diagnostics = Diagnostics::with_budget(diag_budget);
    let empty = |diagnostics: Diagnostics| ModuleGraph {
        sources: SourceSet::new(),
        units: Vec::new(),
        modules: Vec::new(),
        index: BTreeMap::new(),
        order: None,
        diagnostics,
        next_node_id: 0,
        complete: false,
        counters: (0, 0, 0, 0, 0, 0),
        peak_held_diagnostics: 0,
        entry_failure: None,
    };
    if let Err(e) = limits.validate() {
        diagnostics.push(module_error(
            codes::INVALID_INPUT,
            format!(
                "unsupported resolution limit `{}` = {} (supported: 1 to {})",
                e.limit, e.value, e.ceiling
            ),
            Span::point(0),
        ));
        return empty(diagnostics);
    }
    let input = match input.validate(&limits) {
        Ok(v) => v,
        Err(errors) => {
            for e in errors {
                diagnostics.push(module_error(
                    codes::INVALID_INPUT,
                    format!("invalid resolver input: {}", e.0),
                    Span::point(0),
                ));
            }
            return empty(diagnostics);
        }
    };
    discover(&input, limits, diagnostics, diag_budget)
}

#[allow(clippy::too_many_lines)]
fn discover(
    input: &ValidatedInput,
    limits: ResolutionLimits,
    mut out: Diagnostics,
    diag_budget: usize,
) -> ModuleGraph {
    let mut budget = Budget::new(limits);
    let mut sources = SourceSet::new();
    let mut units: Vec<ModuleUnit> = Vec::new();
    // Interned identities: `ids[r]` is the identity of `ModuleRef(r)`, `id_of` finds it, `known[r]` is its state.
    let mut ids: Vec<ModuleId> = Vec::new();
    let mut id_of: BTreeMap<ModuleId, u32> = BTreeMap::new();
    let mut known: Vec<Known> = Vec::new();
    let mut pending: BTreeMap<String, u32> = BTreeMap::new();
    let mut col = Collector {
        keyed: Vec::new(),
        tail: Vec::new(),
        cap: diag_budget,
        peak: 0,
        seq: 0,
    };
    let mut next_node_id: u32 = 0;
    let mut complete = true;
    // Set when an import does not resolve to a loaded module (path error or failed read).
    let mut unresolved = false;

    // Reads and parses one module; returns its unit index. `Err((code, message, stop))`: `stop` means a limit ended
    // discovery.
    let load = |id: ModuleId,
                budget: &mut Budget,
                sources: &mut SourceSet,
                units: &mut Vec<ModuleUnit>,
                col: &mut Collector,
                next_node_id: &mut u32|
     -> Result<usize, (&'static str, String, bool, EntryFailure)> {
        let allowance = budget.read_allowance();
        let read = match &id {
            ModuleId::Entry => input.entry.source.read(allowance),
            ModuleId::Path { package, path } => match input.packages.get(package) {
                Some(p) => p.source.read(path, allowance),
                None => Err(SourceError::NotFound),
            },
        };
        let bytes = read.map_err(|e| {
            let (code, msg) = source_error(&e);
            (code, msg, false, EntryFailure::Source(e))
        })?;
        let n = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
        if n > allowance {
            // A provider that ignored its bound: fail closed, retain nothing.
            return Err((
                codes::RESOLUTION_LIMIT,
                limit_message(Dimension::SourceBytes),
                false,
                EntryFailure::Limit,
            ));
        }
        budget.charge_source_bytes(n).map_err(|d| {
            (
                codes::RESOLUTION_LIMIT,
                limit_message(d),
                true,
                EntryFailure::Limit,
            )
        })?;
        let text = String::from_utf8(bytes).map_err(|_| {
            (
                codes::INVALID_UTF8,
                "source file is not valid UTF-8".to_string(),
                false,
                EntryFailure::InvalidUtf8,
            )
        })?;
        let display = display_of(input, &id);
        let (file, base) = sources
            .add(SourceFile::new(display.clone(), text))
            .map_err(|_| {
                (
                    codes::RESOLUTION_LIMIT,
                    limit_message(Dimension::SourceBytes),
                    true,
                    EntryFailure::Limit,
                )
            })?;
        let canonical = id.canonical_name();
        let Some(sf) = sources.file(file) else {
            return Err((
                codes::RESOLUTION_LIMIT,
                limit_message(Dimension::SourceBytes),
                true,
                EntryFailure::Limit,
            ));
        };
        let parsed = parse_unit(sf, base, *next_node_id, diag_budget);
        *next_node_id = parsed.next_node_id;
        let program = parsed.parsed.program;
        let targets = vec![None; program.imports.len()];
        units.push(ModuleUnit {
            id,
            canonical,
            display,
            file,
            program,
            targets,
        });
        let idx = units.len() - 1;
        for d in parsed.parsed.diagnostics.items() {
            col.parse(idx, d.clone(), units);
        }
        Ok(idx)
    };

    // The entry.
    let mut entry_failure: Option<EntryFailure> = None;
    let entry_ok = match budget.charge_module() {
        Err(d) => {
            entry_failure = Some(EntryFailure::Limit);
            col.tail.push(module_error(
                codes::RESOLUTION_LIMIT,
                limit_message(d),
                Span::point(0),
            ));
            false
        }
        Ok(()) => match load(
            ModuleId::Entry,
            &mut budget,
            &mut sources,
            &mut units,
            &mut col,
            &mut next_node_id,
        ) {
            Ok(i) => {
                ids.push(ModuleId::Entry);
                id_of.insert(ModuleId::Entry, 0);
                known.push(Known::Loaded(i));
                true
            }
            Err((code, msg, _, why)) => {
                col.tail.push(module_error(code, msg, Span::point(0)));
                entry_failure = Some(why);
                false
            }
        },
    };
    if !entry_ok {
        complete = false;
    }

    // The worklist: process each loaded unit's imports, then load the smallest pending module.
    let mut cursor = 0usize;
    'outer: loop {
        if !entry_ok {
            break;
        }
        while cursor < units.len() {
            let ui = cursor;
            cursor += 1;
            let importer = units[ui].id.clone();
            for k in 0..units[ui].program.imports.len() {
                let decl = &units[ui].program.imports[k];
                let site = decl.path.span;
                if let Err(d) = budget.charge_import_occurrence() {
                    col.tail.push(module_error(
                        codes::RESOLUTION_LIMIT,
                        limit_message(d),
                        site,
                    ));
                    complete = false;
                    break 'outer;
                }
                if let Err(d) = budget.charge_binding(binding_units(&decl.kind)) {
                    col.tail.push(module_error(
                        codes::RESOLUTION_LIMIT,
                        limit_message(d),
                        site,
                    ));
                    complete = false;
                    break 'outer;
                }
                let target = match normalize(input, &importer, &decl.path, &mut budget) {
                    Ok(t) => t,
                    Err(PathError::Limit(d)) if d == Dimension::ResolutionWork => {
                        col.tail.push(module_error(
                            codes::RESOLUTION_LIMIT,
                            limit_message(d),
                            site,
                        ));
                        complete = false;
                        break 'outer;
                    }
                    Err(e) => {
                        let (code, msg) = path_error(&e);
                        col.at(ui, module_error(code, msg, site), &units);
                        unresolved = true;
                        continue;
                    }
                };
                let r = if let Some(&r) = id_of.get(&target) {
                    r
                } else {
                    if let Err(d) = budget.charge_module() {
                        col.tail.push(module_error(
                            codes::RESOLUTION_LIMIT,
                            limit_message(d),
                            site,
                        ));
                        complete = false;
                        break 'outer;
                    }
                    // `ids.len()` is bounded by the module limit (≤ 65,536), so it fits in `u32`.
                    let r = u32::try_from(ids.len()).unwrap_or(u32::MAX);
                    pending.insert(target.canonical_name(), r);
                    id_of.insert(target.clone(), r);
                    ids.push(target);
                    known.push(Known::Pending);
                    r
                };
                units[ui].targets[k] = Some(ModuleRef(r));
            }
        }
        // Load the smallest pending module.
        let Some((_, next_ref)) = pending.pop_first() else {
            break;
        };
        let next = ids[next_ref as usize].clone();
        if let Err(d) = budget.charge_work(1) {
            col.tail.push(module_error(
                codes::RESOLUTION_LIMIT,
                limit_message(d),
                Span::point(0),
            ));
            complete = false;
            break;
        }
        if let Err(d) = budget.reserve_failed_lookup() {
            col.tail.push(module_error(
                codes::RESOLUTION_LIMIT,
                limit_message(d),
                Span::point(0),
            ));
            complete = false;
            break;
        }
        match load(
            next.clone(),
            &mut budget,
            &mut sources,
            &mut units,
            &mut col,
            &mut next_node_id,
        ) {
            Ok(i) => {
                budget.release_failed_lookup();
                known[next_ref as usize] = Known::Loaded(i);
            }
            Err((code, msg, stop, _)) => {
                budget.commit_failed_lookup();
                known[next_ref as usize] = Known::Failed(code, msg.clone());
                if stop {
                    col.tail.push(module_error(code, msg, Span::point(0)));
                    complete = false;
                    break;
                }
            }
        }
    }

    // Report each import whose target failed to load, at the import site.
    for ui in 0..units.len() {
        for k in 0..units[ui].targets.len() {
            let Some(ModuleRef(r)) = units[ui].targets[k] else {
                continue;
            };
            if let Known::Failed(code, msg) = &known[r as usize] {
                let site = units[ui].program.imports[k].path.span;
                col.at(ui, module_error(code, msg.clone(), site), &units);
                unresolved = true;
            }
        }
    }

    let index: BTreeMap<ModuleId, usize> = ids
        .iter()
        .zip(&known)
        .filter_map(|(id, k)| match k {
            Known::Loaded(i) => Some((id.clone(), *i)),
            _ => None,
        })
        .collect();
    // The unit of each interned identity, when it is loaded.
    let unit_of = |r: ModuleRef| match known.get(r.0 as usize) {
        Some(Known::Loaded(i)) => Some(*i),
        _ => None,
    };

    // Edges between loaded modules: for each importer, its distinct targets with the first import site, sorted by
    // (target canonical name, site).
    let mut edges: Vec<Vec<(usize, Span)>> = Vec::with_capacity(units.len());
    for u in &units {
        let mut first: BTreeMap<usize, Span> = BTreeMap::new();
        for (k, t) in u.targets.iter().enumerate() {
            if let Some(ti) = t.and_then(unit_of) {
                let site = u.program.imports[k].path.span;
                first
                    .entry(ti)
                    .and_modify(|s| {
                        if site.lo < s.lo {
                            *s = site;
                        }
                    })
                    .or_insert(site);
            }
        }
        let mut list: Vec<(usize, Span)> = first.into_iter().collect();
        list.sort_by(|a, b| {
            units[a.0]
                .canonical
                .cmp(&units[b.0].canonical)
                .then(a.1.lo.cmp(&b.1.lo))
        });
        edges.push(list);
    }

    let mut has_cycle = false;
    if complete {
        match cycles(&units, &edges, &sources, &mut budget) {
            Ok(reports) => {
                has_cycle = !reports.is_empty();
                col.tail.extend(reports);
            }
            Err(d) => {
                col.tail.push(module_error(
                    codes::RESOLUTION_LIMIT,
                    limit_message(d),
                    Span::point(0),
                ));
                complete = false;
            }
        }
    }

    let mut order = None;
    if complete && !unresolved && !has_cycle {
        // The ordering pass visits every module and edge once more; it is charged before it runs.
        let work = (units.len() as u64).saturating_add(edges.iter().map(|e| e.len() as u64).sum());
        match budget.charge_work(work) {
            Ok(()) => order = Some(canonical_order(&units, &edges)),
            Err(d) => {
                col.tail.push(module_error(
                    codes::RESOLUTION_LIMIT,
                    limit_message(d),
                    Span::point(0),
                ));
                complete = false;
            }
        }
    }

    // Output: keyed diagnostics in (module, offset) order, then the graph-level ones.
    col.compact(&units);
    for (_, _, _, _, d) in col.keyed {
        out.push(d);
    }
    for d in col.tail {
        out.push(d);
    }
    ModuleGraph {
        sources,
        units,
        modules: ids,
        index,
        order,
        diagnostics: out,
        next_node_id,
        complete,
        counters: budget.counters(),
        peak_held_diagnostics: col.peak,
        entry_failure,
    }
}

/// Topological order with dependencies first: among modules whose imports are all placed, the smallest canonical name
/// goes next. The entry imports (transitively) every other module, so it is last.
fn canonical_order(units: &[ModuleUnit], edges: &[Vec<(usize, Span)>]) -> Vec<usize> {
    let n = units.len();
    let mut remaining: Vec<usize> = edges.iter().map(Vec::len).collect();
    let mut importers: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (u, list) in edges.iter().enumerate() {
        for (v, _) in list {
            importers[*v].push(u);
        }
    }
    let mut ready: BTreeSet<(&str, usize)> = (0..n)
        .filter(|&u| remaining[u] == 0)
        .map(|u| (units[u].canonical.as_str(), u))
        .collect();
    let mut order = Vec::with_capacity(n);
    while let Some((_, u)) = ready.pop_first() {
        order.push(u);
        for &w in &importers[u] {
            remaining[w] -= 1;
            if remaining[w] == 0 {
                ready.insert((units[w].canonical.as_str(), w));
            }
        }
    }
    order
}

/// Finds every import cycle: iterative Tarjan strongly connected components, then, for each non-trivial component (or
/// self-import), one real cycle through its smallest-named module, found by breadth-first search within the
/// component. Charges one work unit per node and edge visited and per edge rendered.
fn cycles(
    units: &[ModuleUnit],
    edges: &[Vec<(usize, Span)>],
    sources: &SourceSet,
    budget: &mut Budget,
) -> Result<Vec<Diagnostic>, Dimension> {
    let n = units.len();
    let edge_count: u64 = edges.iter().map(|e| e.len() as u64).sum();
    budget.charge_work((n as u64).saturating_add(edge_count))?;

    // Iterative Tarjan.
    let mut idx = vec![usize::MAX; n];
    let mut low = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack: Vec<usize> = Vec::new();
    let mut comp = vec![usize::MAX; n];
    let mut comps: Vec<Vec<usize>> = Vec::new();
    let mut counter = 0usize;
    for root in 0..n {
        if idx[root] != usize::MAX {
            continue;
        }
        let mut call: Vec<(usize, usize)> = vec![(root, 0)];
        idx[root] = counter;
        low[root] = counter;
        counter += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&(v, ei)) = call.last() {
            if ei < edges[v].len() {
                let w = edges[v][ei].0;
                if let Some(top) = call.last_mut() {
                    top.1 += 1;
                }
                if idx[w] == usize::MAX {
                    idx[w] = counter;
                    low[w] = counter;
                    counter += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    call.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(idx[w]);
                }
            } else {
                call.pop();
                if let Some(&(parent, _)) = call.last() {
                    low[parent] = low[parent].min(low[v]);
                }
                if low[v] == idx[v] {
                    let mut members = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        comp[w] = comps.len();
                        members.push(w);
                        if w == v {
                            break;
                        }
                    }
                    comps.push(members);
                }
            }
        }
    }

    // Cyclic components: size > 1, or a self-import.
    let mut cyclic: Vec<(&str, usize)> = Vec::new();
    for (c, members) in comps.iter().enumerate() {
        let self_loop =
            members.len() == 1 && edges[members[0]].iter().any(|(w, _)| *w == members[0]);
        if members.len() > 1 || self_loop {
            if let Some(smallest) = members
                .iter()
                .copied()
                .min_by(|a, b| units[*a].canonical.cmp(&units[*b].canonical))
            {
                cyclic.push((units[smallest].canonical.as_str(), c));
            }
        }
    }
    cyclic.sort();

    let mut reports = Vec::new();
    for (shown, &(_, c)) in cyclic.iter().enumerate() {
        if shown == MD_CYCLES {
            reports.push(module_error(
                codes::IMPORT_CYCLE,
                format!("… and {} more import cycle(s)", cyclic.len() - MD_CYCLES),
                Span::point(0),
            ));
            break;
        }
        let members = &comps[c];
        let Some(start) = members
            .iter()
            .copied()
            .min_by(|a, b| units[*a].canonical.cmp(&units[*b].canonical))
        else {
            continue;
        };
        // BFS from `start` inside the component; the first edge back to `start` closes a shortest real cycle.
        let mut parent: BTreeMap<usize, (usize, Span)> = BTreeMap::new();
        let mut queue = VecDeque::from([start]);
        let mut closing: Option<(usize, Span)> = None;
        'bfs: while let Some(u) = queue.pop_front() {
            for &(w, site) in &edges[u] {
                budget.charge_work(1)?;
                if comp[w] != c {
                    continue;
                }
                if w == start {
                    closing = Some((u, site));
                    break 'bfs;
                }
                if w != start && !parent.contains_key(&w) {
                    parent.insert(w, (u, site));
                    queue.push_back(w);
                }
            }
        }
        // Every member of a cyclic component lies on a cycle, so the search always closes; if it did not, nothing is
        // reported for this component rather than an invented cycle.
        let Some((last, last_site)) = closing else {
            continue;
        };
        // Rebuild start → … → last → start as (importer, site, target) edges.
        let mut path: Vec<(usize, Span, usize)> = vec![(last, last_site, start)];
        let mut v = last;
        while v != start {
            let Some(&(p, s)) = parent.get(&v) else {
                break;
            };
            path.push((p, s, v));
            v = p;
        }
        path.reverse();
        let render = |(from, site, to): &(usize, Span, usize)| -> String {
            let at = sources
                .locate(site.lo)
                .map(|(_, sf, local)| {
                    let lc = sf.line_col(local);
                    format!("{}:{}:{}", sf.name, lc.line, lc.col)
                })
                .unwrap_or_default();
            format!(
                "{} imports {} ({at})",
                units[*from].display, units[*to].display
            )
        };
        let mut parts: Vec<String> = Vec::new();
        if path.len() <= MD_CYCLE_EDGES {
            for e in &path {
                budget.charge_work(1)?;
                parts.push(render(e));
            }
        } else {
            let half = MD_CYCLE_EDGES / 2;
            for e in &path[..half] {
                budget.charge_work(1)?;
                parts.push(render(e));
            }
            parts.push(format!(
                "… {} more import(s) …",
                path.len() - MD_CYCLE_EDGES
            ));
            for e in &path[path.len() - half..] {
                budget.charge_work(1)?;
                parts.push(render(e));
            }
        }
        let truncated = path.len() > MD_CYCLE_EDGES;
        reports.push(module_error(
            codes::IMPORT_CYCLE,
            format!(
                "import cycle of {} module(s){}: {}",
                path.len(),
                if truncated { " (shortened)" } else { "" },
                parts.join("; ")
            ),
            path[0].1,
        ));
    }
    Ok(reports)
}
