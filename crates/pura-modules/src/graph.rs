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
    /// The module each import declaration denotes, in `program.imports` order (`None` when it does not resolve).
    pub targets: Vec<Option<ModuleId>>,
}

/// The result of module discovery.
pub struct ModuleGraph {
    /// Every read source file, sharing one global offset space.
    pub sources: SourceSet,
    /// Discovered modules; the entry is first.
    pub units: Vec<ModuleUnit>,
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
}

enum Known {
    Loaded(usize),
    Pending,
    Failed(&'static str, String),
}

struct Collector {
    /// `(module canonical name, offset, diagnostic)`, sorted before output.
    keyed: Vec<(String, u32, Diagnostic)>,
    tail: Vec<Diagnostic>,
}

impl Collector {
    fn at(&mut self, module: &str, d: Diagnostic) {
        self.keyed.push((module.to_string(), d.span.lo, d));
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
        index: BTreeMap::new(),
        order: None,
        diagnostics,
        next_node_id: 0,
        complete: false,
        counters: (0, 0, 0, 0, 0, 0),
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
    let mut known: BTreeMap<ModuleId, Known> = BTreeMap::new();
    let mut pending: BTreeMap<String, ModuleId> = BTreeMap::new();
    let mut col = Collector {
        keyed: Vec::new(),
        tail: Vec::new(),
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
     -> Result<usize, (&'static str, String, bool)> {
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
            (code, msg, false)
        })?;
        let n = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
        if n > allowance {
            // A provider that ignored its bound: fail closed, retain nothing.
            return Err((
                codes::RESOLUTION_LIMIT,
                limit_message(Dimension::SourceBytes),
                false,
            ));
        }
        budget
            .charge_source_bytes(n)
            .map_err(|d| (codes::RESOLUTION_LIMIT, limit_message(d), true))?;
        let text = String::from_utf8(bytes).map_err(|_| {
            (
                codes::INVALID_UTF8,
                "source file is not valid UTF-8".to_string(),
                false,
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
                )
            })?;
        let canonical = id.canonical_name();
        let Some(sf) = sources.file(file) else {
            return Err((
                codes::RESOLUTION_LIMIT,
                limit_message(Dimension::SourceBytes),
                true,
            ));
        };
        let remaining = diag_budget.saturating_sub(col.keyed.len());
        let parsed = parse_unit(sf, base, *next_node_id, remaining);
        *next_node_id = parsed.next_node_id;
        for d in parsed.parsed.diagnostics.items() {
            col.at(&canonical, d.clone());
        }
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
        Ok(units.len() - 1)
    };

    // The entry.
    let entry_ok = match budget.charge_module() {
        Err(d) => {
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
                known.insert(ModuleId::Entry, Known::Loaded(i));
                true
            }
            Err((code, msg, _)) => {
                col.tail.push(module_error(code, msg, Span::point(0)));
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
            let importer_name = units[ui].canonical.clone();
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
                        col.at(&importer_name, module_error(code, msg, site));
                        unresolved = true;
                        continue;
                    }
                };
                units[ui].targets[k] = Some(target.clone());
                if !known.contains_key(&target) {
                    if let Err(d) = budget.charge_module() {
                        col.tail.push(module_error(
                            codes::RESOLUTION_LIMIT,
                            limit_message(d),
                            site,
                        ));
                        complete = false;
                        break 'outer;
                    }
                    known.insert(target.clone(), Known::Pending);
                    pending.insert(target.canonical_name(), target);
                }
            }
        }
        // Load the smallest pending module.
        let Some((_, next)) = pending.pop_first() else {
            break;
        };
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
                known.insert(next, Known::Loaded(i));
            }
            Err((code, msg, stop)) => {
                budget.commit_failed_lookup();
                known.insert(next, Known::Failed(code, msg.clone()));
                if stop {
                    col.tail.push(module_error(code, msg, Span::point(0)));
                    complete = false;
                    break;
                }
            }
        }
    }

    // Report each import whose target failed to load, at the import site.
    for u in &units {
        for (k, t) in u.targets.iter().enumerate() {
            if let Some(Known::Failed(code, msg)) = t.as_ref().and_then(|t| known.get(t)) {
                let site = u.program.imports[k].path.span;
                col.at(&u.canonical, module_error(code, msg.clone(), site));
                unresolved = true;
            }
        }
    }

    let index: BTreeMap<ModuleId, usize> = known
        .iter()
        .filter_map(|(id, k)| match k {
            Known::Loaded(i) => Some((id.clone(), *i)),
            _ => None,
        })
        .collect();

    // Edges between loaded modules: for each importer, its distinct targets with the first import site, sorted by
    // (target canonical name, site).
    let mut edges: Vec<Vec<(usize, Span)>> = Vec::with_capacity(units.len());
    for u in &units {
        let mut first: BTreeMap<usize, Span> = BTreeMap::new();
        for (k, t) in u.targets.iter().enumerate() {
            if let Some(&ti) = t.as_ref().and_then(|t| index.get(t)) {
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
    col.keyed.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
    for (_, _, d) in col.keyed {
        out.push(d);
    }
    for d in col.tail {
        out.push(d);
    }
    ModuleGraph {
        sources,
        units,
        index,
        order,
        diagnostics: out,
        next_node_id,
        complete,
        counters: budget.counters(),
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
