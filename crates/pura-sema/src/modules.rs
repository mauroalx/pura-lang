//! Multi-module name binding (A4).
//!
//! Before any type is resolved, this pass builds, for every module of a program, the names its scope binds. It works
//! only on the parsed modules and the import targets the module resolver established.
//!
//! - **Strong names** are the module's own top-level declarations, its explicitly imported names and its named
//!   re-exports.
//! - **Weak names** are the names a wildcard import brings in. A strong name always prevails over a weak one, and
//!   E0051 is reported when that hides a different declaration.
//! - **Module aliases** come from whole-module imports. `m.x` is qualified access to the public names of `m`.
//!
//! There are two namespaces, as in a single module: types (records and enums) and values (functions and
//! constants).
//!
//! Every binding refers to the original declaration ([`DeclRef`]). Aliases, re-exports and wildcards never create
//! identities, so the same declaration reached by several paths is one candidate. Binding work is charged against
//! [`BindingLimits::max_binding_work`] **before** each binding set is built.

use std::collections::{BTreeMap, BTreeSet};

use pura_ast::{ImportKind, Item, Program, Visibility};
use pura_diagnostics::{Category, Diagnostic, Diagnostics};
use pura_span::Span;

/// One module of a whole program, as semantic analysis consumes it.
pub struct UnitInput<'a> {
    /// The canonical module name (`$entry`, `$app:a.b`, `lib#d:a.b`); it qualifies the module's declarations.
    pub canonical: String,
    /// True for the entry module, whose declarations keep their bare names.
    pub is_entry: bool,
    pub program: &'a Program,
    /// For each import declaration of `program`, in order, the index (into the unit list) of the module it names.
    /// Every target must precede its importer in the unit list (dependencies first).
    pub targets: Vec<usize>,
}

/// Budgets for name binding, charged before the work. The units match the module resolver's binding-work and
/// resolution-work dimensions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BindingLimits {
    /// Name associations created by imports: one per selective item and re-export (plus one per namespace bound); the
    /// export-table size plus one per wildcard import and per module alias (whose qualified names `m.x` are all
    /// bound); one per wildcard candidate examined. A module's own declarations are not charged.
    pub max_binding_work: u64,
    /// Candidates examined by lookups of names that are ambiguous at use, summed over every such lookup.
    pub max_lookup_work: u64,
}

impl BindingLimits {
    pub const DEFAULT: BindingLimits = BindingLimits {
        max_binding_work: 1_048_576,
        max_lookup_work: 4_194_304,
    };
}

/// A declaration: the module that declares it and its index among that module's items. This is the declaration's
/// identity, whatever name or path reaches it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) struct DeclRef {
    pub unit: u32,
    pub item: u32,
}

/// The two namespaces of a module scope.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Ns {
    Type,
    Value,
}

/// A candidate of a name that is ambiguous at use.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum Candidate {
    Decl(DeclRef),
    Prelude,
}

/// The names of one namespace of one module scope.
#[derive(Default)]
pub(crate) struct NsScope {
    /// Strong names: name → (declaration, binding site).
    pub strong: BTreeMap<String, (DeclRef, Span)>,
    /// Weak names that resolve: exactly one declaration, not hidden, not ambiguous.
    pub weak: BTreeMap<String, DeclRef>,
    /// Names that are ambiguous at use (E0047), with their candidates in canonical order.
    pub ambiguous: BTreeMap<String, Vec<Candidate>>,
    /// Public names of the module: its `pub` declarations and named re-exports → the original declaration.
    pub exports: BTreeMap<String, DeclRef>,
}

/// The scope of one module.
#[derive(Default)]
pub(crate) struct UnitScope {
    pub types: NsScope,
    pub values: NsScope,
    /// Module aliases: name → (module index, binding site).
    pub aliases: BTreeMap<String, (usize, Span)>,
}

impl UnitScope {
    pub fn ns(&self, ns: Ns) -> &NsScope {
        match ns {
            Ns::Type => &self.types,
            Ns::Value => &self.values,
        }
    }
    fn ns_mut(&mut self, ns: Ns) -> &mut NsScope {
        match ns {
            Ns::Type => &mut self.types,
            Ns::Value => &mut self.values,
        }
    }
    fn strong_any(&self, name: &str) -> Option<Span> {
        self.types
            .strong
            .get(name)
            .or_else(|| self.values.strong.get(name))
            .map(|(_, s)| *s)
    }
}

/// The prelude names of each namespace: a weak name equal to one of them is ambiguous with the prelude.
pub(crate) const PRELUDE_TYPES: [&str; 3] = ["Option", "Result", "Error"];
pub(crate) const PRELUDE_VALUES: [&str; 4] = ["Some", "None", "Ok", "Err"];

/// Diagnostic codes of name binding.
pub mod codes {
    /// A private declaration of another module is named through an import or qualification.
    pub const PRIVATE_DECL: &str = "E0043";
    /// A module neither declares nor re-exports the named item.
    pub const UNKNOWN_EXPORT: &str = "E0044";
    /// A public declaration's resolved signature mentions a non-public nominal type.
    pub const PRIVATE_IN_PUBLIC: &str = "E0045";
    /// A strong name is bound twice in one module scope, or a module is imported twice in the same way.
    pub const DUPLICATE_BINDING: &str = "E0046";
    /// A name is ambiguous at its use: several wildcard imports, or a wildcard import and the prelude, provide
    /// different declarations.
    pub const AMBIGUOUS_NAME: &str = "E0047";
    /// A module alias is shadowed by a declaration, parameter, local, pattern binding or closure name.
    pub const ALIAS_SHADOWED: &str = "E0048";
    /// A value of an intrinsic prelude type appears in a module that shadows that type's name.
    pub const INTRINSIC_IN_SHADOWING_MODULE: &str = "E0050";
    /// A wildcard-imported name is hidden by a strong name (warning).
    pub const WILDCARD_HIDDEN: &str = "E0051";
    /// A name-binding resource limit is exhausted (module category).
    pub const RESOLUTION_LIMIT: &str = "M0008";
}

/// The kind of a top-level item: its namespace.
pub(crate) fn item_ns(item: &Item) -> Ns {
    match item {
        Item::Record(_) | Item::Enum(_) => Ns::Type,
        Item::Func(_) | Item::Const(_) => Ns::Value,
    }
}

pub(crate) fn item_name(item: &Item) -> &pura_ast::Ident {
    match item {
        Item::Func(f) => &f.name,
        Item::Const(c) => &c.name,
        Item::Record(r) => &r.name,
        Item::Enum(e) => &e.name,
    }
}

fn item_public(item: &Item) -> bool {
    let vis = match item {
        Item::Func(f) => f.vis,
        Item::Const(c) => c.vis,
        Item::Record(r) => r.vis,
        Item::Enum(e) => e.vis,
    };
    vis == Visibility::Public
}

/// The result of name binding: one scope per module and the work charged. An exhausted budget has been reported
/// as an error, so no model is produced.
pub(crate) struct Binding {
    pub scopes: Vec<UnitScope>,
    pub binding_work: u64,
}

struct Binder<'u, 'a> {
    units: &'u [UnitInput<'a>],
    limits: BindingLimits,
    work: u64,
    exhausted: bool,
    diags: &'u mut Diagnostics,
}

impl Binder<'_, '_> {
    fn error(&mut self, code: &'static str, msg: String, span: Span) {
        self.diags
            .push(Diagnostic::error(Category::Semantic, code, msg, span));
    }

    /// Charges `units` of binding work before the work. On exhaustion, reports once and returns false: no further
    /// binding is performed (the analysis fails closed).
    fn charge(&mut self, units: u64, span: Span) -> bool {
        if self.exhausted {
            return false;
        }
        match self.work.checked_add(units) {
            Some(w) if w <= self.limits.max_binding_work => {
                self.work = w;
                true
            }
            _ => {
                self.exhausted = true;
                self.diags.push(Diagnostic::error(
                    Category::Module,
                    codes::RESOLUTION_LIMIT,
                    format!(
                        "module resolution limit exceeded: name-binding work (at most {})",
                        self.limits.max_binding_work
                    ),
                    span,
                ));
                false
            }
        }
    }

    fn module_name(&self, unit: usize) -> &str {
        &self.units[unit].canonical
    }
}

/// Builds every module scope, in unit order (dependencies first), reporting binding diagnostics in canonical order
/// and then source order.
pub(crate) fn bind(
    units: &[UnitInput<'_>],
    limits: BindingLimits,
    diags: &mut Diagnostics,
) -> Binding {
    let mut b = Binder {
        units,
        limits,
        work: 0,
        exhausted: false,
        diags,
    };
    let mut scopes: Vec<UnitScope> = Vec::with_capacity(units.len());
    for (u, unit) in units.iter().enumerate() {
        let scope = bind_unit(&mut b, &scopes, u, unit);
        scopes.push(scope);
    }
    Binding {
        scopes,
        binding_work: b.work,
    }
}

fn bind_unit(
    b: &mut Binder<'_, '_>,
    done: &[UnitScope],
    u: usize,
    unit: &UnitInput<'_>,
) -> UnitScope {
    let mut sc = UnitScope::default();
    let own = |item: usize| DeclRef {
        unit: u as u32,
        item: item as u32,
    };
    // Weak candidates per namespace: name → (identity, the wildcard import's span).
    let mut weak: [BTreeMap<String, Vec<(DeclRef, Span)>>; 2] = [BTreeMap::new(), BTreeMap::new()];
    let mut whole_targets: BTreeSet<usize> = BTreeSet::new();
    let mut wildcard_targets: BTreeSet<usize> = BTreeSet::new();
    for (k, import) in unit.program.imports.iter().enumerate() {
        let Some(&t) = unit.targets.get(k) else {
            continue;
        };
        // Targets precede their importer; anything else is not a valid resolved input and is skipped.
        let Some(target) = done.get(t) else {
            continue;
        };
        let export_size = (target.types.exports.len() + target.values.exports.len()) as u64;
        match &import.kind {
            ImportKind::Whole { alias } => {
                if !b.charge(export_size.saturating_add(1), import.span) {
                    return sc;
                }
                let Some(name) = alias.as_ref().or(import.path.segments.last()) else {
                    continue;
                };
                if !whole_targets.insert(t) {
                    let m = b.module_name(t).to_string();
                    b.error(
                        codes::DUPLICATE_BINDING,
                        format!("module `{m}` is already imported as a whole module here"),
                        import.span,
                    );
                    continue;
                }
                if sc.aliases.contains_key(&name.name) || sc.strong_any(&name.name).is_some() {
                    b.error(
                        codes::DUPLICATE_BINDING,
                        format!("`{}` is already bound in this module", name.name),
                        name.span,
                    );
                    continue;
                }
                sc.aliases.insert(name.name.clone(), (t, name.span));
            }
            ImportKind::Selective(items) => {
                for it in items {
                    if !b.charge(1, it.name.span) {
                        return sc;
                    }
                    let bound = it.alias.as_ref().unwrap_or(&it.name);
                    let found: Vec<(Ns, DeclRef)> = [Ns::Type, Ns::Value]
                        .into_iter()
                        .filter_map(|ns| target.ns(ns).exports.get(&it.name.name).map(|d| (ns, *d)))
                        .collect();
                    if found.is_empty() {
                        let private = b.units[t]
                            .program
                            .items
                            .iter()
                            .any(|i| item_name(i).name == it.name.name);
                        let m = b.module_name(t).to_string();
                        if private {
                            b.error(
                                codes::PRIVATE_DECL,
                                format!("`{}` is private to module `{m}`", it.name.name),
                                it.name.span,
                            );
                        } else {
                            b.error(
                                codes::UNKNOWN_EXPORT,
                                format!("module `{m}` has no public item `{}`", it.name.name),
                                it.name.span,
                            );
                        }
                        continue;
                    }
                    if sc.aliases.contains_key(&bound.name) {
                        b.error(
                            codes::DUPLICATE_BINDING,
                            format!(
                                "`{}` is already bound in this module as a module alias",
                                bound.name
                            ),
                            bound.span,
                        );
                        continue;
                    }
                    for (ns, d) in found {
                        if !b.charge(1, bound.span) {
                            return sc;
                        }
                        let nss = sc.ns_mut(ns);
                        if nss.strong.contains_key(&bound.name) {
                            b.error(
                                codes::DUPLICATE_BINDING,
                                format!("`{}` is already bound in this module", bound.name),
                                bound.span,
                            );
                            continue;
                        }
                        nss.strong.insert(bound.name.clone(), (d, bound.span));
                        if import.reexport {
                            nss.exports.insert(bound.name.clone(), d);
                        }
                    }
                }
            }
            ImportKind::Wildcard { star } => {
                if !b.charge(export_size.saturating_add(1), *star) {
                    return sc;
                }
                if !wildcard_targets.insert(t) {
                    let m = b.module_name(t).to_string();
                    b.error(
                        codes::DUPLICATE_BINDING,
                        format!("module `{m}` is already imported by wildcard"),
                        import.span,
                    );
                    continue;
                }
                for (ns, slot) in [(Ns::Type, 0usize), (Ns::Value, 1usize)] {
                    for (name, d) in &target.ns(ns).exports {
                        weak[slot]
                            .entry(name.clone())
                            .or_default()
                            .push((*d, import.span));
                    }
                }
            }
        }
    }
    // Own declarations: strong, exported when `pub`. Duplicates among them are reported by the declaration passes
    // (as in a single module); here a clash with an imported strong name or an alias is E0046 / E0048.
    for (i, item) in unit.program.items.iter().enumerate() {
        let name = item_name(item);
        // Own declarations are not charged: their number is bounded by the parsed source, and a program without imports
        // must not pay binding work at all (single-file behavior is unchanged).
        if sc.aliases.contains_key(&name.name) {
            b.error(
                codes::ALIAS_SHADOWED,
                format!(
                    "`{}` is a module alias in this module and cannot be redeclared",
                    name.name
                ),
                name.span,
            );
            continue;
        }
        let ns = item_ns(item);
        let nss = sc.ns_mut(ns);
        match nss.strong.get(&name.name) {
            Some((d, _)) if d.unit as usize != u => {
                b.error(
                    codes::DUPLICATE_BINDING,
                    format!("`{}` is already imported into this module", name.name),
                    name.span,
                );
            }
            Some(_) => {} // a duplicate local declaration: reported by the declaration passes
            None => {
                nss.strong.insert(name.name.clone(), (own(i), name.span));
            }
        }
        if item_public(item) {
            nss.exports.entry(name.name.clone()).or_insert(own(i));
        }
    }
    // Weak names: deduplicated by identity; hidden by a strong name or an alias (E0051 once per name); ambiguous with
    // another identity or with the prelude (E0047 at use).
    for (ns, slot, prelude) in [
        (Ns::Type, 0usize, &PRELUDE_TYPES[..]),
        (Ns::Value, 1usize, &PRELUDE_VALUES[..]),
    ] {
        for (name, cands) in std::mem::take(&mut weak[slot]) {
            if !b.charge(cands.len() as u64, cands[0].1) {
                return sc;
            }
            let mut ids: Vec<DeclRef> = cands.iter().map(|(d, _)| *d).collect();
            ids.sort();
            ids.dedup();
            let hider = sc.ns(ns).strong.get(&name).map(|(d, _)| *d);
            let alias = sc.aliases.contains_key(&name);
            if hider.is_some() || alias {
                let hidden: Vec<&DeclRef> = ids.iter().filter(|d| Some(**d) != hider).collect();
                if let Some(first) = hidden.first() {
                    let from = b.module_name(first.unit as usize).to_string();
                    let by = if alias {
                        "a module alias"
                    } else {
                        "a strong name"
                    };
                    let site = cands
                        .iter()
                        .find(|(d, _)| d == *first)
                        .map_or(cands[0].1, |(_, s)| *s);
                    b.diags.push(Diagnostic::warning(
                        Category::Semantic,
                        codes::WILDCARD_HIDDEN,
                        format!("wildcard-imported `{name}` from `{from}` is hidden by {by} of this module"),
                        site,
                    ));
                }
                continue;
            }
            let nss = sc.ns_mut(ns);
            if prelude.contains(&name.as_str()) {
                let mut c: Vec<Candidate> = ids.into_iter().map(Candidate::Decl).collect();
                c.push(Candidate::Prelude);
                nss.ambiguous.insert(name, c);
            } else if ids.len() == 1 {
                nss.weak.insert(name, ids[0]);
            } else {
                nss.ambiguous
                    .insert(name, ids.into_iter().map(Candidate::Decl).collect());
            }
        }
    }
    sc
}

/// At most this many candidates are listed by an ambiguity diagnostic; the rest are counted.
pub const MD_CANDIDATES: usize = 8;
