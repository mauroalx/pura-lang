//! The resolver input (the compiler's side of the package-resolution boundary) and its validation.
//!
//! The input is a list of records; validation runs over the list and detects every duplicate **before** anything is
//! inserted into a map, so a duplicate can never silently overwrite an earlier record.

use std::collections::BTreeMap;

use crate::ids::{is_valid_disambiguator, is_valid_segment, PackageId};
use crate::limits::ResolutionLimits;
use crate::source::{EntrySource, PackageSource};

/// The entry file.
pub struct EntryInput {
    /// How the user spelled the entry file (used verbatim in diagnostics).
    pub display: String,
    /// The entry file's directory relative to the application root, one component per element (empty when the entry
    /// is at the root). Components need not be valid segments; relative imports from the entry need them to be.
    pub dir: Vec<String>,
    /// The entry file name without the `.pr` extension. Any name is accepted for the entry itself.
    pub stem: String,
    pub source: Box<dyn EntrySource>,
}

/// One package: its identity, how its root is displayed, and its single source capability.
pub struct PackageRecord {
    pub id: PackageId,
    /// The user-supplied spelling of the package root, used to build display names (`root/a/b.pr`).
    pub display_root: String,
    pub source: Box<dyn PackageSource>,
}

/// An importer-local alias: inside `importer`, `@alias` refers to `target`.
#[derive(Clone, Debug)]
pub struct AliasRecord {
    pub importer: PackageId,
    pub alias: String,
    pub target: PackageId,
}

/// Everything module resolution needs, supplied by the driver (the CLI today, a package manager later).
pub struct ResolvedProgramInput {
    pub entry: EntryInput,
    /// Every package, the application included, each exactly once.
    pub packages: Vec<PackageRecord>,
    pub aliases: Vec<AliasRecord>,
}

/// A rejected resolver input, with a stable description of the first problem found for each record.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct InputError(pub String);

/// A package registered in a validated input.
pub struct RegisteredPackage {
    pub display_root: String,
    pub source: Box<dyn PackageSource>,
}

/// A validated input: one registered package per identity, alias maps per importer, and the entry's logical location.
pub struct ValidatedInput {
    pub entry: EntryInput,
    /// The entry's logical directory, when every component is a valid segment.
    pub entry_dir: Option<Vec<String>>,
    /// The logical path the entry file occupies (its directory plus its stem), when that is a valid logical path. An
    /// import of exactly this path in the application is an import of the entry, which is rejected.
    pub entry_location: Option<Vec<String>>,
    pub packages: BTreeMap<PackageId, RegisteredPackage>,
    pub aliases: BTreeMap<PackageId, BTreeMap<String, PackageId>>,
}

fn describe(id: &PackageId) -> String {
    match id {
        PackageId::Application => "the application".to_string(),
        PackageId::Library { .. } => format!("library `{}`", id.canonical()),
    }
}

impl ResolvedProgramInput {
    /// Validates the input before any source is read. The record counts are checked against the limits first, so an
    /// oversized input costs no per-record work. Every problem found is returned, in input order.
    pub fn validate(self, limits: &ResolutionLimits) -> Result<ValidatedInput, Vec<InputError>> {
        let mut errors = Vec::new();
        if u64::try_from(self.packages.len()).map_or(true, |n| n > limits.max_packages) {
            return Err(vec![InputError(format!(
                "{} packages exceed the limit of {}",
                self.packages.len(),
                limits.max_packages
            ))]);
        }
        if u64::try_from(self.aliases.len()).map_or(true, |n| n > limits.max_aliases) {
            return Err(vec![InputError(format!(
                "{} aliases exceed the limit of {}",
                self.aliases.len(),
                limits.max_aliases
            ))]);
        }
        let mut packages: BTreeMap<PackageId, RegisteredPackage> = BTreeMap::new();
        for record in self.packages {
            if let PackageId::Library {
                name,
                disambiguator,
            } = &record.id
            {
                if !is_valid_segment(name) || name == "std" {
                    errors.push(InputError(format!(
                        "invalid library name `{name}` (lowercase ASCII letters, digits and `_`, starting with a letter; `std` is reserved)"
                    )));
                    continue;
                }
                if !is_valid_disambiguator(disambiguator) {
                    errors.push(InputError(format!(
                        "invalid disambiguator for library `{name}`"
                    )));
                    continue;
                }
            }
            match packages.entry(record.id) {
                std::collections::btree_map::Entry::Occupied(o) => errors.push(InputError(
                    format!("{} is supplied more than once", describe(o.key())),
                )),
                std::collections::btree_map::Entry::Vacant(v) => {
                    v.insert(RegisteredPackage {
                        display_root: record.display_root,
                        source: record.source,
                    });
                }
            }
        }
        if !packages.contains_key(&PackageId::Application) {
            errors.push(InputError("the application package is missing".to_string()));
        }
        let mut aliases: BTreeMap<PackageId, BTreeMap<String, PackageId>> = BTreeMap::new();
        for a in self.aliases {
            if a.importer != PackageId::Application {
                errors.push(InputError(format!(
                    "alias `{}` for {}: only the application may have aliases",
                    a.alias,
                    describe(&a.importer)
                )));
                continue;
            }
            if !is_valid_segment(&a.alias) || a.alias == "std" {
                errors.push(InputError(format!(
                    "invalid alias `{}` (lowercase ASCII letters, digits and `_`, starting with a letter; `std` is reserved)",
                    a.alias
                )));
                continue;
            }
            if a.target == PackageId::Application || !packages.contains_key(&a.target) {
                errors.push(InputError(format!(
                    "alias `{}` must name a supplied library",
                    a.alias
                )));
                continue;
            }
            match aliases.entry(a.importer).or_default().entry(a.alias) {
                std::collections::btree_map::Entry::Occupied(o) => errors.push(InputError(
                    format!("alias `{}` is supplied more than once", o.key()),
                )),
                std::collections::btree_map::Entry::Vacant(v) => {
                    v.insert(a.target);
                }
            }
        }
        if !errors.is_empty() {
            return Err(errors);
        }
        let entry_dir = self
            .entry
            .dir
            .iter()
            .all(|c| is_valid_segment(c))
            .then(|| self.entry.dir.clone());
        let entry_location = match &entry_dir {
            Some(d) if is_valid_segment(&self.entry.stem) => {
                let mut p = d.clone();
                p.push(self.entry.stem.clone());
                Some(p)
            }
            _ => None,
        };
        Ok(ValidatedInput {
            entry: self.entry,
            entry_dir,
            entry_location,
            packages,
            aliases,
        })
    }
}
