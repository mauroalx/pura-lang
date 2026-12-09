//! Normalization of a written module path into a canonical [`ModuleId`]. Purely logical: no source is accessed, so every
//! rejection here (invalid segment, unknown alias, root escape, entry import, oversized path) happens before any read.

use pura_ast::{ModulePath, PathRoot};

use crate::ids::{is_valid_segment, ModuleId, PackageId};
use crate::input::ValidatedInput;
use crate::limits::{Budget, Dimension};

/// Why a module path does not denote an importable module.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum PathError {
    /// `module:M0002`: a segment or alias is not a valid logical name.
    InvalidSegment(String),
    /// `module:M0003`: `@std` modules are not available yet.
    StdUnavailable,
    /// `module:M0004`: the importer has no such alias.
    UnknownAlias(String),
    /// `module:M0011`: a relative path climbs above its package root.
    EscapesRoot,
    /// `module:M0012`: the path denotes the entry module, which cannot be imported.
    ImportsEntry,
    /// `module:M0013`: a relative import from an entry file whose directory is not a valid logical path.
    EntryDirectoryNotLogical,
    /// `module:M0008`: a budget ran out (path segments, or resolution work).
    Limit(Dimension),
}

/// The logical directory of `importer`: its path without the last segment, or the entry's validated directory.
fn logical_dir(importer: &ModuleId, input: &ValidatedInput) -> Option<Vec<String>> {
    match importer {
        ModuleId::Entry => input.entry_dir.clone(),
        ModuleId::Path { path, .. } => Some(path[..path.len().saturating_sub(1)].to_vec()),
    }
}

/// Normalizes `path`, written in module `importer`, into the canonical identity of the module it denotes. Charges the
/// resolution work (one unit per dot and per segment, plus one) before doing it.
pub fn normalize(
    input: &ValidatedInput,
    importer: &ModuleId,
    path: &ModulePath,
    budget: &mut Budget,
) -> Result<ModuleId, PathError> {
    let dots = match &path.root {
        PathRoot::Relative { dots } => u64::from(*dots),
        _ => 0,
    };
    let units = u64::try_from(path.segments.len())
        .unwrap_or(u64::MAX)
        .saturating_add(dots)
        .saturating_add(1);
    budget.charge_work(units).map_err(PathError::Limit)?;
    budget
        .check_path_segments(path.segments.len())
        .map_err(PathError::Limit)?;
    let mut segments = Vec::with_capacity(path.segments.len());
    for s in &path.segments {
        if !is_valid_segment(&s.name) {
            return Err(PathError::InvalidSegment(s.name.to_string()));
        }
        segments.push(s.name.to_string());
    }
    let importer_package = importer.package();
    let (package, full) = match &path.root {
        PathRoot::Absolute => (importer_package.clone(), segments),
        PathRoot::Alias(alias) => {
            if alias.name == "std" {
                return Err(PathError::StdUnavailable);
            }
            if !is_valid_segment(&alias.name) {
                return Err(PathError::InvalidSegment(alias.name.to_string()));
            }
            let target = input
                .aliases
                .get(&importer_package)
                .and_then(|m| m.get(alias.name.as_str()))
                .ok_or_else(|| PathError::UnknownAlias(alias.name.to_string()))?;
            (target.clone(), segments)
        }
        PathRoot::Relative { dots } => {
            let dir = logical_dir(importer, input).ok_or(PathError::EntryDirectoryNotLogical)?;
            let up = (*dots as usize).saturating_sub(1);
            if up > dir.len() {
                return Err(PathError::EscapesRoot);
            }
            let mut full = dir[..dir.len() - up].to_vec();
            // The normalized path is bounded too: composing a long directory with a long relative tail is rejected
            // before it is built.
            budget
                .check_path_segments(full.len().saturating_add(segments.len()))
                .map_err(PathError::Limit)?;
            full.extend(segments);
            (importer_package.clone(), full)
        }
    };
    if package == PackageId::Application && input.entry_location.as_deref() == Some(&full[..]) {
        return Err(PathError::ImportsEntry);
    }
    Ok(ModuleId::Path {
        package,
        path: full,
    })
}
