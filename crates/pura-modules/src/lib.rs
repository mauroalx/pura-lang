//! Platform-independent module resolution for Pura-Lang (A4).
//!
//! The driver supplies a [`ResolvedProgramInput`]: the entry file, one registered source per package, and
//! importer-local aliases. [`resolve`] validates it, then discovers every module reachable from the entry, reading
//! sources only through the [`PackageSource`] / [`EntrySource`] contract, and builds the import graph: canonical module
//! identities, cycle diagnostics and the canonical compilation order. Every resolution budget is charged before the
//! work it pays for. This crate never touches a filesystem, environment variable or network.

pub mod graph;
pub mod ids;
pub mod input;
pub mod limits;
pub mod resolve;
pub mod source;

pub use graph::{
    resolve, EntryFailure, ModuleGraph, ModuleRef, ModuleUnit, MD_CYCLES, MD_CYCLE_EDGES,
};
pub use ids::{ModuleId, PackageId};
pub use input::{AliasRecord, EntryInput, PackageRecord, ResolvedProgramInput, ValidatedInput};
pub use limits::{Budget, Dimension, ResolutionLimits};
pub use source::{EntrySource, MemoryEntry, MemoryPackage, PackageSource, SourceError};

#[cfg(test)]
mod tests;
