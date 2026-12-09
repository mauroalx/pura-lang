//! Targets without a provider: the crate builds, and acquisition fails closed. No value of these types can exist,
//! because [`Sources::acquire`] never succeeds.

use std::convert::Infallible;
use std::path::Path;

use crate::{AcquireError, SourceError};

pub(crate) struct Sources(Infallible);
#[derive(Clone)]
pub(crate) struct Root(Infallible);
pub(crate) struct Package(Infallible);
pub(crate) struct Entry(Infallible);

impl Sources {
    pub(crate) fn acquire() -> Result<Self, AcquireError> {
        Err(AcquireError::FacilityUnavailable(
            "no safe source provider exists for this platform".to_string(),
        ))
    }
    pub(crate) fn root(&self, _path: &Path) -> Result<Root, AcquireError> {
        match self.0 {}
    }
    pub(crate) fn package(&self, _root: &Root) -> Package {
        match self.0 {}
    }
    pub(crate) fn entry(&self, _root: &Root, _relative: &Path) -> Result<Entry, AcquireError> {
        match self.0 {}
    }
    pub(crate) fn retries_used(&self) -> u32 {
        match self.0 {}
    }
}

impl Root {
    pub(crate) fn identity(&self) -> Result<(u64, u64), AcquireError> {
        match self.0 {}
    }
}

impl Package {
    pub(crate) fn read(&self, _path: &[String], _max_bytes: u64) -> Result<Vec<u8>, SourceError> {
        match self.0 {}
    }
}

impl Entry {
    pub(crate) fn read(&self, _max_bytes: u64) -> Result<Vec<u8>, SourceError> {
        match self.0 {}
    }
}

pub(crate) fn not_found_text() -> String {
    std::io::Error::from(std::io::ErrorKind::NotFound).to_string()
}
