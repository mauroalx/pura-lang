//! Package and module identities, logical path segments, and canonical module names.

/// The longest module path segment, alias or library name, in bytes.
pub const MAX_SEGMENT_BYTES: usize = 64;
/// The longest library disambiguator, in bytes.
pub const MAX_DISAMBIGUATOR_BYTES: usize = 128;

/// Names that Windows reserves for devices. A segment equal to one of them could not be stored portably as a file, so
/// it is rejected even on Linux (logical names stay portable).
const RESERVED_DEVICE_NAMES: [&str; 22] = [
    "con", "prn", "aux", "nul", "com1", "com2", "com3", "com4", "com5", "com6", "com7", "com8",
    "com9", "lpt1", "lpt2", "lpt3", "lpt4", "lpt5", "lpt6", "lpt7", "lpt8", "lpt9",
];

/// Whether `s` is a valid module path segment, alias or library name: `[a-z][a-z0-9_]*`, at most
/// [`MAX_SEGMENT_BYTES`] bytes, and not a reserved device name.
#[must_use]
pub fn is_valid_segment(s: &str) -> bool {
    let bytes = s.as_bytes();
    !bytes.is_empty()
        && bytes.len() <= MAX_SEGMENT_BYTES
        && bytes[0].is_ascii_lowercase()
        && bytes
            .iter()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || *b == b'_')
        && !RESERVED_DEVICE_NAMES.contains(&s)
}

/// Whether `s` is a valid library disambiguator: `[A-Za-z0-9._+-]*`, at most [`MAX_DISAMBIGUATOR_BYTES`] bytes (it may
/// be empty).
#[must_use]
pub fn is_valid_disambiguator(s: &str) -> bool {
    s.len() <= MAX_DISAMBIGUATOR_BYTES
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'+' | b'-'))
}

/// The identity of a package. `Application` is a kind of its own, so no library can ever be equal to it, whatever the
/// library is called.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum PackageId {
    /// The program's own package.
    Application,
    /// A library package: a name plus a resolver-supplied disambiguator (empty for local libraries).
    Library { name: String, disambiguator: String },
}

impl PackageId {
    /// The canonical text of this package, used inside canonical module names: `$app`, `name` or
    /// `name#disambiguator`.
    #[must_use]
    pub fn canonical(&self) -> String {
        match self {
            PackageId::Application => "$app".to_string(),
            PackageId::Library {
                name,
                disambiguator,
            } if disambiguator.is_empty() => name.clone(),
            PackageId::Library {
                name,
                disambiguator,
            } => format!("{name}#{disambiguator}"),
        }
    }
}

/// The identity of a module: the entry module, or a logical path inside a package. A module's identity never contains
/// an alias, an operating-system path, the working directory or a symlink target.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ModuleId {
    /// The entry module. It is not addressable by any import.
    Entry,
    /// A module at `path` (at least one segment) inside `package`.
    Path {
        package: PackageId,
        path: Vec<String>,
    },
}

impl ModuleId {
    /// The canonical module name: `$entry`, `$app:a.b` or `name[#disambiguator]:a.b`. The characters `$`, `:` and `#`
    /// cannot occur in segments, names or disambiguators-as-separated, so distinct modules always get distinct names.
    #[must_use]
    pub fn canonical_name(&self) -> String {
        match self {
            ModuleId::Entry => "$entry".to_string(),
            ModuleId::Path { package, path } => {
                format!("{}:{}", package.canonical(), path.join("."))
            }
        }
    }

    /// The package that contains this module (`Application` for the entry module).
    #[must_use]
    pub fn package(&self) -> PackageId {
        match self {
            ModuleId::Entry => PackageId::Application,
            ModuleId::Path { package, .. } => package.clone(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn segment_rule_at_its_boundaries() {
        for ok in ["a", "geo", "a1", "a_b", "x9_", &"a".repeat(64)] {
            assert!(is_valid_segment(ok), "{ok}");
        }
        for bad in [
            "",
            "A",
            "Geo",
            "1a",
            "_a",
            "a-b",
            "a.b",
            "é",
            &"a".repeat(65),
            "con",
            "nul",
            "com1",
            "lpt9",
        ] {
            assert!(!is_valid_segment(bad), "{bad}");
        }
        // Names close to the device names are fine.
        for ok in ["com0", "com10", "console", "lpt", "nul_"] {
            assert!(is_valid_segment(ok), "{ok}");
        }
    }

    #[test]
    fn disambiguator_rule() {
        assert!(is_valid_disambiguator(""));
        assert!(is_valid_disambiguator("1.2.0-rc.1+build_7"));
        assert!(is_valid_disambiguator(&"x".repeat(128)));
        assert!(!is_valid_disambiguator(&"x".repeat(129)));
        for bad in ["a:b", "a#b", "a/b", "a b", "a$"] {
            assert!(!is_valid_disambiguator(bad), "{bad}");
        }
    }

    #[test]
    fn canonical_names_are_distinct_for_distinct_modules() {
        let app = |p: &[&str]| ModuleId::Path {
            package: PackageId::Application,
            path: p.iter().map(|s| (*s).to_string()).collect(),
        };
        let lib = |n: &str, d: &str, p: &[&str]| ModuleId::Path {
            package: PackageId::Library {
                name: n.into(),
                disambiguator: d.into(),
            },
            path: p.iter().map(|s| (*s).to_string()).collect(),
        };
        let names = [
            ModuleId::Entry.canonical_name(),
            app(&["a", "b"]).canonical_name(),
            app(&["a_b"]).canonical_name(),
            lib("app", "", &["a", "b"]).canonical_name(),
            lib("x", "", &["a"]).canonical_name(),
            lib("x", "1", &["a"]).canonical_name(),
            lib("x", "1.0", &["a"]).canonical_name(),
        ];
        assert_eq!(
            names,
            ["$entry", "$app:a.b", "$app:a_b", "app:a.b", "x:a", "x#1:a", "x#1.0:a"]
        );
        let unique: std::collections::BTreeSet<&String> = names.iter().collect();
        assert_eq!(unique.len(), names.len());
        // A library called `app` is not the application.
        assert_ne!(lib("app", "", &["a"]).package(), PackageId::Application);
    }
}
