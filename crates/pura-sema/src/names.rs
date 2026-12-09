//! Name tables of one module view (A4).
//!
//! A [`NameMap`] maps a module's names to what they denote. It replaces a map keyed by owned strings, with two
//! differences that keep name binding from amplifying long names:
//!
//! - keys are interned [`Name`]s, shared with the module scopes, so binding an imported name stores a pointer, never
//!   a copy of its text;
//! - a qualified name `m.x` is never stored per importer. The module alias `m` is bound to the table of the target
//!   module's exports of this kind, built once per target and shared by every importer, and a lookup of `m.x` finds
//!   `x` there.
//!
//! Lookups take the text written at the use site; nothing is allocated to look a name up.

use std::collections::HashMap;
use std::ops::Index;
use std::rc::Rc;

use crate::modules::Name;

/// Names of one kind in one module view: the module's own and imported names, and the module aliases through which
/// qualified names `alias.member` are found.
pub(crate) struct NameMap<V> {
    own: HashMap<Name, V>,
    qualified: HashMap<Name, Rc<HashMap<Name, V>>>,
}

impl<V> Default for NameMap<V> {
    fn default() -> Self {
        NameMap {
            own: HashMap::new(),
            qualified: HashMap::new(),
        }
    }
}

impl<V> NameMap<V> {
    /// What `name` denotes: an own or imported name, or a qualified name `alias.member` through a bound alias.
    pub fn get<Q: AsRef<str> + ?Sized>(&self, name: &Q) -> Option<&V> {
        let name = name.as_ref();
        if let Some(v) = self.own.get(name) {
            return Some(v);
        }
        let (alias, member) = name.split_once('.')?;
        self.qualified.get(alias)?.get(member)
    }

    pub fn contains_key<Q: AsRef<str> + ?Sized>(&self, name: &Q) -> bool {
        self.get(name).is_some()
    }

    /// Binds `name` (an own or imported name), replacing a previous binding.
    pub fn insert(&mut self, name: impl Into<Name>, value: V) -> Option<V> {
        self.own.insert(name.into(), value)
    }

    /// Binds `name` unless it is already bound; the first binding is kept.
    pub fn or_insert(&mut self, name: impl Into<Name>, value: V) {
        self.own.entry(name.into()).or_insert(value);
    }

    /// Binds the module alias `alias` to a target module's export table of this kind.
    pub fn bind_alias(&mut self, alias: Name, exports: Rc<HashMap<Name, V>>) {
        self.qualified.entry(alias).or_insert(exports);
    }
}

impl<V, Q: AsRef<str> + ?Sized> Index<&Q> for NameMap<V> {
    type Output = V;

    fn index(&self, name: &Q) -> &V {
        self.get(name).expect("the name is bound")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn qualified_names_resolve_through_a_shared_table_without_being_stored() {
        let mut exports: HashMap<Name, u32> = HashMap::new();
        exports.insert(Rc::from("f"), 7);
        let shared = Rc::new(exports);
        let mut a: NameMap<u32> = NameMap::default();
        let mut b: NameMap<u32> = NameMap::default();
        a.bind_alias(Rc::from("m"), Rc::clone(&shared));
        b.bind_alias(Rc::from("other"), Rc::clone(&shared));
        assert_eq!(a.get("m.f"), Some(&7));
        assert_eq!(b.get("other.f"), Some(&7));
        assert_eq!(a.get("other.f"), None);
        assert_eq!(a.get("m.g"), None);
        assert_eq!(a.get("m"), None);
        assert_eq!(a.get("f"), None);
        // One table, three owners (the test's handle and two views): nothing was copied.
        assert_eq!(Rc::strong_count(&shared), 3);
    }

    #[test]
    fn own_names_take_precedence_and_the_first_binding_is_kept() {
        let mut m: NameMap<u32> = NameMap::default();
        m.or_insert("x", 1);
        m.or_insert("x", 2);
        assert_eq!(m["x"], 1);
        assert_eq!(m.insert("x", 3), Some(1));
        assert_eq!(m.get(&"x".to_string()), Some(&3));
        assert!(!m.contains_key("y"));
    }
}
