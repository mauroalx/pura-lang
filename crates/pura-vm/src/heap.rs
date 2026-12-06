//! Internal heap-object memory foundation (A1.0-F04).
//!
//! This is the **internal runtime representation** that future composite runtime values (records,
//! enums, collections — A1.1+) will be built from. It is **not** a public language feature, carries
//! **no** language-level weak-reference API, and is **not** a cycle collector. It establishes the
//! three memory foundations the Alpha contract requires now (RFC-0004 §Alpha subset):
//!
//! 1. **Local reference counting** via [`Rc`] (single-threaded M0/A1.0 — not [`std::sync::Arc`]),
//!    reusing the standard library (Reuse First, ADR-0019).
//! 2. **Internal weak references** ([`WeakObj`]) with **identity-based eligibility**: a weak reference
//!    targets an identity-bearing heap object ([`Obj`]), never a value primitive. Upgrade yields the
//!    object while at least one strong reference is alive, and expires (`None`) once the last strong
//!    reference is dropped.
//! 3. **Deep-graph cascade-safe destruction**: releasing the last strong reference to an object graph
//!    dismantles the owned subgraph **iteratively**, so a deep owned chain does not recurse on the
//!    native stack (which would overflow). Destruction latency is **not** bounded (cascading releases
//!    still happen); this is the documented Alpha contract, not a guarantee.
//!
//! **Not** provided (by design, out of A1.0 scope): reclamation of strong reference **cycles** (a cycle
//! is not freed by reference counting alone — a cycle policy / optional collector is re-evaluated at
//! Alpha homologation and before the reactive Beta), bounded reclamation latency, and any public API.
//!
//! **Integration obligation for later graph-producing features.** When composite types land, the
//! runtime [`Value`](crate::value::Value) gains an object variant backed by [`Obj`]; a record/enum is
//! an `Obj` whose `fields` hold its scalar data and whose `children` hold its strong references to
//! other objects; a weak field holds a [`WeakObj`]. The verifier/VM boundary already governs
//! how such values are produced; this module governs how they are reference-counted and destroyed.

use std::cell::RefCell;
use std::rc::{Rc, Weak};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::value::Value;

/// Process-local source of unique [`ObjId`] stamps. Fail-closed (checked increment): it never wraps to
/// a live id. Exhaustion needs 2^64 object creations and is physically unreachable.
static NEXT_OBJ_ID: AtomicU64 = AtomicU64::new(1);

fn alloc_obj_id() -> Option<ObjId> {
    NEXT_OBJ_ID
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |x| x.checked_add(1))
        .ok()
        .map(ObjId)
}

/// Identity of a heap object. Two objects are distinct even with identical contents — identity is the
/// allocated stamp, never structural equality. Identity is what makes an object **weak-eligible**.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ObjId(u64);

/// The reference-counted payload of a heap object: its scalar `fields` (leaf [`Value`]s) and its
/// `children` (strong owned references to other objects — the owned subgraph).
#[derive(Debug)]
struct ObjInner {
    id: ObjId,
    fields: RefCell<Vec<Value>>,
    children: RefCell<Vec<Obj>>,
}

/// Moves every heap object reachable from `fields` onto `stack` — a composite record/enum value, and a closure
/// instance (a function value with an environment), both nest their objects through `fields`, not `children` —
/// replacing each value with `Unit` so the subsequent field drop finds nothing to recurse into. Keeps the
/// destruction of composites and closures **iterative**, including chains of closures that capture closures.
fn drain_composite_fields(fields: &mut [Value], stack: &mut Vec<Obj>) {
    for v in fields.iter_mut() {
        let owns_obj = match v {
            Value::Composite(_) | Value::Cell(_) => true,
            Value::Func(f) => f.env.is_some(),
            _ => false,
        };
        if owns_obj {
            match std::mem::replace(v, Value::Unit) {
                Value::Composite(c) => stack.push(c.obj),
                Value::Func(f) => stack.extend(f.env),
                Value::Cell(o) => stack.push(o),
                _ => {}
            }
        }
    }
}

impl Drop for ObjInner {
    fn drop(&mut self) {
        // Cascade-safe destruction: dismantle the owned subgraph with an explicit work stack instead
        // of letting `Rc`'s recursive drop walk a deep chain on the native stack (which overflows).
        // We take exclusive ownership of each object that we hold the last reference to, move ITS
        // children AND its composite field objects onto the stack, and then drop it with emptied child
        // and field lists — so each nested `Drop` finds nothing to recurse into. Objects still shared
        // with another owner are simply released (their subgraph is not ours to dismantle).
        let mut stack: Vec<Obj> = self.children.borrow_mut().drain(..).collect();
        drain_composite_fields(&mut self.fields.borrow_mut(), &mut stack);
        while let Some(obj) = stack.pop() {
            if let Ok(inner) = Rc::try_unwrap(obj.0) {
                let mut next: Vec<Obj> = inner.children.borrow_mut().drain(..).collect();
                drain_composite_fields(&mut inner.fields.borrow_mut(), &mut next);
                stack.extend(next);
                drop(inner); // child + field lists already drained → its Drop recurses into nothing
            }
            // else: another owner remains; releasing this handle only decrements the count.
        }
    }
}

/// A strong, reference-counted handle to a heap object. Cloning shares the object (a reference-count
/// bump), never a deep copy — the Move/assignment semantics of a reference value.
#[derive(Clone, Debug)]
pub struct Obj(Rc<ObjInner>);

/// A weak (non-owning) reference to a heap object. Does not keep the object alive; [`WeakObj::upgrade`]
/// returns the object only while a strong reference still exists. Weak references target identity-
/// bearing objects only (there is no weak reference to a value primitive).
#[derive(Clone, Debug)]
pub struct WeakObj(Weak<ObjInner>);

impl Obj {
    /// Creates a heap object with the given scalar fields and no children.
    ///
    /// # Panics
    /// Only if the process-wide object-id space (`u64`) is exhausted — physically unreachable
    /// (2^64 objects). Use [`Obj::try_new`] for the non-panicking, fail-closed form.
    #[must_use]
    pub fn new(fields: Vec<Value>) -> Obj {
        Self::try_new(fields).expect("object id space exhausted (2^64 objects)")
    }

    /// Creates a heap object, or `None` if the object-id space is exhausted (fail-closed).
    #[must_use]
    pub fn try_new(fields: Vec<Value>) -> Option<Obj> {
        Some(Obj(Rc::new(ObjInner {
            id: alloc_obj_id()?,
            fields: RefCell::new(fields),
            children: RefCell::new(Vec::new()),
        })))
    }

    /// This object's identity.
    #[must_use]
    pub fn id(&self) -> ObjId {
        self.0.id
    }

    /// Adds a strong owned reference to `child` (an edge in the owned subgraph).
    pub fn push_child(&self, child: Obj) {
        self.0.children.borrow_mut().push(child);
    }

    /// The number of strong children currently owned.
    #[must_use]
    pub fn child_count(&self) -> usize {
        self.0.children.borrow().len()
    }

    /// The number of scalar fields.
    #[must_use]
    pub fn field_count(&self) -> usize {
        self.0.fields.borrow().len()
    }

    /// Reads a scalar field by index (a clone — an `Rc` bump for a string, a copy for a scalar).
    #[must_use]
    pub fn field(&self, i: usize) -> Option<Value> {
        self.0.fields.borrow().get(i).cloned()
    }

    /// Borrows the full field vector read-only — used for **structural** value comparison of composite
    /// values (never pointer identity). Panics only on a re-entrant mutable borrow, which the VM's
    /// single-threaded, non-re-entrant field access never creates.
    #[must_use]
    pub fn fields_ref(&self) -> std::cell::Ref<'_, Vec<Value>> {
        self.0.fields.borrow()
    }

    /// Replaces field `i` with `value`, returning the previous value. Used by the COW `SetField` path
    /// **after** the object has been made uniquely owned; returns `None` if `i` is out of range.
    pub fn set_field(&self, i: usize, value: Value) -> Option<Value> {
        let mut fields = self.0.fields.borrow_mut();
        if i < fields.len() {
            Some(std::mem::replace(&mut fields[i], value))
        } else {
            None
        }
    }

    /// The number of live strong references to this object (including `self`).
    #[must_use]
    pub fn strong_count(&self) -> usize {
        Rc::strong_count(&self.0)
    }

    /// Produces a weak reference to this (identity-bearing) object.
    #[must_use]
    pub fn downgrade(&self) -> WeakObj {
        WeakObj(Rc::downgrade(&self.0))
    }
}

impl PartialEq for Obj {
    /// Identity equality: two handles are equal iff they refer to the same object.
    fn eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}
impl Eq for Obj {}

impl WeakObj {
    /// Upgrades to a strong handle while the object is still alive; `None` after the last strong
    /// reference has been dropped (weak expiration).
    #[must_use]
    pub fn upgrade(&self) -> Option<Obj> {
        self.0.upgrade().map(Obj)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn objects_have_distinct_identity() {
        let a = Obj::new(vec![Value::Int(1)]);
        let b = Obj::new(vec![Value::Int(1)]);
        assert_ne!(a.id(), b.id(), "identity is the stamp, not the contents");
        assert_ne!(
            a, b,
            "distinct objects are not equal even with equal fields"
        );
        assert_eq!(a, a.clone(), "a clone is the same object (shared Rc)");
    }

    #[test]
    fn strong_clone_shares_and_fields_are_readable() {
        let o = Obj::new(vec![Value::Int(7), Value::Bool(true)]);
        assert_eq!(o.strong_count(), 1);
        let o2 = o.clone();
        assert_eq!(
            o.strong_count(),
            2,
            "clone bumps the reference count, no deep copy"
        );
        assert_eq!(o.field(0), Some(Value::Int(7)));
        assert_eq!(o.field(1), Some(Value::Bool(true)));
        assert_eq!(o.field(2), None);
        drop(o2);
        assert_eq!(o.strong_count(), 1, "drop releases the reference");
    }

    #[test]
    fn weak_upgrades_while_alive_and_expires_after_last_strong_drop() {
        let strong = Obj::new(vec![Value::Int(1)]);
        let id = strong.id();
        let weak = strong.downgrade();
        // Upgrade succeeds while a strong reference exists, and preserves identity.
        let upgraded = weak.upgrade().expect("alive");
        assert_eq!(upgraded.id(), id);
        assert_eq!(upgraded, strong);
        drop(upgraded);
        // Dropping the last strong reference expires the weak reference.
        drop(strong);
        assert!(
            weak.upgrade().is_none(),
            "weak expires after the last strong drop"
        );
    }

    #[test]
    fn weak_does_not_keep_the_object_alive() {
        let weak = {
            let o = Obj::new(vec![Value::Unit]);
            o.downgrade()
        };
        assert!(
            weak.upgrade().is_none(),
            "a weak reference alone does not retain the object"
        );
    }

    #[test]
    fn deep_owned_chain_is_destroyed_without_native_stack_overflow() {
        // A chain root -> c1 -> c2 -> ... of ONE MILLION owned objects. The default recursive `Rc`
        // drop would recurse a million frames deep and overflow the native stack; the iterative
        // teardown must release the whole chain without recursion. Reaching the assertion at all is
        // the evidence (a stack overflow would abort the process).
        const DEPTH: usize = 1_000_000;
        let root = Obj::new(vec![Value::Int(0)]);
        let mut cur = root.clone();
        for _ in 0..DEPTH {
            let next = Obj::new(vec![Value::Int(0)]);
            cur.push_child(next.clone());
            cur = next; // the previous `cur` handle is dropped here; each node ends with one owner
        }
        drop(cur); // release the tail handle; now every node is owned only by its parent's edge
        assert_eq!(root.child_count(), 1);
        drop(root); // dismantles the million-deep chain iteratively — must not overflow
    }

    #[test]
    fn deep_nested_composite_graph_drops_without_overflow() {
        // Records/enums nest through `fields` (as `Value::Composite`), NOT `children`. A deep chain
        // built that way must also tear down iteratively (destruction must complete). Without the
        // field-aware iterative drop this recurses once per level and overflows the native stack.
        use crate::value::Composite;
        const DEPTH: usize = 1_000_000;
        let mut obj = Obj::new(vec![Value::Int(0)]);
        for _ in 0..DEPTH {
            obj = Obj::new(vec![Value::Composite(Composite {
                type_idx: 0,
                variant: 0,
                obj,
            })]);
        }
        drop(obj); // dismantles the million-deep composite chain iteratively — must not overflow
    }

    #[test]
    fn wide_composite_graph_drops_iteratively() {
        // A *wide* graph (one root with many composite fields) must also tear down without recursion:
        // depth-only handling is insufficient. The work stack grows on the heap, not the native
        // stack. Reaching the end is the evidence.
        use crate::value::Composite;
        const WIDTH: usize = 200_000;
        let mut fields = Vec::with_capacity(WIDTH);
        for i in 0..WIDTH {
            fields.push(Value::Composite(Composite {
                type_idx: 0,
                variant: 0,
                obj: Obj::new(vec![Value::Int(i as i64)]),
            }));
        }
        let root = Obj::new(fields);
        drop(root); // dismantles all WIDTH composite children iteratively
    }

    #[test]
    fn shared_nested_composite_is_not_dismantled_while_another_owner_remains() {
        // Two records share the same nested composite via a field. Dropping one owner must only release
        // the shared object (count-- ), not tear it down; the other owner still reads it.
        use crate::value::Composite;
        let shared = Obj::new(vec![Value::Int(42)]);
        assert_eq!(shared.strong_count(), 1);
        let a = Obj::new(vec![Value::Composite(Composite {
            type_idx: 0,
            variant: 0,
            obj: shared.clone(),
        })]);
        let b = Obj::new(vec![Value::Composite(Composite {
            type_idx: 0,
            variant: 0,
            obj: shared.clone(),
        })]);
        assert_eq!(shared.strong_count(), 3); // `shared` + a.field + b.field
        drop(a);
        assert_eq!(
            shared.strong_count(),
            2,
            "dropping one owner only releases its reference"
        );
        assert_eq!(shared.field(0), Some(Value::Int(42)), "b's view is intact");
        drop(b);
        assert_eq!(shared.strong_count(), 1);
    }

    #[test]
    fn shared_child_is_not_dismantled_while_another_owner_remains() {
        // A child owned by two parents is only released, not torn down, when one parent drops.
        let shared = Obj::new(vec![Value::Int(42)]);
        let parent_a = Obj::new(vec![]);
        let parent_b = Obj::new(vec![]);
        parent_a.push_child(shared.clone());
        parent_b.push_child(shared.clone());
        let weak = shared.downgrade();
        drop(shared); // held now only by the two parents' edges
        assert!(weak.upgrade().is_some(), "still alive via its parents");
        drop(parent_a);
        assert!(weak.upgrade().is_some(), "one parent remains → still alive");
        drop(parent_b);
        assert!(weak.upgrade().is_none(), "last owner gone → released");
    }

    #[test]
    fn wide_graph_with_many_children_is_destroyed() {
        // A root owning a large fan-out of children (plus each child a small chain) is dismantled.
        let root = Obj::new(vec![]);
        for _ in 0..10_000 {
            let child = Obj::new(vec![Value::Int(1)]);
            let grandchild = Obj::new(vec![Value::Int(2)]);
            child.push_child(grandchild);
            root.push_child(child);
        }
        assert_eq!(root.child_count(), 10_000);
        drop(root); // must release all 20_000 objects without overflow
    }
}
