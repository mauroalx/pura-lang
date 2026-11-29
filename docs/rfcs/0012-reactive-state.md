# RFC-0012 — Reactive State, Observability & Data Binding

- **Identifier:** RFC-0012
- **Status:** Draft
- **Related ADRs:** ADR-0018 (hybrid Model C, preliminary); reactivity research
- **Prerequisites:** RFC-0001 (syntax), RFC-0003/0004/0005 (types/memory/objects), RFC-0006 (UI thread),
  RFC-0011 (subscriptions/cleanup)

## Maintainer review (2026-11-27) — ADR-0018 CONFIRMED (hybrid Model C), Draft

**Architecture and namespace**
- **(C)** Preliminary official namespace **`std.reactive`** (RFC-0009). Primitives usable **independently of the
  Desktop SDK**. **Separation:** Compiler (semantic analysis + **lowering**) · Runtime/stdlib (states,
  dependencies, subscriptions, invalidation, scheduling) · Desktop SDK (component/binding/event-loop
  integration). **The reactive core does NOT depend on the SDK** — the SDK **consumes** the contracts. **No
  opcodes** without a benchmark.

**Propagation and consistency**
- **(C)** **Consistency within reactive cycles** — avoid **glitches and the diamond problem**. Evaluate
  invalidation, **topological ordering**, dependency versioning, incremental propagation (algorithm **not**
  fixed without evaluation). **Separate** invalidation × derived-value stabilization × external-effect
  execution. **Do not run effects over inconsistent intermediate derived values.**

**computed / effect / watch**
- **(C)** **`computed` lazy + cache + invalidation**; **free of observable side effects** (static/dynamic
  diagnostic); cache behavior under dynamic deps/errors/cancellation/context; **failure caching** and
  re-evaluation.
- **(C)** **`effect`** = automatic dependency tracking + configurable initial execution. **`watch`** = explicit
  deps + **old/new**. Distinguish observing **each change** from observing the **consolidated post-batching**
  state.
- **(C)** **Explicit batch** (nested scopes/errors/early exit/reads within the batch) — it is **not** a
  transaction/rollback/atomicity of external effects.

**Equality, observability, deps**
- **(C)** **Equality** for change detection: primitives, **NaN**, records, object identity, collections,
  observable props, custom comparators. **No** automatic deep structural comparison on every assignment.
  **Per-property observability** (no universal interception). Mutations via **aliases** without missing/
  duplicated notification. **old/new** = immutable/ref/snapshot defined (no history of mutables without explicit
  capture). Conditional/dynamic dependencies + removal of those that fall out of use.

**Scheduler, concurrency, lifecycle**
- **(C)** A **reactive scheduler usable in CLI/services without GTK**; pending effects processed without a
  graphical event loop and before ordered shutdown. Prevent reentrancy/cycles/starvation/unbounded updates
  (distinguish an invalid cycle from an effect that legitimately changes another state).
- **(C)** **Asynchronous effects:** cooperative cancellation, **generations**, prevention of a **stale**
  result, cleanup before re-execution / end of scope, error propagation. **Cancelling ≠ undoing an
  already-performed external effect.**
- **(C)** Ownership/context affinity; workers via messages/marshalling; **no GIL**. **Subscriptions = resources
  with a lifecycle** (RFC-0011); weak refs are **complementary**, they do not replace unsubscribe/deterministic
  cleanup. Define destruction of components/states/observers **during** notifications.

**Binding, Beta, scope**
- **(C)** **Unidirectional by default**; bidirectional **explicit** (validation/conversion/equality/anti-loop).
  **Minimal Beta subset:** state, computed, effect, **watch with old/new**, subscriptions/unsubscribe,
  deterministic cleanup, per-property observability, batching, unidirectional binding, event-loop/SDK
  integration, consistent propagation, use outside the GUI. **(X)** No VDOM/custom engine/advanced reflection/
  distributed reactivity across workers. **Does not block the first bytecode execution.** **Status: Draft.**

## Summary

An **explicit** reactive system (`state`/`computed`/`effect`) + data binding, in the **hybrid** model
(ADR-0018): official primitives + compiler/SDK sugar, a **simple VM**, usable outside the GUI. No manual
polling; no Virtual DOM; no GIL.

## Goals (to formalize — C/EI/OF)

- **(C)** **Explicit reactivity** — `state` (observable mutable), `computed` (derived), `effect` (effect by
  dependencies), **`watch` (explicit observation of changes)**; **not every variable is reactive**; no
  mandatory overhead on conventional operations. Syntax in RFC-0001.
- **(C)** **Shared internal infrastructure** across state/computed/effect/watch (no architectural
  duplication). `effect`/`watch` formalize: automatic **and** explicit dependency tracking; **previous ×
  current value**; configurable initial execution; equality/change detection; behavior on assigning an equal
  value; conditional/dynamic deps; order; batching/coalescing; sync/async scheduling; anti-reentrancy;
  **reactive cycles**; cancellation/unsubscribe; **cleanup before re-execution and on scope exit**; errors/
  panic; **async effects with stale-result prevention**; worker isolation; observer/closure lifetime.
  Distinguish **observing each change** from **observing consolidated post-batching state**. Usable **outside
  the Desktop SDK** (CLI/services/automation/monitoring).
- **(C)** **Derived state:** dependency identification, invalidation, re-evaluation, **propagation order**,
  equality, **cycle detection**, consistency; prefer **side-effect-free** derivations.
- **(C)** **Per-property observability** (SwiftUI model) — distinguish replacement × property change × internal
  mutation × collection element × identity × structural equality. **No** universal interception / mandatory
  reflection (compatible with RFC-0003/0004/0005).
- **(C)** **Unidirectional data binding by default**; bidirectional **explicit** with loop prevention (emit a
  change only on a real change).
- **(C)** **Event-loop integration** (RFC-0006): invalidate dependents, no polling; batching/coalescing/
  granular/anti-reentrancy/per-cycle limits. **No Virtual DOM**, **no custom graphics engine**; use the backend
  (GTK `notify`/GBinding) **without** exposing it (ADR-0009).
- **(C)** **Concurrency/isolation:** reactive state has ownership/context; **workers do not update another
  context's UI** (marshalling); no GIL.
- **(C)** **Lifecycle/memory:** register/remove/cancel subscriptions; **weak refs**; an observer must **not**
  keep a destroyed component alive; **do not** rely only on cycle collection to cancel subscriptions/effects
  (RFC-0011). *(Central risk.)*
- **(C)** **Effects:** timing/order/reentrancy/cancellation/cleanup/error propagation/panic; prevent infinite
  loops; **observer errors are not silently discarded**.

## Non-goals / scope

- **(X)** Virtual DOM; custom graphics engine; universal auto-reactivity; mandatory reflection. **Reactivity
  does not block the first bytecode execution.**

## Alternatives

Model A (native) and Model B (stdlib-only) preliminarily rejected; **Model C (hybrid)** preferred (ADR-0018),
with `std.reactive` as a possible module (name to be decided).

## Dependencies · tests · acceptance

Depends on 0001/0003/0004/0005/0006/0011 + the Desktop SDK. Tests: conformance, negative cases, memory,
concurrency, lifecycle, error propagation. Accepted when the model (primitives, propagation, binding, lifecycle)
is formalized + the minimal Beta subset defined. **Explicit approval required.**

## Open questions

1. **Glitches / diamond problem** — propagation order and consistency.
2. The module name (`std.reactive`?) and the exact compiler↔SDK boundary.
3. The minimal reactivity subset for the Beta validation apps.
4. Lazy vs eager evaluation of `computed`; cache policy.

## References

Reactivity research; ADR-0018; RFC-0004/0005/0006/0011.
