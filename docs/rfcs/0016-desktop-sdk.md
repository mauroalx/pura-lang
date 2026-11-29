# RFC-0016 — Desktop SDK (graphical interfaces)

- **Identifier:** RFC-0016
- **Status:** Draft
- **Date:** 2026-11-27
- **Related ADRs:** ADR-0009 (GTK4 + own abstraction); ADR-0004 (UI thread); ADR-0018 (reactive)
- **Prerequisites:** RFC-0001, RFC-0005 (objects), RFC-0006 (concurrency/UI), RFC-0011 (resources), RFC-0012
  (reactivity); GTK4 backend (licensing OK)
- **Invariants:** I11 (GUI handle cleanup), I15/TC-3 (worker→UI marshalling)
- **Base:** GUI-landscape research

## Maintainer review (2026-11-27) — direction approved, Draft

**UI model**
- **(C)** GTK4/gtk-rs confirmed; independent API; integrated reactivity; Linux first. **Declarative UI = sugar
  with lowering (via RFC-0001)** + **imperative construction**; both consume the **same infrastructure**
  (components/props/events/bindings/lifecycle). **No second language**; no UI opcodes.
- **(C)** **Composition, not inheritance** (reusable components, including independent `.pr` files, via
  RFC-0007). Formalize params/props/defaults/events/local-state/identity/lifecycle. **Component identity** in
  conditionals/dynamic collections; **explicit keys**; preserve/reset state/focus/subscriptions; **no Virtual
  DOM**.
- **(C)** Data binding → RFC-0012 (consistency/batching/cleanup/isolation), unidirectional by default. **App
  lifecycle** (init/event loop/windows/activation/close/multiple windows/ordered shutdown/cancellation/
  release); **closing a window ≠ terminating the app**. Events (keyboard/mouse/focus/selection/edit/close;
  propagation/consumption/cancellation/reentrancy). **Thread affinity/TC-3**; **do not block the event loop**
  with I/O/DB; callback errors → RFC-0013 (do not discard).

**Widgets, data, layout, style**
- **(C)** A **minimal Beta widget set** (preliminary names): Containers (Window/Row/Column/Grid/Stack/
  ScrollView/SplitView); Text/media (Label/Image/Icon); Input (TextInput/TextArea/PasswordInput/NumberInput);
  Selection (CheckBox/RadioButton/ComboBox/Switch); Actions/nav (Button/Menu/Toolbar/Tabs/Sidebar); Data
  (ListView/DataTable); Feedback (ProgressBar/Spinner/StatusBar); Dialogs (MessageDialog/ConfirmationDialog/
  FileDialog); Utilities (Separator/Spacer/Tooltip).
- **(C)** **ListView/DataTable** are relevant: data/selection/sorting/filtering/incremental-update/editing/
  pagination/lazy models. **Virtualization** via GtkListView/ColumnView/factories (**Reuse First**, no custom
  engine); distinguish virtualization from materialization; **1k/10k/100k benchmarks** (memory/init/scroll/
  selection/update).
- **(C)** Layouts **via the backend** (no custom layout engine): sizing/constraints/spacing/alignment/expansion/
  min-max/clipping/overflow. **Web-like** styling (**not** full CSS; translated to GTK without exposing it;
  unsupported properties → defined behavior, **not** ignored). System/light/dark theme for Beta. **HiDPI**
  (logical×physical, multi-monitor/scale/fonts/icons).

**A11y, i18n, resources, backend**
- **(C)** **Basic accessibility is MANDATORY** (keyboard/focus order/labels/roles/states/screen readers/
  preferences — reuse the backend's infrastructure). **Basic i18n** (translatable/Unicode/regional formatting/
  adaptable layout/dates-numbers; progressive RTL; **no** full std.intl). Component resources (images/icons/
  fonts/files/handles/subscriptions) → modules/distribution; clipboard/DnD (formats/lifecycle/permissions/
  untrusted data/limits).
- **(C)** A **minimal backend contract** (creation/destruction/props/events/layout/focus/style/resources/
  affinity/a11y/OS/**capabilities**); distinguish mandatory/optional/extension; **do not expose GTK types**;
  **do not** prematurely build a complex universal abstraction (validate with GTK4, record Win/mac hypotheses).
- **(EI)** Tests with a real + isolated backend; visual/golden where useful. Incremental (backend→window→
  imperative→layouts→events→lifecycle→declarative→binding→forms→models→virtualized lists/tables→style→a11y→
  i18n→distribution). Visual editor/multiple backends/custom engine/VDOM out of scope for Beta. Validate with
  **reference apps** (not "a window with a button"). Beta; **does not block** the first milestone. **Status:
  Draft.**

## Additional-component backlog (2026-11-27) — Beta/future, NOT M0

Extends the widget set (does not reopen a gate; does not touch M0). Classify per validation app (mandatory/
desirable/future). **Reuse First:** GTK4/gtk-rs + multimedia backends; **no** custom media/codec/calendar
engines.

- **FileInput** (integrated with forms, reuses FileDialog); **multiple selection**; **extension/type filters**;
  **field validation + data binding** (ties to RFC-0012).
- **DateInput/DatePicker**; **TimeInput/DateTimeInput** (ties to `std.time`).
- **ImageView**; **VideoPlayer**; **AudioPlayer** (multimedia backends — to evaluate).

Prioritize what **administrative/ERP** reference apps require. Revisit when the Desktop SDK begins.

## Summary

An official desktop GUI SDK with **GTK4 via gtk-rs as the first backend** and an **own public API** independent
of GTK types (ADR-0009). It integrates reactivity (RFC-0012) and the concurrency model (RFC-0006) with the
event loop. Linux first.

## Goals (to formalize)

- **(C)** Windows, components, **layouts**, styling, **events**, **data binding** (RFC-0012), state,
  componentization, menus, dialogs, forms, tables, themes, **accessibility**, **i18n**, **HiDPI**, clipboard,
  drag-and-drop, OS integration, **app lifecycle**, UI↔background communication.
- **(C)** A **GTK-independent API** (backend contracts; no exposed internal types/objects). **Thread affinity**
  respected; UI updates only in the authorized context (**TC-3/RFC-0006**). GUI handles follow **RFC-0011**
  (destruction in the authorized context).
- **(C)** Reusable components in independent files, via the module system (RFC-0007); associated resources
  (images/icons/fonts).
- **(EI)** Reactivity integrated with the event loop (invalidation → incremental update, no polling/VDOM,
  RFC-0012); use GTK `notify`/GBinding **encapsulated**.

## Non-goals / scope

- **(X)** A **custom graphics engine**; **multiple backends** for Beta; Virtual DOM. **(OF)** A **visual
  interface editor** (post-Beta); additional backends. Platform-specific extensions **without** compromising
  the common API. **Does not block the first bytecode execution**; it is a Beta requirement.

## Specification (Draft)

```
window {
    title: "Pura Desktop"; width: 800; height: 600
    state message = "Hello"
    column { text(message); button("Ok") { on click { message = "clicked" } } }
}
```
- **(C)** Declarative blocks = the same language, with **formal lowering onto the SDK contracts via RFC-0001**
  (not RFC-0013); unidirectional binding by default (RFC-0012).
- **(C)** Long operations on workers; result via marshalling to the UI (TC-3).

## Dependencies · tests · acceptance

RFC-0001/0005/0006/0011/0012; GTK4/gtk-rs. Tests: events, layouts, accessibility, HiDPI, thread affinity,
window cleanup, binding. Beta: build the validation apps. **Explicit approval required.**

## Open questions

1. The declarative UI construct: sugar (lowering) vs first-class (RFC-0001).
2. The minimal widget set for Beta (validation apps).
3. The theming/styling model and the a11y/i18n scope for Beta.
4. The backend contract for future toolkits (without coupling to GTK).

## References

ADR-0009/0004/0018; GUI-landscape research; RFC-0006/0011/0012; the GTK licensing research (LGPL, favorable).
