//! Native-function integration (M0.4 Batch 3, step 7).
//!
//! A **reusable foundation** for native functions (RFC-0019): the dispatcher never changes to add a
//! native, and there is **no** dedicated opcode for `print`. A [`NativeHost`] is a table of entries,
//! each pairing a **contract** ([`NativeSig`], shared with the compiler and verifier) with its **Rust
//! implementation**. The host is a single source of truth: it can emit the [`NativeRegistry`] to
//! verify a module against (`host.registry()`), and the VM checks that this matches the registry the
//! witness was verified against — so the contract the verifier used equals the one the executed
//! implementation declares (no divergent duplication). Implementations live in the **runtime**
//! (`pura-vm`), so the VM stays frontend-independent.
//!
//! Output goes through an injected `std::io::Write` sink (Reuse First), so the VM never depends on the
//! terminal directly; tests capture into a buffer.

use std::io::Write;

use pura_bytecode::{
    CapabilityBits, ClosedArg, ClosedEntry, NativeArity, NativeRegistry, NativeSig, TypeDef, ValTy,
};

use crate::value::Value;

/// Maximum nesting depth when formatting a composite value for `print` (resource limit). A value
/// nested deeper than this yields a controlled [`NativeFailure::FormatLimitExceeded`], never a stack
/// overflow or silent truncation. Generous for realistic debugging output.
const MAX_PRINT_DEPTH: u32 = 128;
/// Maximum total number of values visited while formatting one `print` argument (total-work
/// limit) — a *wide* composite graph is bounded even when it is not deep.
const MAX_PRINT_WORK: u64 = 1 << 20;

/// A controlled failure from a native implementation, mapped to a [`VmError`](crate::VmError) with
/// `{func, pc}` context by the dispatcher.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NativeFailure {
    /// Writing output failed (e.g. a broken pipe). Already-written bytes are **not** rolled back.
    OutputWrite,
    /// An argument's type is not printable (only `Int`/`Float`/`Bool`/`String` and composites whose
    /// components are all printable are, §9.1 / RFC-0003 C-ALPHA-TYPE-5).
    NotPrintable { found: ValTy },
    /// The implementation returned a value whose type violates its declared return contract.
    ReturnContract { expected: ValTy, found: ValTy },
    /// Formatting a composite value exceeded the depth or total-work limit. Controlled; the
    /// partial output already written is not rolled back.
    FormatLimitExceeded,
}

type NativeFn =
    dyn Fn(&[Value], &[TypeDef], &[ClosedEntry], &mut dyn Write) -> Result<Value, NativeFailure>;

/// One native: its name (for diagnostics only — never used for dispatch), its contract, and its
/// implementation.
struct NativeEntry {
    name: &'static str,
    sig: NativeSig,
    func: Box<NativeFn>,
}

/// The runtime table of native implementations, indexed by `NativeIdx` exactly like the verifier's
/// [`NativeRegistry`].
#[derive(Default)]
pub struct NativeHost {
    entries: Vec<NativeEntry>,
}

impl std::fmt::Debug for NativeHost {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("NativeHost")
            .field(
                "natives",
                &self.entries.iter().map(|e| e.name).collect::<Vec<_>>(),
            )
            .finish()
    }
}

impl NativeHost {
    /// An empty host (for modules that call no natives).
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// The standard M0 host: `print` at index 0 (the sole native in the M0 catalog).
    #[must_use]
    pub fn with_print() -> Self {
        let mut host = Self::new();
        host.push(
            "print",
            NativeSig {
                arity: NativeArity::AtLeast(0),
                ret: ValTy::Unit,
                // An argument of an abstract (generic) static type must be statically `Printable`.
                arg_caps: CapabilityBits::PRINTABLE,
            },
            print_impl,
        );
        host
    }

    /// Appends a native (contract + implementation). The embedder builds the host this way; it is the
    /// single way natives are registered (no per-native dispatcher change).
    pub(crate) fn push(
        &mut self,
        name: &'static str,
        sig: NativeSig,
        func: impl Fn(&[Value], &[TypeDef], &[ClosedEntry], &mut dyn Write) -> Result<Value, NativeFailure>
            + 'static,
    ) {
        self.entries.push(NativeEntry {
            name,
            sig,
            func: Box::new(func),
        });
    }

    /// The [`NativeRegistry`] (contracts) to verify a module against — the single source shared with
    /// the verifier, so the executed implementation and the verified contract cannot diverge.
    #[must_use]
    pub fn registry(&self) -> NativeRegistry {
        NativeRegistry::from_sigs(self.entries.iter().map(|e| e.sig).collect())
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Dispatches a native by index, **enforcing its return contract**: the value the Rust
    /// implementation returns must have the type declared in its `NativeSig`, otherwise a controlled
    /// `ReturnContract` failure — registry equality alone does not prove the implementation conforms.
    /// `None` if the index has no implementation (the caller turns this into a controlled error —
    /// never a silent success).
    pub(crate) fn call(
        &self,
        idx: usize,
        args: &[Value],
        type_defs: &[TypeDef],
        instances: &[ClosedEntry],
        out: &mut dyn Write,
    ) -> Option<Result<Value, NativeFailure>> {
        self.entries.get(idx).map(|e| {
            let v = (e.func)(args, type_defs, instances, out)?;
            if v.ty() == e.sig.ret {
                Ok(v)
            } else {
                Err(NativeFailure::ReturnContract {
                    expected: e.sig.ret,
                    found: v.ty(),
                })
            }
        })
    }
}

/// `print(...)` per MILESTONE_0 §9.1: zero or more printable arguments (`Int`/`Float`/`Bool`/
/// `String`), separated by a single space, terminated by a newline; `print()` writes an empty line.
/// Deterministic, locale-independent formatting; returns `Unit`. A write failure is a controlled
/// `NativeFailure::OutputWrite` (no uncontrolled Rust panic); bytes already written are not rolled
/// back.
fn print_impl(
    args: &[Value],
    type_defs: &[TypeDef],
    instances: &[ClosedEntry],
    out: &mut dyn Write,
) -> Result<Value, NativeFailure> {
    for (i, a) in args.iter().enumerate() {
        if i > 0 {
            out.write_all(b" ")
                .map_err(|_| NativeFailure::OutputWrite)?;
        }
        let s = format_printable(a, type_defs, instances)?;
        out.write_all(s.as_bytes())
            .map_err(|_| NativeFailure::OutputWrite)?;
    }
    out.write_all(b"\n")
        .map_err(|_| NativeFailure::OutputWrite)?;
    Ok(Value::Unit)
}

/// Canonical, locale-independent textual form of a **top-level** printable value (§9.1 / RFC-0003
/// C-ALPHA-TYPE-5). `Float` uses Rust's shortest round-trippable `Display` (`NaN`, `inf`, `-inf`, `-0`
/// exactly as required). A top-level `String` is rendered **unquoted** (M0 behavior); `String`s
/// **nested inside** a composite are quoted and escaped. A composite renders structurally via its
/// module-local type definition. Bare `Unit` is not printable at top level (M0).
fn format_printable(
    v: &Value,
    type_defs: &[TypeDef],
    instances: &[ClosedEntry],
) -> Result<String, NativeFailure> {
    match v {
        Value::Str(s) => Ok(s.to_string()), // top-level string: unquoted (M0)
        Value::Unit => Err(NativeFailure::NotPrintable { found: ValTy::Unit }),
        _ => {
            let mut buf = String::new();
            let mut work: u64 = 0;
            format_nested(v, type_defs, instances, 0, &mut work, &mut buf)?;
            Ok(buf)
        }
    }
}

/// Append the **nested** textual form of a value (recursive). Strings are quoted+escaped; composites
/// render as `TypeName { f: v, … }` (record) or `TypeName::Variant(…)` (enum), fields/payloads in
/// declaration order. Enforces the depth and total-work limits → controlled error on exceed.
fn format_nested(
    v: &Value,
    type_defs: &[TypeDef],
    instances: &[ClosedEntry],
    depth: u32,
    work: &mut u64,
    buf: &mut String,
) -> Result<(), NativeFailure> {
    if depth > MAX_PRINT_DEPTH {
        return Err(NativeFailure::FormatLimitExceeded);
    }
    *work += 1;
    if *work > MAX_PRINT_WORK {
        return Err(NativeFailure::FormatLimitExceeded);
    }
    match v {
        Value::Int(i) => buf.push_str(&i.to_string()),
        Value::Float(x) => buf.push_str(&format!("{x}")),
        Value::Bool(b) => buf.push_str(if *b { "true" } else { "false" }),
        Value::Str(s) => push_quoted(s, buf),
        Value::Unit => buf.push_str("()"),
        // A cell is never printed (verified); defensively, a controlled failure.
        Value::Cell(_) => return Err(NativeFailure::NotPrintable { found: ValTy::Cell }),
        Value::Func(fv) => {
            // An opaque rendering from the static type only: `<fn(P…) -> R>`. No address, captured state,
            // function name or instance distinction is shown.
            buf.push('<');
            render_func_type(fv.sig, type_defs, instances, 0, work, buf)?;
            buf.push('>');
        }
        Value::Composite(c) => {
            // v4: a composite's `type_idx` is its canonical `TypeInstanceId`. Map it through the module
            // instance table to the backing type definition; an out-of-range id is a corrupted value,
            // reported as a controlled not-printable (never a panic).
            let base = instances
                .get(c.type_idx as usize)
                .and_then(ClosedEntry::as_instance)
                .ok_or(NativeFailure::NotPrintable {
                    found: ValTy::Composite(c.type_idx),
                })?
                .base as usize;
            let def = type_defs.get(base).ok_or(NativeFailure::NotPrintable {
                found: ValTy::Composite(c.type_idx),
            })?;
            let fields = c.obj.fields_ref();
            match def {
                TypeDef::Record {
                    name,
                    fields: fdefs,
                    ..
                } => {
                    buf.push_str(name);
                    buf.push_str(" { ");
                    for (i, (fname, _)) in fdefs.iter().enumerate() {
                        if i > 0 {
                            buf.push_str(", ");
                        }
                        buf.push_str(fname);
                        buf.push_str(": ");
                        let fv = fields.get(i).ok_or(NativeFailure::NotPrintable {
                            found: ValTy::Composite(c.type_idx),
                        })?;
                        format_nested(fv, type_defs, instances, depth + 1, work, buf)?;
                    }
                    buf.push_str(" }");
                }
                TypeDef::Enum { name, variants, .. } => {
                    let var =
                        variants
                            .get(c.variant as usize)
                            .ok_or(NativeFailure::NotPrintable {
                                found: ValTy::Composite(c.type_idx),
                            })?;
                    buf.push_str(name);
                    buf.push_str("::");
                    buf.push_str(&var.name);
                    if !var.payloads.is_empty() {
                        buf.push('(');
                        for (i, _) in var.payloads.iter().enumerate() {
                            if i > 0 {
                                buf.push_str(", ");
                            }
                            let pv = fields.get(i).ok_or(NativeFailure::NotPrintable {
                                found: ValTy::Composite(c.type_idx),
                            })?;
                            format_nested(pv, type_defs, instances, depth + 1, work, buf)?;
                        }
                        buf.push(')');
                    }
                }
            }
        }
    }
    Ok(())
}

/// Append the rendering of the closed function type `id` (`fn(P…) -> R`). One print-work unit per rendered
/// type node, charged before it is rendered; nesting is bounded by the verified closed-table depth (and by
/// `MAX_PRINT_DEPTH`). A shared subterm is rendered at each occurrence, so its cost is the expanded size,
/// which the per-operation work limit bounds.
fn render_func_type(
    id: u32,
    type_defs: &[TypeDef],
    entries: &[ClosedEntry],
    depth: u32,
    work: &mut u64,
    buf: &mut String,
) -> Result<(), NativeFailure> {
    let f = entries
        .get(id as usize)
        .and_then(ClosedEntry::as_func)
        .ok_or(NativeFailure::NotPrintable {
            found: ValTy::Func(id),
        })?;
    buf.push_str("fn(");
    for (i, a) in f.params.iter().enumerate() {
        if i > 0 {
            buf.push_str(", ");
        }
        render_closed_arg(a, type_defs, entries, depth + 1, work, buf)?;
    }
    buf.push_str(") -> ");
    render_closed_arg(&f.ret, type_defs, entries, depth + 1, work, buf)
}

/// Append the rendering of one closed type argument: a primitive name, an instance (`Name` or
/// `Name<A, …>`), or a function type.
fn render_closed_arg(
    a: &ClosedArg,
    type_defs: &[TypeDef],
    entries: &[ClosedEntry],
    depth: u32,
    work: &mut u64,
    buf: &mut String,
) -> Result<(), NativeFailure> {
    if depth > MAX_PRINT_DEPTH {
        return Err(NativeFailure::FormatLimitExceeded);
    }
    *work += 1;
    if *work > MAX_PRINT_WORK {
        return Err(NativeFailure::FormatLimitExceeded);
    }
    match a {
        ClosedArg::Prim(p) => buf.push_str(p.name()),
        ClosedArg::Ref(j) => match entries.get(*j as usize) {
            Some(ClosedEntry::Func(_)) => {
                render_func_type(*j, type_defs, entries, depth, work, buf)?;
            }
            Some(ClosedEntry::Instance(inst)) => {
                let def = type_defs
                    .get(inst.base as usize)
                    .ok_or(NativeFailure::NotPrintable {
                        found: ValTy::Composite(*j),
                    })?;
                buf.push_str(def.name());
                if !inst.args.is_empty() {
                    buf.push('<');
                    for (i, x) in inst.args.iter().enumerate() {
                        if i > 0 {
                            buf.push_str(", ");
                        }
                        render_closed_arg(x, type_defs, entries, depth + 1, work, buf)?;
                    }
                    buf.push('>');
                }
            }
            None => {
                return Err(NativeFailure::NotPrintable {
                    found: ValTy::Composite(*j),
                })
            }
        },
    }
    Ok(())
}

/// Append a `String` in quoted, escaped form (`"..."`), for a string nested inside a composite.
fn push_quoted(s: &str, buf: &mut String) {
    buf.push('"');
    for ch in s.chars() {
        match ch {
            '"' => buf.push_str("\\\""),
            '\\' => buf.push_str("\\\\"),
            '\n' => buf.push_str("\\n"),
            '\r' => buf.push_str("\\r"),
            '\t' => buf.push_str("\\t"),
            c if (c as u32) < 0x20 => buf.push_str(&format!("\\u{{{:x}}}", c as u32)),
            c => buf.push(c),
        }
    }
    buf.push('"');
}

#[cfg(test)]
mod tests {
    use super::*;
    use pura_bytecode::{ClosedEntry, InstanceEntry, PrimTy, TypeExpr};
    use std::rc::Rc;

    fn print_to_string(args: &[Value]) -> Result<String, NativeFailure> {
        let mut buf: Vec<u8> = Vec::new();
        print_impl(args, &[], &[], &mut buf)?;
        Ok(String::from_utf8(buf).unwrap())
    }

    #[test]
    fn composite_printable_structural_form() {
        use crate::heap::Obj;
        use crate::value::Composite;
        use pura_bytecode::{EnumVariant, TypeDef};
        let type_defs = vec![
            TypeDef::Record {
                name: "Router".to_string(),
                params: vec![],
                fields: vec![
                    ("hostname".to_string(), TypeExpr::Prim(PrimTy::Str)),
                    ("asn".to_string(), TypeExpr::Prim(PrimTy::Int)),
                ],
            },
            TypeDef::Enum {
                name: "Status".to_string(),
                params: vec![],
                variants: vec![
                    EnumVariant {
                        name: "Off".to_string(),
                        payloads: vec![],
                    },
                    EnumVariant {
                        name: "On".to_string(),
                        payloads: vec![TypeExpr::Prim(PrimTy::Int)],
                    },
                ],
            },
        ];
        // v4: a composite's type_idx is its TypeInstanceId; map each via the module instance table
        // (one App(i, []) per type def, so instance id == type-def index).
        let instances = vec![
            ClosedEntry::Instance(InstanceEntry {
                base: 0,
                args: vec![],
            }),
            ClosedEntry::Instance(InstanceEntry {
                base: 1,
                args: vec![],
            }),
        ];
        // Record: fields in declaration order; nested String is quoted+escaped.
        let rec = Value::Composite(Composite {
            type_idx: 0,
            variant: 0,
            obj: Obj::new(vec![Value::Str(Rc::from("CORE-01")), Value::Int(65001)]),
        });
        assert_eq!(
            format_printable(&rec, &type_defs, &instances).unwrap(),
            "Router { hostname: \"CORE-01\", asn: 65001 }"
        );
        // Enum with payload / without payload.
        let on = Value::Composite(Composite {
            type_idx: 1,
            variant: 1,
            obj: Obj::new(vec![Value::Int(7)]),
        });
        assert_eq!(
            format_printable(&on, &type_defs, &instances).unwrap(),
            "Status::On(7)"
        );
        let off = Value::Composite(Composite {
            type_idx: 1,
            variant: 0,
            obj: Obj::new(vec![]),
        });
        assert_eq!(
            format_printable(&off, &type_defs, &instances).unwrap(),
            "Status::Off"
        );
        // A top-level String stays unquoted (M0), while nested is quoted (above).
        assert_eq!(
            format_printable(&Value::Str(Rc::from("x\"y")), &type_defs, &instances).unwrap(),
            "x\"y"
        );
    }

    #[test]
    fn print_formats_per_contract() {
        assert_eq!(print_to_string(&[]).unwrap(), "\n"); // empty line
        assert_eq!(print_to_string(&[Value::Int(-7)]).unwrap(), "-7\n");
        assert_eq!(
            print_to_string(&[Value::Bool(true), Value::Bool(false)]).unwrap(),
            "true false\n"
        );
        assert_eq!(
            print_to_string(&[Value::Str(Rc::from("héllo 日本"))]).unwrap(),
            "héllo 日本\n"
        );
        assert_eq!(
            print_to_string(&[Value::Int(1), Value::Str(Rc::from("x")), Value::Bool(true)])
                .unwrap(),
            "1 x true\n"
        );
    }

    #[test]
    fn print_float_special_cases() {
        assert_eq!(print_to_string(&[Value::Float(1.0)]).unwrap(), "1\n");
        assert_eq!(print_to_string(&[Value::Float(1.5)]).unwrap(), "1.5\n");
        assert_eq!(print_to_string(&[Value::Float(-0.0)]).unwrap(), "-0\n");
        assert_eq!(print_to_string(&[Value::Float(0.0)]).unwrap(), "0\n");
        assert_eq!(print_to_string(&[Value::Float(f64::NAN)]).unwrap(), "NaN\n");
        assert_eq!(
            print_to_string(&[Value::Float(f64::INFINITY)]).unwrap(),
            "inf\n"
        );
        assert_eq!(
            print_to_string(&[Value::Float(f64::NEG_INFINITY)]).unwrap(),
            "-inf\n"
        );
    }

    #[test]
    fn print_rejects_non_printable_unit() {
        assert_eq!(
            print_to_string(&[Value::Unit]).unwrap_err(),
            NativeFailure::NotPrintable { found: ValTy::Unit }
        );
    }

    #[test]
    fn print_accepts_every_printable_type_and_rejects_only_unit_r12() {
        // §9.1 boundary, exhaustive over `Value`: each printable variant is accepted on its own, and
        // `Unit` — the sole non-printable variant — is the only one rejected. This pins the native
        // responsibility matrix: `print` formats exactly the §9.1 set at point of use, nothing
        // wider, nothing narrower.
        for v in [
            Value::Int(0),
            Value::Float(0.0),
            Value::Bool(false),
            Value::Str(Rc::from("")),
        ] {
            assert!(
                format_printable(&v, &[], &[]).is_ok(),
                "{v:?} is printable per §9.1"
            );
        }
        assert_eq!(
            format_printable(&Value::Unit, &[], &[]).unwrap_err(),
            NativeFailure::NotPrintable { found: ValTy::Unit }
        );
    }

    #[test]
    fn print_rejects_unit_in_any_argument_position_r12() {
        // The check is at point of use, per argument in order — a non-printable argument is rejected
        // wherever it sits, not only first. Leading printable arguments are formatted and written
        // before the failure (external effects are not rolled back), so the controlled
        // `NotPrintable` can follow a partial line.
        // First position: nothing written yet.
        let mut first: Vec<u8> = Vec::new();
        assert_eq!(
            print_impl(&[Value::Unit, Value::Int(1)], &[], &[], &mut first).unwrap_err(),
            NativeFailure::NotPrintable { found: ValTy::Unit }
        );
        assert!(
            first.is_empty(),
            "no printable prefix precedes the first arg"
        );

        // Middle and last positions: the printable prefix (plus its separator) is already written.
        for args in [
            vec![Value::Int(1), Value::Unit, Value::Int(2)],
            vec![Value::Int(1), Value::Int(2), Value::Unit],
        ] {
            let mut buf: Vec<u8> = Vec::new();
            assert_eq!(
                print_impl(&args, &[], &[], &mut buf).unwrap_err(),
                NativeFailure::NotPrintable { found: ValTy::Unit }
            );
            assert!(
                !buf.is_empty() && !buf.ends_with(b"\n"),
                "the printable prefix is written but the terminating newline is not: {buf:?}"
            );
        }
    }

    // ---- output correctness under adverse writers -----------------------------------

    /// A writer that accepts at most `chunk` bytes per call (simulating partial writes), optionally
    /// returning `Interrupted` every other call, and failing after `fail_after` total bytes.
    struct FlakyWriter {
        buf: Vec<u8>,
        chunk: usize,
        interrupt_toggle: bool,
        interrupt: bool,
        fail_after: Option<usize>,
        written: usize,
    }

    impl Write for FlakyWriter {
        fn write(&mut self, data: &[u8]) -> std::io::Result<usize> {
            if self.interrupt {
                self.interrupt_toggle = !self.interrupt_toggle;
                if self.interrupt_toggle {
                    return Err(std::io::Error::from(std::io::ErrorKind::Interrupted));
                }
            }
            if let Some(limit) = self.fail_after {
                if self.written >= limit {
                    return Err(std::io::Error::other("broken after partial"));
                }
            }
            let n = self.chunk.min(data.len());
            self.buf.extend_from_slice(&data[..n]);
            self.written += n;
            Ok(n)
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }

    fn flaky(chunk: usize, interrupt: bool, fail_after: Option<usize>) -> FlakyWriter {
        FlakyWriter {
            buf: Vec::new(),
            chunk,
            interrupt_toggle: false,
            interrupt,
            fail_after,
            written: 0,
        }
    }

    #[test]
    fn partial_writes_still_produce_correct_output() {
        // One byte per call → print must still emit the complete, correct bytes (write_all loops).
        let mut w = flaky(1, false, None);
        print_impl(
            &[Value::Str(Rc::from("héllo")), Value::Int(42)],
            &[],
            &[],
            &mut w,
        )
        .unwrap();
        assert_eq!(String::from_utf8(w.buf.clone()).unwrap(), "héllo 42\n");
    }

    #[test]
    fn interrupted_writes_are_retried() {
        // write_all retries on ErrorKind::Interrupted → output completes correctly.
        let mut w = flaky(2, true, None);
        print_impl(&[Value::Str(Rc::from("日本"))], &[], &[], &mut w).unwrap();
        assert_eq!(String::from_utf8(w.buf.clone()).unwrap(), "日本\n");
    }

    #[test]
    fn write_zero_is_a_controlled_failure() {
        // A writer that always accepts 0 bytes → write_all yields WriteZero → controlled failure
        // (never a silent success / infinite loop).
        let mut w = flaky(0, false, None);
        assert_eq!(
            print_impl(&[Value::Int(1)], &[], &[], &mut w).unwrap_err(),
            NativeFailure::OutputWrite
        );
    }

    #[test]
    fn failure_after_partial_write_is_controlled() {
        // Fails after the first 3 bytes → controlled OutputWrite; bytes already written are kept
        // (external effects are not rolled back — documented).
        let mut w = flaky(3, false, Some(3));
        let err = print_impl(&[Value::Str(Rc::from("abcdef"))], &[], &[], &mut w).unwrap_err();
        assert_eq!(err, NativeFailure::OutputWrite);
        assert_eq!(
            &w.buf, b"abc",
            "the partial output that was written is not rolled back"
        );
    }

    #[test]
    fn write_failure_is_controlled() {
        // A writer that always fails → a controlled OutputWrite failure, never a panic.
        struct FailWriter;
        impl Write for FailWriter {
            fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
                Err(std::io::Error::other("boom"))
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let mut w = FailWriter;
        assert_eq!(
            print_impl(&[Value::Int(1)], &[], &[], &mut w).unwrap_err(),
            NativeFailure::OutputWrite
        );
    }

    #[test]
    fn missing_implementation_index_is_none_r12() {
        // An index with no entry yields None (the VM maps this to a controlled NativeNotFound — never
        // a silent success). In normal operation `host.registry() == verified.natives()` makes this
        // unreachable, but the host enforces it defensively.
        let host = NativeHost::with_print();
        let mut sink = std::io::sink();
        assert!(host.call(0, &[], &[], &[], &mut sink).is_some()); // print exists
        assert!(host.call(5, &[], &[], &[], &mut sink).is_none()); // out of range → no silent success
    }

    #[test]
    fn host_registry_matches_entries() {
        let host = NativeHost::with_print();
        assert_eq!(host.len(), 1);
        let reg = host.registry();
        assert_eq!(reg.len(), 1);
        assert_eq!(
            reg.get(0),
            Some(&NativeSig {
                arity: NativeArity::AtLeast(0),
                ret: ValTy::Unit,
                arg_caps: CapabilityBits::PRINTABLE,
            })
        );
        assert!(NativeHost::new().registry().is_empty());
    }
}
