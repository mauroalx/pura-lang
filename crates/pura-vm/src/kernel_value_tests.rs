//! Kernels over an opaque value type with a binary representation (`TestBlob`, a byte string with equality): a kernel
//! builds a `Result<List<TestBlob>, Error>` and another reads a blob back, through the public kernel interface only.
//!
//! The kernels are in a test catalog (`Catalog::CONFORMANCE_WITH_KERNEL_VALUES`) that the analyser does not select, so
//! the programs below are compiled against the conformance language catalog with stand-in natives of the same shapes
//! (`test_glob: String -> Result<List<TestPath>, Error>`, `test_path_text: TestPath -> String`) and re-bound to the test
//! catalog by native key (and, for blob programs, by value type): the result is then imported and verified against the
//! test catalog's registry like any module, so the verifier, not the fixture, decides what runs. The re-binding is
//! checked: a blob program must import exactly `TestBlob`.
//!
//! The tests cover: the end-to-end crossing (construction, iteration, equality over the bytes, reading back);
//! retention and release (the heap returns to its baseline); controlled failure in the middle of the construction (an
//! `Err` result after blobs were built, and a heap refusal at every possible point); the argument check before the
//! kernel runs; a value-type import of another identity; typed construction refusals; and what happens when trusted
//! kernel code leaks a builder (`mem::forget`).

#![cfg(test)]

use std::rc::Rc;

use pura_bytecode::{
    verify, BytecodeModule, ClosedArg, ClosedEntry, Const, Imports, Instr, NativeRegistry, PrimTy,
    TypeExpr, TypeRef, ValTy,
};
use pura_natives::{Catalog, Native, ValueType};

use crate::kernel::test_kernels::{
    blob_header, blob_pack, blob_unpack, upper, BLOB_HEADER, BLOB_KERNEL_RUNS,
};
use crate::kernel::{HostServices, KernelCtx, KernelError, KernelFn, KernelValue, StdKernels};
use crate::native::{take_admission_events, NativeCtx, NativeFailure};
use crate::resources::HandleTable;
use crate::value::{new_heap, HObj, OpaquePayload, OpaqueTy, Value};
use crate::{Limits, NativeHost, TerminationClass, VmError};

/// The test catalog with the blob kernels (and the collection natives).
fn demo() -> Catalog {
    Catalog::CONFORMANCE_WITH_KERNEL_VALUES.with_collections()
}

/// A kernel set with the given blob kernels.
struct Set {
    pack: KernelFn,
    unpack: KernelFn,
}

impl StdKernels for Set {
    fn kernel(&self, n: Native) -> Option<KernelFn> {
        match n {
            Native::TestKernelUpper => Some(upper),
            Native::TestBlobPack => Some(self.pack),
            Native::TestBlobUnpack => Some(self.unpack),
            _ => None,
        }
    }
}

const GOOD: Set = Set {
    pack: blob_pack,
    unpack: blob_unpack,
};

fn host_with(set: &Set) -> NativeHost {
    NativeHost::with_services(
        demo(),
        HostServices {
            kernels: Some(set),
            platform: None,
        },
    )
    .expect("every kernel provided")
}

fn compile(src: &str) -> BytecodeModule {
    let (_, parsed) = pura_parser::parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
    let a = pura_sema::analyze_with_options(
        &parsed.program,
        usize::MAX,
        pura_sema::AnalysisOptions {
            conformance_catalog: true,
        },
    );
    assert!(
        !a.diagnostics.has_errors(),
        "{:?}",
        a.diagnostics.semantic_ids()
    );
    let model = a.model.expect("model");
    let consts = pura_compile::evaluate_consts(&parsed.program, &model);
    pura_compile::lower_module(&parsed.program, &model, &consts, "t.pr").module
}

fn remap_arg(a: &mut ClosedArg, from: u16, to: u16) {
    if let ClosedArg::Prim(PrimTy::Opaque(v)) = a {
        if *v == from {
            *v = to;
        }
    }
}

fn remap_te(t: &mut TypeExpr, from: u16, to: u16) {
    match t {
        TypeExpr::Prim(PrimTy::Opaque(v)) if *v == from => *v = to,
        TypeExpr::App { args, .. } | TypeExpr::Coll { args, .. } => {
            args.iter_mut().for_each(|a| remap_te(a, from, to));
        }
        TypeExpr::Func { params, ret } => {
            params.iter_mut().for_each(|a| remap_te(a, from, to));
            remap_te(ret, from, to);
        }
        _ => {}
    }
}

/// Re-binds a module compiled against the conformance language catalog to the test catalog: every native call by key
/// (`subst` replaces a stand-in by its kernel), and value type `from` to `to` when given; then recomputes the imports
/// against the test catalog's registry.
fn rebind(
    mut m: BytecodeModule,
    subst: &[(Native, Native)],
    value: Option<(ValueType, ValueType)>,
) -> BytecodeModule {
    let (src, dst) = (Catalog::language(true), demo());
    for f in &mut m.functions {
        for i in &mut f.code {
            if let Instr::CallNative { native, .. } | Instr::CallNativeT { native, .. } = i {
                let n = src
                    .native_at(native.0)
                    .expect("a native of the source catalog");
                let n = subst.iter().find(|(a, _)| *a == n).map_or(n, |(_, b)| *b);
                native.0 = dst.index_of(n).expect("a native of the test catalog");
            }
        }
    }
    if let Some((a, b)) = value {
        let from = src.value_type_id(a).expect("source value type");
        let to = dst.value_type_id(b).expect("test value type");
        for e in &mut m.closed {
            match e {
                ClosedEntry::Instance(i) => i.args.iter_mut().for_each(|x| remap_arg(x, from, to)),
                ClosedEntry::Func(f) => {
                    f.params.iter_mut().for_each(|x| remap_arg(x, from, to));
                    remap_arg(&mut f.ret, from, to);
                }
                ClosedEntry::Coll(c) => c.args.iter_mut().for_each(|x| remap_arg(x, from, to)),
            }
        }
        for f in &mut m.functions {
            f.params_ty.iter_mut().for_each(|t| remap_te(t, from, to));
            remap_te(&mut f.ret_ty, from, to);
            f.type_exprs.iter_mut().for_each(|t| remap_te(t, from, to));
            f.captures
                .iter_mut()
                .for_each(|c| remap_te(&mut c.ty, from, to));
        }
    }
    m.imports = Imports::required(&m, &NativeRegistry::of_catalog(dst)).expect("imports");
    m
}

const BLOB_SUBST: &[(Native, Native)] = &[
    (Native::TestGlob, Native::TestBlobPack),
    (Native::TestPathText, Native::TestBlobUnpack),
];

/// A blob program: `src` written with the stand-ins, re-bound to the blob kernels and `TestBlob`.
fn blob_program(src: &str) -> BytecodeModule {
    let m = rebind(
        compile(src),
        BLOB_SUBST,
        Some((ValueType::TestPath, ValueType::TestBlob)),
    );
    let names: Vec<&str> = m
        .imports
        .value_types
        .iter()
        .map(|v| v.id.name.as_str())
        .collect();
    assert_eq!(names, ["TestBlob"], "the re-binding left no stand-in type");
    m
}

fn run(host: &NativeHost, m: &BytecodeModule, limits: &Limits) -> (Result<Value, VmError>, String) {
    let reg = host.registry();
    let v = verify(m, &reg).expect("verifies against the test catalog");
    let mut out = Vec::new();
    let r = crate::run(&v, host, &mut out, limits);
    (r, String::from_utf8(out).expect("utf-8"))
}

const E2E: &str = "fn main() {\n\
    match test_glob(\"ab,cde,ab\") {\n\
      Result::Ok(bs) => {\n\
        for b in bs {\n print(test_path_text(b))\n }\n\
        print(bs.get(0) == bs.get(2), bs.get(0) == bs.get(0), bs.get(1) != bs.get(0))\n\
      }\n\
      Result::Err(e) => print(error_message(e)),\n\
    }\n\
    match test_glob(\"x,,y\") {\n\
      Result::Ok(_) => print(\"ok\"),\n\
      Result::Err(e) => print(error_message(e)),\n\
    }\n\
}\n";

/// A program builds blobs through the external-style kernel, iterates them, compares them (equality over the binary
/// representation: the two `ab` fields differ by their position in the header), reads each back through the other
/// kernel, and takes the `Err` path of the same kernel. Nothing is left alive or reserved at the end.
#[test]
fn an_opaque_binary_value_crosses_the_kernel_boundary_end_to_end() {
    let m = blob_program(E2E);
    let (r, out) = run(&host_with(&GOOD), &m, &Limits::default());
    assert!(r.is_ok(), "{r:?}");
    assert_eq!(out, "ab\ncde\nab\nfalse true true\nempty field\n");
    assert_eq!(crate::exec::test_hooks::last_live(), 0, "no leak");
}

/// Blobs are not printable (the type declares equality only, and a byte string has no printed form): printing a blob
/// is refused by the verifier, before the program runs; printing a list of blobs (whose element type the verifier
/// leaves to the run-time check of `print`) is refused by `print` from the type's declaration, before any output.
#[test]
fn a_blob_is_not_printable() {
    let host = host_with(&GOOD);
    let direct = blob_program(
        "fn main() {\n match test_glob(\"a\") {\n Result::Ok(bs) => {\n for b in bs {\n print(b)\n }\n }\n Result::Err(e) => print(error_message(e)),\n }\n}\n",
    );
    assert!(
        verify(&direct, &host.registry()).is_err(),
        "a blob argument of print"
    );
    let nested = blob_program(
        "fn main() {\n match test_glob(\"a\") {\n Result::Ok(bs) => print(bs),\n Result::Err(e) => print(error_message(e)),\n }\n}\n",
    );
    let (r, out) = run(&host, &nested, &Limits::default());
    assert!(r.is_err(), "{r:?}");
    assert_eq!(out, "");
    assert_eq!(crate::exec::test_hooks::last_live(), 0, "no leak");
}

/// The declared return type of `test_blob_pack` in `m` (its typed call's `ret`).
fn pack_ret(m: &BytecodeModule) -> ValTy {
    let pack = demo().index_of(Native::TestBlobPack).expect("pack");
    m.functions
        .iter()
        .flat_map(|f| f.code.iter())
        .find_map(|i| match i {
            Instr::CallNativeT {
                native,
                ret: TypeRef::Instance(id),
                ..
            } if native.0 == pack => Some(ValTy::Composite(*id)),
            _ => None,
        })
        .expect("a typed call of the pack kernel")
}

/// `(live objects, charged bytes, reserved objects, reserved bytes)`.
fn counts(h: &crate::value::Heap) -> (u32, u64, u32, u64) {
    let (ro, rb) = h.reserved_for_test();
    (h.live(), h.bytes(), ro, rb)
}

/// Calls native `n` of the test catalog directly, on a heap of `objects`/`bytes`, with one string argument `text`
/// already in the heap, declared to return `ret`; `inspect` sees the result and the heap. Returns what the call
/// returned (the result is released after `inspect`), and the heap counts before the call and after the release.
#[allow(clippy::type_complexity, clippy::too_many_arguments)]
fn call_direct(
    host: &NativeHost,
    m: &BytecodeModule,
    n: Native,
    ret: ValTy,
    objects: u32,
    bytes: u64,
    arg: impl FnOnce(&mut NativeCtx<'_>) -> Value,
    inspect: impl FnOnce(&Result<Value, NativeFailure>, &crate::value::Heap),
) -> (
    Result<(), NativeFailure>,
    (u32, u64, u32, u64),
    (u32, u64, u32, u64),
) {
    let mut sink = std::io::sink();
    let mut handles = HandleTable::new(0);
    let limits = Limits::default();
    let mut steps = 0;
    let mut heap = new_heap(objects, bytes).expect("heap");
    let mut ctx = NativeCtx::new(
        &m.type_defs,
        &m.closed,
        &mut sink,
        ret,
        &mut handles,
        &limits,
        &mut steps,
        None,
        &mut heap,
    );
    let a = arg(&mut ctx);
    let before = counts(ctx.view());
    let idx = demo().index_of(n).expect("native") as usize;
    let r = host
        .call(idx, std::slice::from_ref(&a), &mut ctx)
        .expect("bound");
    inspect(&r, ctx.view());
    let out = match r {
        Ok(v) => {
            ctx.discard(v);
            Ok(())
        }
        Err(e) => Err(e),
    };
    let after = counts(ctx.view());
    ctx.discard(a);
    assert_eq!(
        counts(ctx.view()),
        (0, 0, 0, 0),
        "the argument was the last object"
    );
    (out, before, after)
}

fn str_arg(text: &'static str) -> impl FnOnce(&mut NativeCtx<'_>) -> Value {
    move |cx| cx.new_str(Rc::from(text)).expect("argument")
}

/// The blob bytes of an `Ok(list)` result (or `None` for any other value).
fn ok_blobs(r: &Result<Value, NativeFailure>, h: &crate::value::Heap) -> Option<Vec<Vec<u8>>> {
    let Ok(Value::Obj(w)) = r else { return None };
    let HObj::Comp {
        variant: 0, fields, ..
    } = h.get(w).ok()?
    else {
        return None;
    };
    let Some(Value::Obj(l)) = fields.first() else {
        return None;
    };
    let HObj::List { items, .. } = h.get(l).ok()? else {
        return None;
    };
    items
        .as_slice()
        .iter()
        .map(|v| match v {
            Value::Obj(b) => match h.get(b).ok()? {
                HObj::Opaque {
                    payload: OpaquePayload::Bytes(x),
                    ..
                } => Some(x.to_vec()),
                _ => None,
            },
            _ => None,
        })
        .collect()
}

fn expected_blob(index: u16, text: &str) -> Vec<u8> {
    let mut b = blob_header(index, text.len() as u32).to_vec();
    b.extend_from_slice(text.as_bytes());
    b
}

/// Retention and release: the result `Ok([blob, blob])` holds exactly the wrapper, the list and one object per blob,
/// each blob charged its exact byte length; nothing stays reserved; releasing the result returns the heap to its
/// baseline, byte for byte. The admission order is: work, the wrapper's reservation, the list, then for each blob its
/// reservation, its buffer, its copy and its allocation, and the wrapping.
#[test]
fn a_kernel_result_is_retained_exactly_and_released_to_the_baseline() {
    let m = blob_program(E2E);
    let host = host_with(&GOOD);
    take_admission_events();
    let mut seen = None;
    let (r, before, after) = call_direct(
        &host,
        &m,
        Native::TestBlobPack,
        pack_ret(&m),
        100,
        10_000,
        str_arg("ab,cde"),
        |r, h| {
            seen = Some((ok_blobs(r, h), counts(h)));
        },
    );
    assert_eq!(r, Ok(()));
    let (blobs, during) = seen.expect("inspected");
    assert_eq!(
        blobs.expect("Ok(list of blobs)"),
        [expected_blob(0, "ab"), expected_blob(1, "cde")]
    );
    // The argument, the wrapper, the list and two blobs; no reservation left.
    assert_eq!(during.0, before.0 + 4);
    assert_eq!((during.2, during.3), (0, 0));
    let blob_bytes = (2 * BLOB_HEADER + 5) as u64;
    assert!(during.1 >= before.1 + 16 + blob_bytes);
    assert_eq!(after, before, "released to the baseline");
    assert_eq!(
        take_admission_events(),
        [
            "wrapper",
            "list",
            "reserve",
            "buffer",
            "copy",
            "alloc",
            "reserve",
            "buffer",
            "copy",
            "alloc",
            "list_done",
            "wrapped"
        ]
    );
}

/// An empty field met after two blobs were built: the builder is dropped, which releases both blobs, the list and the
/// wrapper's reservation, and the result is `Err(error)`; releasing it returns the heap to its baseline.
#[test]
fn an_err_result_after_built_blobs_releases_them_all() {
    let m = blob_program(E2E);
    let host = host_with(&GOOD);
    take_admission_events();
    let mut variant = None;
    let (r, before, after) = call_direct(
        &host,
        &m,
        Native::TestBlobPack,
        pack_ret(&m),
        100,
        10_000,
        str_arg("ab,cde,,x"),
        |r, h| {
            if let Ok(Value::Obj(w)) = r {
                if let Ok(HObj::Comp {
                    variant: v, fields, ..
                }) = h.get(w)
                {
                    let is_error = matches!(fields.first(), Some(Value::Obj(e)) if matches!(h.get(e), Ok(HObj::Error(_))));
                    variant = Some((*v, is_error, counts(h)));
                }
            }
        },
    );
    assert_eq!(r, Ok(()));
    let (v, is_error, during) = variant.expect("a composite result");
    assert_eq!((v, is_error), (1, true), "Err(error)");
    assert_eq!(during.0, before.0 + 2, "only the Err and its Error stay");
    assert_eq!((during.2, during.3), (0, 0));
    assert_eq!(after, before);
    let events = take_admission_events();
    assert_eq!(
        events,
        [
            "wrapper", "list", "reserve", "buffer", "copy", "alloc", "reserve", "buffer", "copy",
            "alloc", "list_release", "unreserve", "reserve", "buffer", "copy", "alloc"
        ],
        "two blobs built, then the list released and the wrapper unreserved, then the error text admitted"
    );
}

/// A heap refusal at every point of the construction (every byte limit from the argument's size up to what the result needs, and every
/// object limit): the call either builds the full result or is refused with a heap limit, and in both cases the heap
/// returns exactly to its baseline. Some refusals happen after the list and at least one blob were built (the
/// mid-construction case is reached, not only the refusal before the first admission).
#[test]
fn a_heap_refusal_at_any_point_of_the_construction_releases_everything() {
    let m = blob_program(E2E);
    let host = host_with(&GOOD);
    let text = "ab,cde,fghi";
    let mut mid = 0;
    let mut built = 0;
    let mut sweep = |objects: u32, bytes: u64| {
        take_admission_events();
        let (r, before, after) = call_direct(
            &host,
            &m,
            Native::TestBlobPack,
            pack_ret(&m),
            objects,
            bytes,
            str_arg(text),
            |_, _| {},
        );
        let events = take_admission_events();
        assert_eq!(after, before, "objects {objects}, bytes {bytes}: {r:?}");
        match r {
            Ok(()) => built += 1,
            Err(NativeFailure::HeapBytes | NativeFailure::HeapObjectLimit) => {
                // Everything is admitted before or while the elements are built: once the list is complete, nothing
                // can be refused (the wrapper was reserved when the admission opened).
                assert!(
                    !events.contains(&"list_done"),
                    "objects {objects}, bytes {bytes}: refused after the list was complete: {events:?}"
                );
                if events.contains(&"list") && events.contains(&"alloc") {
                    mid += 1;
                }
            }
            Err(e) => panic!("objects {objects}, bytes {bytes}: unexpected {e:?}"),
        }
    };
    // From the argument's own size (11 bytes) up.
    for bytes in text.len() as u64..=400 {
        sweep(100, bytes);
    }
    for objects in 1..=8 {
        sweep(objects, 10_000);
    }
    assert!(built > 0, "the full result fits under the larger limits");
    assert!(
        mid > 0,
        "some refusals happen in the middle of the construction"
    );
}

/// Exact boundary of a byte-string element: the momentary copy of the last blob into the heap's shared bytes needs its
/// length a second time beside everything already charged and reserved. With the heap limit at exactly that peak the
/// result is built; one byte below it is refused (`HeapBytes`), at the copy (after the blob's reservation and buffer),
/// and the heap returns to its baseline.
#[test]
fn a_blob_element_is_built_at_exactly_its_admitted_peak() {
    let m = blob_program(E2E);
    let host = host_with(&GOOD);
    let text = "ab,cdef";
    let last = (BLOB_HEADER + "cdef".len()) as u64;
    // The argument's bytes and the result's charged bytes, under a large limit.
    let mut during = None;
    let (r, before, _) = call_direct(
        &host,
        &m,
        Native::TestBlobPack,
        pack_ret(&m),
        100,
        10_000,
        str_arg(text),
        |_, h| during = Some(h.bytes()),
    );
    assert_eq!(r, Ok(()));
    let peak = during.expect("inspected") + last;
    let at = |bytes: u64| {
        take_admission_events();
        let (r, b, a) = call_direct(
            &host,
            &m,
            Native::TestBlobPack,
            pack_ret(&m),
            100,
            bytes,
            str_arg(text),
            |_, _| {},
        );
        assert_eq!(a, b, "{bytes}: back to the baseline");
        (r, take_admission_events())
    };
    let (ok, _) = at(peak);
    assert_eq!(
        ok,
        Ok(()),
        "built at exactly the peak ({peak} bytes, argument {})",
        before.1
    );
    let (refused, events) = at(peak - 1);
    assert_eq!(refused, Err(NativeFailure::HeapBytes));
    let tail: Vec<&str> = events.iter().rev().take(4).rev().copied().collect();
    assert_eq!(
        tail,
        ["buffer", "unreserve", "list_release", "unreserve"],
        "refused at the last blob's copy: {events:?}"
    );
}

/// The VM checks a kernel's arguments against the declared parameter types before the kernel runs: a `TestPath` (an
/// opaque value of another type) passed to `test_blob_unpack` in a module the verifier accepts (it does not check the
/// concrete argument types of an ordinary native call) is refused with `NativeArgumentContract` and the kernel's body
/// never starts; the same call with a blob runs it.
#[test]
fn an_argument_of_another_opaque_type_is_refused_before_the_kernel_runs() {
    let src = "fn main() {\n print(\"start\")\n print(test_path_text(test_path(\"abc\")))\n}\n";
    let m = rebind(
        compile(src),
        &[(Native::TestPathText, Native::TestBlobUnpack)],
        None,
    );
    let host = host_with(&GOOD);
    BLOB_KERNEL_RUNS.with(|c| c.set(0));
    let (r, out) = run(&host, &m, &Limits::default());
    match r {
        Err(e @ VmError::NativeArgumentContract { .. }) => {
            assert_eq!(e.class(), TerminationClass::Integrity);
        }
        other => panic!("expected the argument refusal, got {other:?}"),
    }
    assert_eq!(out, "start\n");
    assert_eq!(
        BLOB_KERNEL_RUNS.with(std::cell::Cell::get),
        0,
        "the kernel never ran"
    );
    assert_eq!(crate::exec::test_hooks::last_live(), 0, "no leak");
    // Control: with blobs, the same kernel runs (pack once, unpack once per blob).
    BLOB_KERNEL_RUNS.with(|c| c.set(0));
    let (r, _) = run(&host, &blob_program(E2E), &Limits::default());
    assert!(r.is_ok(), "{r:?}");
    assert_eq!(BLOB_KERNEL_RUNS.with(std::cell::Cell::get), 2 + 3);
}

/// The argument check, directly: an `Int`, a string or a `TestPath` where a `TestBlob` is declared is refused before
/// the kernel body starts, and changes nothing in the heap.
#[test]
fn the_kernel_argument_check_refuses_every_other_type_without_effects() {
    let m = blob_program(E2E);
    let host = host_with(&GOOD);
    let path = OpaqueTy::in_catalog(demo(), ValueType::TestPath).expect("path");
    type MakeArg = Box<dyn Fn(&mut NativeCtx<'_>) -> Value>;
    let args: [MakeArg; 3] = [
        Box::new(|_| Value::Int(3)),
        Box::new(|cx| cx.new_str(Rc::from("blob?")).expect("string")),
        Box::new(move |cx| {
            cx.new_opaque(path, OpaquePayload::Text(Rc::from("p")))
                .expect("path")
        }),
    ];
    for make in args {
        BLOB_KERNEL_RUNS.with(|c| c.set(0));
        let (r, before, after) = call_direct(
            &host,
            &m,
            Native::TestBlobUnpack,
            ValTy::Str,
            100,
            10_000,
            make,
            |_, _| {},
        );
        assert_eq!(r, Err(NativeFailure::ArgumentContract));
        assert_eq!(after, before);
        assert_eq!(BLOB_KERNEL_RUNS.with(std::cell::Cell::get), 0);
    }
}

/// A module whose value-type import names `TestBlob` with another contract version, or another type at the blob's id,
/// is refused by verification, before any instruction runs; the unaltered module verifies.
#[test]
fn a_value_type_import_of_another_identity_is_refused_before_the_first_instruction() {
    let m = blob_program(E2E);
    let host = host_with(&GOOD);
    assert!(verify(&m, &host.registry()).is_ok(), "control");
    let mut v2 = m.clone();
    v2.imports.value_types[0].id.version = 2;
    assert!(verify(&v2, &host.registry()).is_err(), "another version");
    let mut renamed = m.clone();
    renamed.imports.value_types[0].id.name = "TestPath".to_string();
    assert!(verify(&renamed, &host.registry()).is_err(), "another name");
    // The registry side: a host whose catalog lacks the blob type cannot accept the module either.
    let other = crate::kernel::test_kernels::conformance_host();
    assert!(
        verify(&m, &other.registry()).is_err(),
        "a catalog without the type"
    );
}

/// Typed construction refusals: a kernel that builds a list of another opaque type than the declared one, that opens a
/// list where a string is declared, or that returns `Err` where no `Result` is declared, is refused
/// (`NativeReturnContract`) before anything is admitted, and nothing leaks.
#[test]
fn a_kernel_cannot_build_another_type_than_the_declared_one() {
    fn wrong_type(cx: &mut KernelCtx<'_, '_>) -> Result<KernelValue, KernelError> {
        let mut l = cx.ok_list(ValueType::TestPath, 1, 0)?;
        l.push_bytes(1, |w| w.push(b"x"))?;
        l.finish()
    }
    fn list_for_string(cx: &mut KernelCtx<'_, '_>) -> Result<KernelValue, KernelError> {
        let l = cx.ok_list(ValueType::TestBlob, 1, 0)?;
        l.finish()
    }
    fn err_for_string(cx: &mut KernelCtx<'_, '_>) -> Result<KernelValue, KernelError> {
        cx.ret_err("not a Result")
    }
    for (set, what) in [
        (
            Set {
                pack: wrong_type,
                unpack: blob_unpack,
            },
            "another opaque type",
        ),
        (
            Set {
                pack: blob_pack,
                unpack: list_for_string,
            },
            "a list for a string",
        ),
        (
            Set {
                pack: blob_pack,
                unpack: err_for_string,
            },
            "an Err for a string",
        ),
    ] {
        let (r, out) = run(&host_with(&set), &blob_program(E2E), &Limits::default());
        match r {
            Err(e @ VmError::NativeReturnContract { .. }) => {
                assert_eq!(e.class(), TerminationClass::Integrity, "{what}");
            }
            other => panic!("{what}: expected the return refusal, got {other:?}"),
        }
        assert_eq!(out, "", "{what}");
        assert_eq!(crate::exec::test_hooks::last_live(), 0, "{what}: no leak");
    }
}

/// The representation is part of the type: the VM's typed constructors refuse a text payload for the byte-string type
/// and a byte-string payload for a text type (`ReturnContract`), and allocate nothing.
#[test]
fn an_opaque_value_is_built_only_in_its_declared_representation() {
    let m = blob_program(E2E);
    let host = host_with(&GOOD);
    let blob = OpaqueTy::in_catalog(demo(), ValueType::TestBlob).expect("blob");
    let path = OpaqueTy::in_catalog(demo(), ValueType::TestPath).expect("path");
    let _ = (&m, &host);
    let mut sink = std::io::sink();
    let mut handles = HandleTable::new(0);
    let limits = Limits::default();
    let mut steps = 0;
    let mut heap = new_heap(100, 10_000).expect("heap");
    let mut ctx = NativeCtx::new(
        &m.type_defs,
        &m.closed,
        &mut sink,
        ValTy::Opaque(blob.id()),
        &mut handles,
        &limits,
        &mut steps,
        None,
        &mut heap,
    );
    for (ty, payload, what) in [
        (
            blob,
            OpaquePayload::Text(Rc::from("t")),
            "a text for the byte-string type",
        ),
        (
            path,
            OpaquePayload::Bytes(Rc::from(&b"b"[..])),
            "bytes for a text type",
        ),
    ] {
        match ctx.new_opaque(ty, payload) {
            Err(NativeFailure::ReturnContract { .. }) => {}
            Ok(v) => {
                ctx.discard(v);
                panic!("{what} was built");
            }
            Err(e) => panic!("{what}: unexpected {e:?}"),
        }
    }
    assert_eq!(counts(ctx.view()), (0, 0, 0, 0));
    let ok = ctx
        .new_opaque(blob, OpaquePayload::Bytes(Rc::from(&b"b"[..])))
        .expect("the declared representation");
    ctx.discard(ok);
    assert_eq!(counts(ctx.view()), (0, 0, 0, 0));
}

/// Trusted kernel code that leaks a builder (`mem::forget`, which safe Rust permits): during the run the leaked
/// admission stays charged (an over-charge: a later admission that would otherwise fit is refused), never an
/// unaccounted allocation; at the end of the run the outstanding reservation is detected and the run ends as an
/// integrity error, even though the program itself completed.
#[test]
fn a_leaked_builder_stays_charged_and_ends_the_run_as_an_integrity_error() {
    fn leak_str(cx: &mut KernelCtx<'_, '_>) -> Result<KernelValue, KernelError> {
        let b = cx.admit_str(64, 0)?;
        std::mem::forget(b);
        let mut out = cx.admit_str(1, 0)?;
        out.push_str("x")?;
        out.finish()
    }
    fn leak_list(cx: &mut KernelCtx<'_, '_>) -> Result<KernelValue, KernelError> {
        let l = cx.ok_list(ValueType::TestBlob, 4, 0)?;
        std::mem::forget(l);
        cx.ret_err("leaked")
    }
    // The leaked string admission stays reserved in the heap after the call: a later admission that fits without it
    // is refused.
    let m = blob_program(E2E);
    let host = host_with(&Set {
        pack: blob_pack,
        unpack: leak_str,
    });
    let blob = OpaqueTy::in_catalog(demo(), ValueType::TestBlob).expect("blob");
    let mut sink = std::io::sink();
    let mut handles = HandleTable::new(0);
    let limits = Limits::default();
    let mut steps = 0;
    let mut heap = new_heap(100, 200).expect("heap");
    let mut ctx = NativeCtx::new(
        &m.type_defs,
        &m.closed,
        &mut sink,
        ValTy::Str,
        &mut handles,
        &limits,
        &mut steps,
        None,
        &mut heap,
    );
    let arg = ctx
        .new_opaque(
            blob,
            OpaquePayload::Bytes(Rc::from(&expected_blob(0, "z")[..])),
        )
        .expect("a blob");
    let idx = demo().index_of(Native::TestBlobUnpack).expect("unpack") as usize;
    let r = host
        .call(idx, std::slice::from_ref(&arg), &mut ctx)
        .expect("bound")
        .expect("the program-visible result is fine");
    assert_eq!(
        ctx.view().reserved_for_test(),
        (1, 64),
        "the leak stays charged"
    );
    let free = 200 - ctx.view().bytes();
    assert!(ctx
        .admit_str(usize::try_from(free - 64 + 1).unwrap(), 0)
        .is_err());
    ctx.discard(r);
    ctx.discard(arg);
    // A heap dropped with a leaked reservation is the leak's own consequence; the runs below show the teardown.
    for (set, what) in [
        (
            Set {
                pack: blob_pack,
                unpack: leak_str,
            },
            "a leaked string builder",
        ),
        (
            Set {
                pack: leak_list,
                unpack: blob_unpack,
            },
            "a leaked list builder",
        ),
    ] {
        let (r, out) = run(&host_with(&set), &blob_program(E2E), &Limits::default());
        assert!(
            matches!(r, Err(VmError::HeapIntegrity)),
            "{what}: {r:?} {out:?}"
        );
    }
}

/// The verifier-accepted wrong argument of an ordinary native with a side effect: `test_lock` (which acquires a
/// resource and writes a line) called with an `Int` where its `String` is declared is refused before the acquisition:
/// no output line, no resource, nothing alive. Control: the unaltered module acquires and releases the lock.
#[test]
fn a_resource_native_refuses_a_wrong_argument_before_its_side_effects() {
    let src =
        "fn main() {\n print(\"start\")\n using l = test_lock(\"x\") {\n print(\"held\")\n }\n}\n";
    let m = compile(src);
    let host = crate::kernel::test_kernels::conformance_host();
    let reg = host.registry();
    let control = verify(&m, &reg).expect("control verifies");
    let mut out = Vec::new();
    assert!(crate::run(&control, &host, &mut out, &Limits::default()).is_ok());
    assert_eq!(
        String::from_utf8(out).unwrap(),
        "start\nlock x\nheld\nunlock x\n"
    );
    // Replace the argument's constant by an `Int`.
    let lock = Catalog::language(true)
        .index_of(Native::TestLock)
        .expect("lock");
    let mut bad = m.clone();
    let int = bad.consts.intern(Const::Int(7));
    let mut patched = false;
    for f in &mut bad.functions {
        let at = f
            .code
            .iter()
            .position(|i| matches!(i, Instr::CallNative { native, .. } if native.0 == lock));
        if let Some(at) = at {
            let Instr::CallNative { base, .. } = f.code[at] else {
                unreachable!()
            };
            for i in f.code[..at].iter_mut().rev() {
                if let Instr::LoadConst { dst, k } = i {
                    if *dst == base {
                        *k = int;
                        patched = true;
                        break;
                    }
                }
            }
        }
    }
    assert!(patched, "the argument's constant was found");
    let v = verify(&bad, &reg).expect("the verifier leaves concrete argument types to the native");
    let mut out = Vec::new();
    let r = crate::run(&v, &host, &mut out, &Limits::default());
    assert!(
        matches!(r, Err(VmError::NativeArgumentContract { .. })),
        "{r:?}"
    );
    assert_eq!(
        String::from_utf8(out).unwrap(),
        "start\n",
        "no acquisition line"
    );
    assert_eq!(crate::exec::test_hooks::last_live(), 0, "no leak");
}
