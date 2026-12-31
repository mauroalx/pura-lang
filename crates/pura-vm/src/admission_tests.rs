//! Scoped admission (`native::ctx::admit`), on the production builders and a real heap: refusal before any effect,
//! exact boundaries, cancel, finish, repeated admissions and mid-construction failures. The program-level tests at the
//! end show that the input-sized natives and the kernels go through these builders (the recorded admission events of a
//! real run).

#![cfg(test)]

use crate::limits::{Limits, StepBudget, StepPolicy};
use crate::native::ctx_admit::{ElemKind, ListAdmission, StrAdmission};
use crate::native::{take_admission_events, NativeFailure};
use crate::value::{new_heap, HObj, Heap, Value};

/// A heap with room for `objects` objects and `bytes` payload bytes.
fn heap(objects: u32, bytes: u64) -> Heap {
    new_heap(objects, bytes).expect("a heap")
}

/// `(live objects, charged bytes, reserved objects, reserved bytes)`.
fn counts(h: &Heap) -> (u32, u64, u32, u64) {
    let (ro, rb) = h.reserved_for_test();
    (h.live(), h.bytes(), ro, rb)
}

fn text_of(h: &Heap, v: &Value) -> String {
    match v {
        Value::Obj(o) => match h.get(o) {
            Ok(HObj::Str(s)) => s.to_string(),
            other => panic!("not a string: {other:?}"),
        },
        other => panic!("not an object: {other:?}"),
    }
}

/// Admits, fills and finishes a string of `text` (capacity `text.len()`) on `h`.
fn build(h: &mut Heap, text: &str) -> Result<Value, NativeFailure> {
    let (mut steps, limits) = (0u64, Limits::default());
    let mut a = StrAdmission::admit(h, &mut steps, &limits, text.len(), 0)?;
    a.push_str(text)?;
    a.finish()
}

const TEXT: &str = "0123456789abcdef"; // 16 bytes

/// Exact limit: a string of `L` bytes needs `L` reserved bytes, and `L` more for the moment its text is copied into the
/// heap's string; at exactly `2L` it is built, and afterwards only `L` stay charged and nothing stays reserved.
#[test]
fn a_string_is_built_at_exactly_its_admitted_peak() {
    let l = TEXT.len() as u64;
    let mut h = heap(10, 2 * l);
    take_admission_events();
    let v = build(&mut h, TEXT).expect("fits exactly");
    assert_eq!(text_of(&h, &v), TEXT);
    assert_eq!(counts(&h), (1, l, 0, 0));
    assert_eq!(
        take_admission_events(),
        ["reserve", "buffer", "copy", "alloc"]
    );
    v.release(&mut h);
    assert_eq!(counts(&h), (0, 0, 0, 0));
}

/// Limit + 1 is accepted the same way.
#[test]
fn a_string_is_built_one_byte_above_its_peak() {
    let l = TEXT.len() as u64;
    let mut h = heap(10, 2 * l + 1);
    let v = build(&mut h, TEXT).expect("fits");
    assert_eq!(counts(&h), (1, l, 0, 0));
    v.release(&mut h);
}

/// One byte below the peak: the reservation succeeds but the momentary copy is refused. Nothing is installed and the
/// reservation is returned: the heap is as before.
#[test]
fn one_byte_below_the_peak_refuses_the_copy_and_returns_everything() {
    let l = TEXT.len() as u64;
    let mut h = heap(10, 2 * l - 1);
    take_admission_events();
    assert_eq!(build(&mut h, TEXT).err(), Some(NativeFailure::HeapBytes));
    assert_eq!(counts(&h), (0, 0, 0, 0));
    assert_eq!(take_admission_events(), ["reserve", "buffer", "unreserve"]);
}

/// Below the reservation itself: refused before any buffer exists (no input-dependent allocation before admission).
#[test]
fn a_refused_reservation_allocates_nothing_and_changes_nothing() {
    let l = TEXT.len() as u64;
    let mut h = heap(10, l - 1);
    let before = counts(&h);
    take_admission_events();
    let (mut steps, limits) = (0u64, Limits::default());
    let r = StrAdmission::admit(&mut h, &mut steps, &limits, TEXT.len(), 0).map(|_| ());
    assert_eq!(r, Err(NativeFailure::HeapBytes));
    assert_eq!(counts(&h), before);
    assert!(
        take_admission_events().is_empty(),
        "no buffer was allocated"
    );
    // The object limit is checked the same way, before anything: a heap whose object budget is used refuses.
    let mut full = heap(0, 1 << 20);
    let r = StrAdmission::admit(&mut full, &mut steps, &limits, 4, 0).map(|_| ());
    assert_eq!(r, Err(NativeFailure::HeapObjectLimit));
    assert_eq!(counts(&full), (0, 0, 0, 0));
    assert!(take_admission_events().is_empty());
}

/// The object limit at its exact value: the momentary copy admits bytes only, so a heap with room for exactly one more
/// object builds the string.
#[test]
fn a_string_is_built_at_the_exact_object_limit() {
    let mut h = heap(1, 1 << 20);
    let v = build(&mut h, TEXT).expect("one object fits");
    assert_eq!(h.live(), 1);
    v.release(&mut h);
}

/// Zero size: an empty string is admitted, built and charged zero bytes (one object).
#[test]
fn an_empty_string_is_admitted_and_built() {
    let mut h = heap(1, 0);
    let v = build(&mut h, "").expect("zero bytes fit");
    assert_eq!(text_of(&h, &v), "");
    assert_eq!(counts(&h), (1, 0, 0, 0));
    v.release(&mut h);
    assert_eq!(counts(&h), (0, 0, 0, 0));
}

/// Cancel: a builder dropped without finishing drops its buffer and returns exactly its reservation.
#[test]
fn a_cancelled_string_returns_exactly_its_admission() {
    let mut h = heap(10, 1 << 10);
    let keep = build(&mut h, "kept").expect("fits");
    let before = counts(&h);
    take_admission_events();
    {
        let (mut steps, limits) = (0u64, Limits::default());
        let mut a = StrAdmission::admit(&mut h, &mut steps, &limits, 100, 0).expect("admitted");
        a.push_str("partial").expect("within capacity");
        drop(a);
    }
    assert_eq!(counts(&h), before);
    assert_eq!(take_admission_events(), ["reserve", "buffer", "unreserve"]);
    keep.release(&mut h);
}

/// Mid-construction failure: appending past the admitted capacity is refused (an integrity failure of the native) and
/// appends nothing; a later cancel still restores the heap exactly.
#[test]
fn appending_past_the_admitted_capacity_is_refused_and_appends_nothing() {
    let mut h = heap(10, 1 << 10);
    let before = counts(&h);
    let (mut steps, limits) = (0u64, Limits::default());
    {
        let mut a = StrAdmission::admit(&mut h, &mut steps, &limits, 3, 0).expect("admitted");
        a.push_str("ab").expect("within");
        assert_eq!(a.push_str("cd"), Err(NativeFailure::HeapIntegrity));
        assert_eq!(a.push_char('é'), Err(NativeFailure::HeapIntegrity));
        a.push_char('c').expect("exactly the capacity");
        assert_eq!(a.push_char('d'), Err(NativeFailure::HeapIntegrity));
        let v = a.finish().expect("finishes with what fits");
        assert_eq!(text_of(&h, &v), "abc");
        v.release(&mut h);
    }
    assert_eq!(counts(&h), before);
}

/// Repeated admissions: many finished and many cancelled admissions leave no reservation behind and, once the results
/// are released, no charge.
#[test]
fn repeated_admissions_leave_the_accounting_exact() {
    let mut h = heap(4, 1 << 12);
    let (mut steps, limits) = (0u64, Limits::default());
    for i in 0..1000usize {
        let text = &TEXT[..i % (TEXT.len() + 1)];
        let v = build(&mut h, text).expect("fits");
        assert_eq!(counts(&h), (1, text.len() as u64, 0, 0));
        v.release(&mut h);
        let mut a = StrAdmission::admit(&mut h, &mut steps, &limits, 64, 0).expect("admitted");
        a.push_str(text).expect("within");
        drop(a);
        assert_eq!(counts(&h), (0, 0, 0, 0));
    }
}

/// Work is charged before anything is reserved: one base step plus one step per started block of 64 units of
/// `work + cap`. At exactly that budget the admission succeeds; one step less refuses it with the heap unchanged.
#[test]
fn admission_work_is_charged_exactly_and_first() {
    let cap = 100usize;
    let work = 200u64;
    let units = work + cap as u64; // 300 units: 1 + (300 - 1) / 64 = 5 steps
    let exact = 1 + (units - 1) / 64;
    assert_eq!(exact, 5);
    let finite = |n| Limits {
        steps: StepPolicy::Finite(StepBudget::new(n).expect("a budget")),
        ..Limits::default()
    };
    let mut h = heap(10, 1 << 12);
    let limits = finite(exact);
    let mut steps = 0u64;
    let a = StrAdmission::admit(&mut h, &mut steps, &limits, cap, work).expect("exact budget");
    drop(a);
    assert_eq!(steps, exact);
    let limits = finite(exact - 1);
    let mut steps = 0u64;
    take_admission_events();
    let r = StrAdmission::admit(&mut h, &mut steps, &limits, cap, work).map(|_| ());
    assert_eq!(r, Err(NativeFailure::StepBudget));
    assert_eq!(counts(&h), (0, 0, 0, 0));
    assert!(
        take_admission_events().is_empty(),
        "refused before reserving"
    );
}

/// A list admission: the list is admitted for exactly its length when it opens; each element is admitted before it
/// exists; more elements than admitted are refused; a list dropped before it is finished releases itself and every
/// element already pushed.
#[test]
fn a_list_admission_admits_first_and_releases_everything_on_cancel() {
    let mut h = heap(16, 1 << 12);
    let before = counts(&h);
    let (mut steps, limits) = (0u64, Limits::default());
    take_admission_events();
    {
        let mut l = ListAdmission::admit(&mut h, &mut steps, &limits, ElemKind::Str, 2, 0)
            .expect("admitted");
        l.push_str("a").expect("first");
        l.push_str("bb").expect("second");
        assert_eq!(l.push_str("c"), Err(NativeFailure::HeapIntegrity));
        drop(l);
    }
    assert_eq!(counts(&h), before);
    assert_eq!(
        take_admission_events(),
        [
            "list",
            "reserve",
            "buffer",
            "copy",
            "alloc",
            "reserve",
            "buffer",
            "copy",
            "alloc",
            "list_release"
        ]
    );
    // An element of the wrong kind is refused before it is admitted.
    let mut l =
        ListAdmission::admit(&mut h, &mut steps, &limits, ElemKind::Str, 1, 0).expect("admitted");
    take_admission_events();
    let ty = crate::value::OpaqueTy::in_catalog(
        pura_natives::Catalog::CONFORMANCE,
        pura_natives::ValueType::TestPath,
    )
    .expect("a value type");
    assert_eq!(
        l.push_opaque_text(ty, "p"),
        Err(NativeFailure::HeapIntegrity)
    );
    assert!(take_admission_events().is_empty());
    let v = l.finish().expect("finished with no element");
    v.release(&mut h);
    assert_eq!(counts(&h), before);
}

/// A list whose element is refused mid-way keeps the elements already pushed and its accounting exact: dropping it
/// returns the heap to its state before the admission.
#[test]
fn a_refused_list_element_leaves_the_accounting_consistent() {
    // Room for the list (2 elements) and the first element's peak, not the second's.
    let elem = std::mem::size_of::<Value>() as u64;
    let list_bytes = 2 * elem;
    let mut h = heap(16, list_bytes + 2);
    let (mut steps, limits) = (0u64, Limits::default());
    {
        let mut l = ListAdmission::admit(&mut h, &mut steps, &limits, ElemKind::Str, 2, 0)
            .expect("admitted");
        l.push_str("a").expect("a fits (1 reserved + 1 copied)");
        assert_eq!(l.push_str("bb"), Err(NativeFailure::HeapBytes));
        let (live, _, ro, rb) = counts(l_heap(&l));
        assert_eq!((live, ro, rb), (2, 0, 0));
    }
    assert_eq!(counts(&h), (0, 0, 0, 0));
}

/// Read access to the heap of a live list admission (tests only).
fn l_heap<'a>(l: &'a ListAdmission<'_>) -> &'a Heap {
    l.heap_for_test()
}

// ---- the real path -------------------------------------------------------------------------------------------------

use pura_bytecode::verify;
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::{analyze_with_options, AnalysisOptions};

fn compile(src: &str) -> pura_bytecode::BytecodeModule {
    let (_, parsed) = parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
    let a = analyze_with_options(
        &parsed.program,
        usize::MAX,
        AnalysisOptions {
            conformance_catalog: true,
        },
    );
    assert!(!a.diagnostics.has_errors(), "analysis: {src}");
    let model = a.model.expect("valid model");
    let consts = evaluate_consts(&parsed.program, &model);
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    assert!(!r.diagnostics.has_errors(), "lower: {src}");
    r.module
}

fn run_with(src: &str, limits: &Limits) -> (Result<Value, crate::VmError>, String) {
    let host = crate::kernel::test_kernels::conformance_host();
    let m = compile(src);
    let v = verify(&m, host.registry_ref()).expect("verifies");
    let mut out = Vec::new();
    let r = crate::run(&v, &host, &mut out, limits);
    (r, String::from_utf8(out).expect("utf-8"))
}

/// `test_split` builds its input-sized result through the list admission (the recorded events of a real run: the list
/// first, then each part reserved before its buffer exists and installed from its own reservation).
#[test]
fn the_split_native_builds_through_the_list_admission() {
    take_admission_events();
    let (r, out) = run_with(
        "fn main() {\n let p = test_split(\"a,bb\")\n print(p)\n}\n",
        &Limits::default(),
    );
    assert!(r.is_ok(), "{r:?}");
    assert_eq!(out, "[\"a\", \"bb\"]\n");
    assert_eq!(
        take_admission_events(),
        [
            "list",
            "reserve",
            "buffer",
            "copy",
            "alloc",
            "reserve",
            "buffer",
            "copy",
            "alloc",
            "list_done"
        ]
    );
}

/// `test_glob` builds its list of opaque paths through the list admission, then wraps it.
#[test]
fn the_glob_native_builds_through_the_list_admission() {
    take_admission_events();
    let (r, out) = run_with(
        "fn main() {\n match test_glob(\"x,y\") {\n  Result::Ok(ps) => print(ps.is_empty()),\n  Result::Err(e) => print(error_message(e)),\n }\n}\n",
        &Limits::default(),
    );
    assert!(r.is_ok(), "{r:?}");
    assert_eq!(out, "false\n");
    assert_eq!(
        take_admission_events(),
        [
            "list",
            "reserve",
            "buffer",
            "copy",
            "alloc",
            "reserve",
            "buffer",
            "copy",
            "alloc",
            "list_done"
        ]
    );
}

/// A kernel injected by the host builds its result through the string admission.
#[test]
fn a_kernel_builds_through_the_string_admission() {
    take_admission_events();
    let (r, out) = run_with(
        "fn main() {\n print(test_kernel_upper(\"abc-d\"))\n}\n",
        &Limits::default(),
    );
    assert!(r.is_ok(), "{r:?}");
    assert_eq!(out, "ABC-D\n");
    assert_eq!(
        take_admission_events(),
        ["reserve", "buffer", "copy", "alloc"]
    );
}

/// A real program whose split result does not fit the heap stops with the byte limit (a resource limit), not with an
/// unaccounted allocation. When the list itself does not fit, nothing is built (no element is admitted); when the list
/// fits but its elements do not, the refusal happens at an element's admission and the list is released.
#[test]
fn an_input_sized_result_beyond_the_heap_limit_is_refused_by_admission() {
    let run_split = |parts: usize, max_heap_bytes: u64| {
        let text = "xy,".repeat(parts);
        let src =
            format!("fn main() {{\n let p = test_split(\"{text}\")\n print(p.is_empty())\n}}\n");
        let limits = Limits {
            max_heap_bytes,
            ..Limits::default()
        };
        take_admission_events();
        let (r, out) = run_with(&src, &limits);
        assert!(
            matches!(&r, Err(e) if e.class() == crate::TerminationClass::ResourceLimit),
            "{r:?}"
        );
        assert_eq!(out, "");
        take_admission_events()
    };
    // 4001 elements need 4001 * 16 bytes of list storage beside the 12003-byte text: the list is refused first.
    let ev = run_split(4000, 64 << 10);
    assert!(ev.is_empty(), "nothing was admitted: {ev:?}");
    // 1001 elements: the list (16016 bytes) fits beside the 3003-byte text, but not every 2-byte element.
    let ev = run_split(1000, 20_000);
    assert_eq!(ev.first(), Some(&"list"), "the list was admitted first");
    assert!(
        ev.iter().filter(|e| **e == "alloc").count() > 100,
        "elements were built"
    );
    assert!(!ev.contains(&"list_done"), "the list was not finished");
    assert_eq!(ev.last(), Some(&"list_release"), "and it was released");
    // Every reserved element was either installed or returned (the refused one, when its reservation fit but its
    // momentary copy did not); at most one was returned, and no element was built after the refusal.
    let count = |name: &str| ev.iter().filter(|e| **e == name).count();
    assert_eq!(count("reserve"), count("alloc") + count("unreserve"));
    assert!(count("unreserve") <= 1, "{ev:?}");
    let tail: Vec<&str> = ev.iter().rev().take(2).rev().copied().collect();
    assert!(
        tail == ["alloc", "list_release"] || tail == ["unreserve", "list_release"],
        "{tail:?}"
    );
}
