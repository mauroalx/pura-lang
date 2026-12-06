//! Names copied from a declaration into a diagnostic are presented within the same 4,096-byte budget as rendered
//! types.
//!
//! A message about a field access names the accessed record even though the record's name is not written at the
//! access, so a very long record name declared once could otherwise be copied into every one of a compilation's
//! diagnostics. Such names — copied from a declaration rather than written where the diagnostic points — keep their
//! longest prefix that ends on a character boundary and fits with a final `…`. Text written at the diagnostic's own
//! location is shown as written. The expected texts below are computed from these rules, independently of the
//! compiler.

use pura_cli::compile_diagnostics;

const MAX_BYTES: usize = 4096;
const ELISION: &str = "\u{2026}";

fn within_bytes(full: &str) -> String {
    if full.len() <= MAX_BYTES {
        return full.to_string();
    }
    let mut cut = MAX_BYTES - ELISION.len();
    while !full.is_char_boundary(cut) {
        cut -= 1;
    }
    format!("{}{ELISION}", &full[..cut])
}

fn named(first: char, len: usize) -> String {
    format!("{first}{}", "x".repeat(len - 1))
}

/// The single diagnostic of `src`: its code and message.
fn only(src: &str) -> (String, String) {
    let d = compile_diagnostics("t.pr", src);
    let ids = d.semantic_ids();
    assert_eq!(ids.len(), 1, "{ids:?}");
    (ids[0].clone(), d.items()[0].message.clone())
}

const LENGTHS: [usize; 6] = [1, 4095, 4096, 4097, 4098, 100_000];

#[test]
fn a_missing_field_names_the_accessed_record_within_the_budget() {
    for len in LENGTHS {
        let r = named('R', len);
        let (code, msg) = only(&format!(
            "record {r} {{ v: Int }}\nfn main() {{\n    let x = {r} {{ v: 1 }}\n    let y = x.nope\n}}\n"
        ));
        assert_eq!(code, "semantic:E0025");
        assert_eq!(
            msg,
            format!("record `{}` has no field `nope`", within_bytes(&r)),
            "{len}"
        );
    }
}

#[test]
fn a_missing_field_of_a_generic_record_names_it_within_the_budget() {
    for len in [4096, 4097] {
        let r = named('G', len);
        let (code, msg) = only(&format!(
            "record {r}<T> {{ v: T }}\nfn main() {{\n    let x = {r} {{ v: 1 }}\n    let y = x.nope\n}}\n"
        ));
        assert_eq!(code, "semantic:E0025");
        assert_eq!(
            msg,
            format!("record `{}` has no field `nope`", within_bytes(&r)),
            "{len}"
        );
    }
}

#[test]
fn a_field_missing_from_a_literal_is_named_within_the_budget_and_the_written_record_name_in_full() {
    // The field's name comes from the declaration; the record's name is written in the literal itself.
    for len in [4096, 4097] {
        let f = named('f', len);
        let r = named('R', 5_000);
        let (code, msg) = only(&format!(
            "record {r} {{ v: Int, {f}: Int }}\nfn main() {{\n    let x = {r} {{ v: 1 }}\n}}\n"
        ));
        assert_eq!(code, "semantic:E0025");
        assert_eq!(
            msg,
            format!("missing field `{}` for record `{r}`", within_bytes(&f)),
            "{len}"
        );
    }
}

#[test]
fn a_duplicate_field_names_its_record_within_the_budget() {
    // The duplicate field is written where the diagnostic points; the record's name is not.
    for len in [4096, 4097] {
        let r = named('R', len);
        let (_, msg) = only(&format!(
            "record {r} {{ a: Int, a: Int }}\nfn main() {{}}\n"
        ));
        assert_eq!(
            msg,
            format!("duplicate field `a` in record `{}`", within_bytes(&r)),
            "{len}"
        );
    }
}

#[test]
fn a_duplicate_variant_names_its_enum_within_the_budget() {
    for len in [4096, 4097] {
        let e = named('E', len);
        let (_, msg) = only(&format!("enum {e} {{ A, A }}\nfn main() {{}}\n"));
        assert_eq!(
            msg,
            format!("duplicate variant `A` in enum `{}`", within_bytes(&e)),
            "{len}"
        );
    }
}

#[test]
fn a_recursive_record_is_named_within_the_budget() {
    for len in [4096, 4097] {
        let r = named('R', len);
        let (_, msg) = only(&format!("record {r} {{ next: {r} }}\nfn main() {{}}\n"));
        assert_eq!(
            msg,
            format!(
                "recursive record definition involving `{}` is not supported",
                within_bytes(&r)
            ),
            "{len}"
        );
    }
}

#[test]
fn repeated_diagnostics_naming_a_declared_record_are_each_bounded_up_to_the_diagnostic_limit() {
    // 120 accesses of missing fields of a record with a 100,000-byte name, which no access writes: the diagnostic
    // budget keeps 99 of them plus its terminal marker, and each names the record in at most 4,096 bytes (previously
    // 99 copies of the whole name).
    let r = named('R', 100_000);
    let mut src = format!("record {r} {{ v: Int }}\nfn main() {{\n    let x = {r} {{ v: 1 }}\n");
    for i in 0..120 {
        src.push_str(&format!("    let y{i} = x.missing{i}\n"));
    }
    src.push_str("}\n");
    let d = compile_diagnostics("t.pr", &src);
    let items = d.items();
    assert_eq!(items.len(), 100);
    let shown = within_bytes(&r);
    let mut n = 0;
    for (i, item) in items.iter().take(99).enumerate() {
        assert_eq!(
            item.message,
            format!("record `{shown}` has no field `missing{i}`")
        );
        n += 1;
    }
    assert_eq!(n, 99);
    let total: usize = items.iter().map(|i| i.message.len()).sum();
    assert!(total <= 100 * (MAX_BYTES + 100), "{total} bytes");
}

#[test]
fn fields_of_generic_literals_and_mismatched_fields_are_named_within_the_budget() {
    for len in [4096, 4097] {
        let f = named('f', len);
        // A field missing from a generic record literal.
        let (code, msg) = only(&format!(
            "record G<T> {{ v: T, {f}: Int }}\nfn main() {{\n    let x = G {{ v: 1 }}\n}}\n"
        ));
        assert_eq!(code, "semantic:E0025");
        assert_eq!(
            msg,
            format!("missing field `{}` for record `G`", within_bytes(&f)),
            "{len}"
        );
        // A field given a value of the wrong type.
        let (_, msg) = only(&format!(
            "record R {{ {f}: Int }}\nfn main() {{\n    let x = R {{ {f}: true }}\n}}\n"
        ));
        assert_eq!(
            msg,
            format!("field `{}` expects `Int`, found `Bool`", within_bytes(&f)),
            "{len}"
        );
    }
}

#[test]
fn a_function_without_a_return_is_named_within_the_budget() {
    for len in [4096, 4097] {
        let f = named('f', len);
        let (code, msg) = only(&format!("fn {f}() -> Int {{\n}}\nfn main() {{}}\n"));
        assert_eq!(code, "semantic:E0018");
        assert_eq!(
            msg,
            format!(
                "function `{}` must return a value of type `Int` on all paths",
                within_bytes(&f)
            ),
            "{len}"
        );
    }
}
