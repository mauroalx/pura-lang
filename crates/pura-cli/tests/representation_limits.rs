//! Member counts at the bytecode's 16-bit limit: enum variants, variant payloads, record fields and parameters.
//!
//! The bytecode stores each of these counts in a 16-bit field, so 65,535 is the largest count that still encodes and
//! decodes. A declaration with more members is rejected with `semantic:E0053` before it is registered; at the limit,
//! the highest member is distinct from every other one (no truncated tag can alias it), the program runs directly and
//! through the command line, and its encoded bytecode loads.
use std::path::PathBuf;

use pura_cli::{compile_path_to_bytecode, exit, run_source, RunArgs, RunOptions};

const LIMIT: usize = 65_535;

fn run(src: &str) -> (i32, String, String) {
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let code = run_source("main.pr", src, &mut out, &mut err);
    (
        code,
        String::from_utf8(out).unwrap(),
        String::from_utf8(err).unwrap(),
    )
}

fn temp_entry(tag: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("pura-repr-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("main.pr");
    std::fs::write(&file, src).unwrap();
    file
}

fn variants(n: usize) -> String {
    (0..n)
        .map(|i| format!("V{i}"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// An enum of `n` payload-free variants, a value of its last variant, comparisons and matches.
fn enum_program(n: usize) -> String {
    let last = n - 1;
    format!(
        "enum Big {{ {} }}\nfn main() {{\n    let x = Big::V{last}\n    let y = Big::V0\n    \
         print(x == Big::V{last}, x == y, x != y)\n    match x {{\n        V{last} => print(\"last\"),\n        \
         _ => print(\"other\"),\n    }}\n    match y {{\n        V0 => print(\"first\"),\n        \
         _ => print(\"other\"),\n    }}\n}}\n",
        variants(n)
    )
}

#[test]
fn the_most_encodable_variants_stay_distinct_run_and_round_trip() {
    let src = enum_program(LIMIT);
    // Direct (in-memory) execution: the highest variant (tag 65,534) is equal only to itself.
    let (code, out, err) = run(&src);
    assert_eq!(code, exit::SUCCESS, "{err}");
    assert_eq!(out, "true false true\nlast\nfirst\n");
    // Command-line execution.
    let file = temp_entry("cli", &src);
    let o = std::process::Command::new(env!("CARGO_BIN_EXE_pura"))
        .arg("run")
        .arg(&file)
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    assert_eq!(
        String::from_utf8_lossy(&o.stdout),
        "true false true\nlast\nfirst\n"
    );
    // The encoded module loads, and its enum keeps all 65,535 variants.
    let bytes = compile_path_to_bytecode(
        &RunArgs {
            path: file.clone(),
            ..RunArgs::default()
        },
        RunOptions::default(),
    )
    .expect("encodable at the limit");
    let module = pura_bytecode::decode(&bytes).expect("decodes at the limit");
    let counts: Vec<usize> = module
        .type_defs
        .iter()
        .filter_map(|t| match t {
            pura_bytecode::TypeDef::Enum { variants, .. } => Some(variants.len()),
            _ => None,
        })
        .collect();
    assert!(counts.contains(&LIMIT), "{counts:?}");
    let _ = std::fs::remove_dir_all(file.parent().unwrap());
}

#[test]
fn one_variant_more_is_rejected_before_any_tag_could_alias() {
    // 65,536 variants still have distinct 16-bit tags but no longer encode; 65,537 (the original reproduction) would
    // alias the last variant with `V0`. Both are compile errors now, and nothing runs.
    for n in [LIMIT + 1, LIMIT + 2] {
        let (code, out, err) = run(&enum_program(n));
        assert_eq!(code, exit::COMPILE_ERROR, "{n}: {out}");
        assert_eq!(out, "", "{n}");
        assert!(err.contains("E0053"), "{n}: {err}");
        assert!(err.contains(&format!("has {n} variants")), "{n}: {err}");
    }
}

#[test]
fn exhaustiveness_is_exact_at_the_limit() {
    // Every variant covered: compiles and selects the highest one.
    let arms: String = (0..LIMIT)
        .map(|i| format!("        V{i} => {i},\n"))
        .collect();
    let full = format!(
        "enum Big {{ {} }}\nfn main() {{\n    let x = Big::V{}\n    let k = match x {{\n{arms}    }}\n    print(k)\n}}\n",
        variants(LIMIT),
        LIMIT - 1
    );
    let (code, out, err) = run(&full);
    assert_eq!(code, exit::SUCCESS, "{err}");
    assert_eq!(out, format!("{}\n", LIMIT - 1));
    // The highest variant left out: non-exhaustive, never silently covered by a truncated tag.
    let partial_arms: String = (0..LIMIT - 1)
        .map(|i| format!("        V{i} => {i},\n"))
        .collect();
    let partial = format!(
        "enum Big {{ {} }}\nfn main() {{\n    let x = Big::V0\n    let k = match x {{\n{partial_arms}    }}\n    print(k)\n}}\n",
        variants(LIMIT)
    );
    let (code, _, err) = run(&partial);
    assert_eq!(code, exit::COMPILE_ERROR);
    assert!(err.contains("E0028"), "non-exhaustive: {err}");
    assert!(!err.contains("E0053") && !err.contains("E0054"), "{err}");
}

#[test]
fn an_exhaustiveness_check_over_its_work_budget_is_rejected_not_assumed() {
    // Every variant covered, plus 64 wildcard arms: each variant's specialization keeps every wildcard row, so the
    // check would examine about 65,535 × 65 rows — more than the per-match budget (2^22). The match is rejected
    // (`E0054`) instead of being treated as exhaustive or checked without bound.
    let arms: String = (0..LIMIT)
        .map(|i| format!("        V{i} => {i},\n"))
        .chain((0..64).map(|_| "        _ => 0,\n".to_string()))
        .collect();
    let src = format!(
        "enum Big {{ {} }}\nfn main() {{\n    let x = Big::V0\n    let k = match x {{\n{arms}    }}\n    print(k)\n}}\n",
        variants(LIMIT)
    );
    let (code, out, err) = run(&src);
    assert_eq!(code, exit::COMPILE_ERROR, "{out}");
    assert!(err.contains("E0054"), "{err}");
    assert!(!err.contains("E0028"), "{err}");
    // Fewer wildcard arms keep the same match within the budget: it compiles and runs.
    let arms: String = (0..LIMIT)
        .map(|i| format!("        V{i} => {i},\n"))
        .chain((0..8).map(|_| "        _ => 0,\n".to_string()))
        .collect();
    let src = format!(
        "enum Big {{ {} }}\nfn main() {{\n    let x = Big::V7\n    let k = match x {{\n{arms}    }}\n    print(k)\n}}\n",
        variants(LIMIT)
    );
    let (code, out, err) = run(&src);
    assert_eq!(code, exit::SUCCESS, "{err}");
    assert_eq!(out, "7\n");
}

#[test]
fn generic_enums_have_the_same_limit() {
    let gen = |n: usize| {
        let mut vs = vec!["V0(T)".to_string()];
        vs.extend((1..n).map(|i| format!("V{i}")));
        format!(
            "enum G<T> {{ {} }}\nfn main() {{\n    let x = G::<Int>::V{}\n    let y = G::V0(7)\n    print(x == y)\n    \
             match y {{\n        V0(v) => print(v),\n        _ => print(\"other\"),\n    }}\n}}\n",
            vs.join(", "),
            n - 1
        )
    };
    let (code, out, err) = run(&gen(LIMIT));
    assert_eq!(code, exit::SUCCESS, "{err}");
    assert_eq!(out, "false\n7\n");
    let (code, _, err) = run(&gen(LIMIT + 1));
    assert_eq!(code, exit::COMPILE_ERROR);
    assert!(
        err.contains("E0053") && err.contains("has 65536 variants"),
        "{err}"
    );
}

#[test]
fn payloads_fields_and_parameters_have_the_same_limit() {
    let many = |n: usize, f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<Vec<_>>().join(", ");
    let cases = [
        (
            format!(
                "enum E {{ A({}) }}\nfn main() {{}}\n",
                many(LIMIT + 1, &|_| "Bool".into())
            ),
            "has 65536 payloads",
        ),
        (
            format!(
                "record R {{ {} }}\nfn main() {{}}\n",
                many(LIMIT + 1, &|i| format!("f{i}: Bool"))
            ),
            "has 65536 fields",
        ),
        (
            format!(
                "fn f({}) {{}}\nfn main() {{}}\n",
                many(LIMIT + 1, &|i| format!("p{i}: Bool"))
            ),
            "has 65536 parameters",
        ),
        (
            format!(
                "fn main() {{\n    let g = fn({}) {{}}\n}}\n",
                many(LIMIT + 1, &|i| format!("p{i}: Bool"))
            ),
            "a closure has 65536 parameters",
        ),
    ];
    for (src, message) in cases {
        let (code, out, err) = run(&src);
        assert_eq!(code, exit::COMPILE_ERROR, "{message}");
        assert_eq!(out, "");
        assert!(
            err.contains("E0053") && err.contains(message),
            "{message}: {err}"
        );
    }
    // At the limit, a record's fields are accepted (the type-expression budget is the other bound that applies).
    let (code, out, err) = run(&format!(
        "record R {{ {} }}\nfn main() {{\n    print(1)\n}}\n",
        many(LIMIT, &|i| format!("f{i}: Bool"))
    ));
    assert_eq!(code, exit::SUCCESS, "{err}");
    assert_eq!(out, "1\n");
}
