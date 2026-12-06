//! The format-v5 bytecode seed corpus for the `decode`, `verify` and `exec` fuzz targets: a fixed list of
//! public conformance programs, compiled with the production pipeline and encoded. Generation is
//! deterministic (the compiler is), so the corpus is reproduced from source instead of being stored as
//! binary files. Shared by the `fuzz_seeds` example (which writes the files) and its integration test.

use std::path::{Path, PathBuf};

/// Conformance programs (relative to the repository root) compiled into the corpus, in output order. The
/// generic runtime programs that compile — the positive ones, the prohibited-growth module (rejected by
/// the verifier) and the generic entry point (refused at run time) — three non-generic programs, and the
/// function-value programs (function types, closed function-type entries, `MakeFunc`, `CallIndirect`).
pub const PROGRAMS: &[&str] = &[
    "conformance/runtime/eq_record.pr",
    "conformance/runtime/factorial.pr",
    "conformance/runtime/fn_cross_feature.pr",
    "conformance/runtime/fn_lexical_resolution.pr",
    "conformance/runtime/fn_postfix_chain.pr",
    "conformance/runtime/fn_value_identity_generic.pr",
    "conformance/runtime/fn_values_and_indirect_calls.pr",
    "conformance/runtime/generic_activation_isolation.pr",
    "conformance/runtime/generic_bounds_ops.pr",
    "conformance/runtime/generic_cross_feature.pr",
    "conformance/runtime/generic_entry_point_unsupported.pr",
    "conformance/runtime/generic_enum_match.pr",
    "conformance/runtime/generic_fn_calls.pr",
    "conformance/runtime/generic_multi_param.pr",
    "conformance/runtime/generic_mutation_inference.pr",
    "conformance/runtime/generic_printable.pr",
    "conformance/runtime/generic_prohibited_growth.pr",
    "conformance/runtime/generic_record_basic.pr",
    "conformance/runtime/match_nested.pr",
];

/// The repository root (two levels above this crate).
pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .expect("crate lives two levels below the repository root")
        .to_path_buf()
}

/// Seed file name for a program path: `v5_<file stem>.bc`.
pub fn seed_name(program: &str) -> String {
    let stem = Path::new(program)
        .file_stem()
        .and_then(|s| s.to_str())
        .expect("program path has a UTF-8 file stem");
    format!("v5_{stem}.bc")
}

/// Compiles one program to encoded bytecode. The module is named by its file name only, so the bytes do
/// not depend on where the repository is checked out.
pub fn compile_seed(program: &str) -> Result<Vec<u8>, String> {
    let path = repo_root().join(program);
    let src = std::fs::read_to_string(&path).map_err(|e| format!("{program}: {e}"))?;
    let name = Path::new(program)
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or_else(|| format!("{program}: no file name"))?;
    let (_, parsed) = pura_parser::parse_source(name, &src);
    if parsed.diagnostics.has_errors() {
        return Err(format!("{program}: parse errors"));
    }
    let model = pura_sema::analyze(&parsed.program)
        .model
        .ok_or_else(|| format!("{program}: semantic errors"))?;
    let consts = pura_compile::evaluate_consts(&parsed.program, &model);
    let low = pura_compile::lower_module(&parsed.program, &model, &consts, name);
    if low.diagnostics.has_errors() {
        return Err(format!("{program}: lowering errors"));
    }
    pura_bytecode::encode(&low.module).map_err(|e| format!("{program}: encode: {e:?}"))
}

/// The whole corpus, as `(seed file name, bytes)` in [`PROGRAMS`] order.
pub fn generate() -> Result<Vec<(String, Vec<u8>)>, String> {
    PROGRAMS
        .iter()
        .map(|p| Ok((seed_name(p), compile_seed(p)?)))
        .collect()
}
