//! Bitwise operators and shifts end to end: results over the `Int` extremes against an independent oracle (Rust's own
//! operators), agreement between constant evaluation and execution on every case, controlled panics for an invalid
//! shift count at run time and a compile-time error for one in a constant, the type rules, and the instruction the
//! compiler emits (one `IntBits` per operator; `~x` is `x ^ -1`, with no unary opcode).

use pura_bytecode::{Const, Instr, IntBitsOp};
use pura_cli::{run_source_with, RunOptions};

fn run(src: &str) -> (i32, String, String) {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_source_with("t.pr", src, &mut out, &mut err, RunOptions::default());
    (
        code,
        String::from_utf8(out).unwrap(),
        String::from_utf8(err).unwrap(),
    )
}

fn ok(src: &str) -> String {
    let (code, out, err) = run(src);
    assert_eq!((code, err.as_str()), (0, ""), "{src}");
    out
}

/// An `Int` as Pura source (`i64::MIN` has no positive literal; it is written `-9223372036854775808`).
fn lit(v: i64) -> String {
    format!("({v})")
}

const VALUES: [i64; 9] = [
    i64::MIN,
    i64::MIN + 1,
    -2,
    -1,
    0,
    1,
    2,
    i64::MAX - 1,
    i64::MAX,
];
const COUNTS: [i64; 7] = [0, 1, 2, 31, 32, 62, 63];

/// The oracle: Rust's operators, never the implementation's shared function.
fn oracle(op: &str, a: i64, b: i64) -> Option<i64> {
    let n = u32::try_from(b).ok().filter(|n| *n < 64);
    match op {
        "&" => Some(a & b),
        "|" => Some(a | b),
        "^" => Some(a ^ b),
        "<<" => n.map(|n| a.wrapping_shl(n)),
        ">>" => n.map(|n| a.wrapping_shr(n)),
        ">>>" => n.map(|n| (a as u64).wrapping_shr(n) as i64),
        _ => unreachable!(),
    }
}

fn cases() -> Vec<(&'static str, i64, i64)> {
    let mut v = Vec::new();
    for op in ["&", "|", "^"] {
        for a in VALUES {
            for b in VALUES {
                v.push((op, a, b));
            }
        }
    }
    for op in ["<<", ">>", ">>>"] {
        for a in VALUES {
            for b in COUNTS {
                v.push((op, a, b));
            }
        }
    }
    v
}

/// Every case is evaluated three ways — a `const` (constant evaluation), a call whose operands are parameters
/// (execution), and the same operator on literal operands in `main` (execution: the compiler does not fold ordinary
/// expressions) — and all three print the oracle's value.
#[test]
fn constant_evaluation_and_execution_agree_with_the_oracle_on_the_extremes() {
    let cases = cases();
    let mut src = String::new();
    for (name, op) in [
        ("band", "&"),
        ("bor", "|"),
        ("bxor", "^"),
        ("shl", "<<"),
        ("shr", ">>"),
        ("ushr", ">>>"),
    ] {
        src.push_str(&format!(
            "fn {name}(a: Int, b: Int) -> Int {{\n    return a {op} b\n}}\n"
        ));
    }
    for (i, (op, a, b)) in cases.iter().enumerate() {
        src.push_str(&format!("const K{i} = {} {op} {}\n", lit(*a), lit(*b)));
    }
    src.push_str("fn main() {\n");
    let mut want = String::new();
    for (i, (op, a, b)) in cases.iter().enumerate() {
        let f = match *op {
            "&" => "band",
            "|" => "bor",
            "^" => "bxor",
            "<<" => "shl",
            ">>" => "shr",
            _ => "ushr",
        };
        src.push_str(&format!(
            "    print(K{i})\n    print({f}({}, {}))\n    print({} {op} {})\n",
            lit(*a),
            lit(*b),
            lit(*a),
            lit(*b)
        ));
        let w = oracle(op, *a, *b).expect("in-range count");
        want.push_str(&format!("{w}\n{w}\n{w}\n"));
    }
    src.push_str("}\n");
    assert_eq!(ok(&src), want);
}

#[test]
fn complement_is_xor_with_minus_one_in_constants_and_at_run_time() {
    let mut src = String::from("fn c(a: Int) -> Int {\n    return ~a\n}\n");
    for (i, a) in VALUES.iter().enumerate() {
        src.push_str(&format!("const N{i} = ~{}\n", lit(*a)));
    }
    src.push_str("fn main() {\n");
    let mut want = String::new();
    for (i, a) in VALUES.iter().enumerate() {
        src.push_str(&format!("    print(N{i})\n    print(c({}))\n", lit(*a)));
        want.push_str(&format!("{}\n{}\n", !a, !a));
    }
    src.push_str("}\n");
    assert_eq!(ok(&src), want);
}

#[test]
fn arithmetic_and_logical_right_shifts_differ_on_negative_operands() {
    assert_eq!(
        ok("fn main() {\n    let x = -16\n    print(x >> 2)\n    print(x >>> 2)\n    print(x >>> 60)\n    print(16 >> 2)\n    print(16 >>> 2)\n}\n"),
        format!("-4\n{}\n15\n4\n4\n", (-16i64 as u64 >> 2) as i64)
    );
}

#[test]
fn precedence_matches_the_documented_table_at_run_time() {
    // `1 + 2 << 3` = `(1 + 2) << 3`; `x & 1 == 0` = `(x & 1) == 0`; `a | b ^ c & d` = `a | (b ^ (c & d))`.
    assert_eq!(
        ok("fn main() {\n    let x = 6\n    let a = 1\n    let b = 6\n    let c = 12\n    let d = 10\n    print(1 + 2 << 3)\n    print(x & 1 == 0)\n    print(a | b ^ c & d)\n    print(~x & 0xF)\n    print(-x >> 1)\n}\n"),
        format!(
            "{}\n{}\n{}\n{}\n{}\n",
            (1 + 2) << 3,
            (6 & 1) == 0,
            1 | (6 ^ (12 & 10)),
            !6 & 0xF,
            -6 >> 1
        )
    );
}

/// An out-of-range count at run time is a controlled panic with its own message, for every shift and every kind of
/// invalid count (the count is never masked to its low six bits).
#[test]
fn an_invalid_shift_count_at_run_time_is_a_controlled_panic() {
    for op in ["<<", ">>", ">>>"] {
        for count in [
            "64",
            "65",
            "(-1)",
            "9223372036854775807",
            "(-9223372036854775808)",
        ] {
            let src = format!(
                "fn f(a: Int, n: Int) -> Int {{\n    return a {op} n\n}}\nfn main() {{\n    print(1)\n    print(f(1, {count}))\n    print(2)\n}}\n"
            );
            let (code, out, err) = run(&src);
            assert_eq!(code, 1, "{op} {count}: {err}");
            assert_eq!(out, "1\n", "{op} {count}: nothing after the panic runs");
            assert!(
                err.contains("shift count out of range"),
                "{op} {count}: {err}"
            );
            assert!(
                err.contains("t.pr:2:"),
                "{op} {count}: located at the shift: {err}"
            );
        }
    }
    // The boundary itself is valid.
    assert_eq!(
        ok("fn f(a: Int, n: Int) -> Int {\n    return a << n\n}\nfn main() {\n    print(f(1, 63))\n    print(f(1, 0))\n}\n"),
        format!("{}\n1\n", i64::MIN)
    );
}

/// An out-of-range count in a constant is a compile-time error (`semantic:E0065`), like a constant division by zero, and
/// nothing runs.
#[test]
fn an_invalid_shift_count_in_a_constant_is_a_compile_time_error() {
    for op in ["<<", ">>", ">>>"] {
        for count in [
            "64",
            "(-1)",
            "9223372036854775807",
            "(-9223372036854775808)",
        ] {
            let (code, out, err) = run(&format!(
                "const K = 1 {op} {count}\nfn main() {{\n    print(K)\n}}\n"
            ));
            assert_eq!((code, out.as_str()), (2, ""), "{op} {count}: {err}");
            assert!(err.contains("E0065"), "{op} {count}: {err}");
        }
    }
    // The count is evaluated like any constant operand.
    let (code, _, err) = run("const N = 60 + 4\nconst K = 1 << N\nfn main() {\n    print(K)\n}\n");
    assert_eq!(code, 2, "{err}");
    assert!(err.contains("E0065"), "{err}");
    assert_eq!(
        ok("const N = 60 + 3\nconst K = 1 << N\nconst M = K >>> N\nfn main() {\n    print(K)\n    print(M)\n}\n"),
        format!("{}\n1\n", i64::MIN)
    );
}

/// The operators are defined on `Int` only: `Float`, `Bool` and `String` operands are type errors (`semantic:E0016`),
/// and the logical operators keep their meaning.
#[test]
fn bitwise_operators_apply_to_int_only() {
    for e in [
        "1.0 & 2.0",
        "true | false",
        "true ^ true",
        "\"a\" & \"b\"",
        "1 << 1.0",
        "1.0 >> 1",
        "1 >>> true",
        "~true",
        "~1.5",
    ] {
        let (code, _, err) = run(&format!("fn main() {{\n    let v = {e}\n}}\n"));
        assert_eq!(code, 2, "{e}: {err}");
        assert!(err.contains("E0016"), "{e}: {err}");
    }
    assert_eq!(
        ok("fn main() {\n    print(true && false || true)\n    print(!false && true)\n}\n"),
        "true\ntrue\n"
    );
}

/// The compiler emits exactly one `IntBits` per operator with the matching sub-operation, and `~x` as `IntBits Xor`
/// with the constant `-1` (no unary opcode exists).
#[test]
fn each_operator_lowers_to_one_int_bits_instruction() {
    let src = "fn f(a: Int, b: Int) -> Int {\n    return ((((a & b) | b) ^ a) << b) >> (a >>> ~b)\n}\nfn main() {\n    print(f(1, 2))\n}\n";
    let (_, parsed) = pura_parser::parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors());
    let a = pura_sema::analyze(&parsed.program);
    let model = a.model.expect("valid");
    let consts = pura_compile::evaluate_consts(&parsed.program, &model);
    let low = pura_compile::lower_module(&parsed.program, &model, &consts, "t.pr");
    assert!(!low.diagnostics.has_errors());
    let m = low.module;
    let f = m.functions.iter().find(|f| f.name == "f").expect("f");
    let ops: Vec<IntBitsOp> = f
        .code
        .iter()
        .filter_map(|i| match i {
            Instr::IntBits { op, .. } => Some(*op),
            _ => None,
        })
        .collect();
    assert_eq!(
        ops,
        vec![
            IntBitsOp::And,
            IntBitsOp::Or,
            IntBitsOp::Xor,
            IntBitsOp::Shl,
            IntBitsOp::Xor,
            IntBitsOp::UShr,
            IntBitsOp::Shr
        ]
    );
    // The complement's second operand is the constant -1, loaded right before it.
    let complement = f
        .code
        .windows(2)
        .find_map(|w| match (&w[0], &w[1]) {
            (
                Instr::LoadConst { dst, k },
                Instr::IntBits {
                    op: IntBitsOp::Xor,
                    b,
                    ..
                },
            ) if b == dst => Some(m.consts.get(*k).cloned()),
            _ => None,
        })
        .expect("a LoadConst feeding the complement's xor");
    assert_eq!(complement, Some(Const::Int(-1)));
    assert!(!f
        .code
        .iter()
        .any(|i| matches!(i, Instr::NegInt { .. } | Instr::Not { .. })));
}
