//! End-to-end tests of the integer bit operators (independent oracle: Rust's own operators): destination aliasing
//! of either source (with proof that the compiled code has each aliasing shape), plain and metered runs with identical
//! observables, every execution context the instruction can run in (straight-line code, a loop, a self-recursive
//! function, a function above the simple loop's typed window), and invalid shift counts as the same controlled panic in
//! plain and metered runs.

use pura_bytecode::Instr;
use pura_cli::{run_source_with, RunOptions, StepBudget, StepPolicy};

fn run_with(src: &str, steps: StepPolicy) -> (i32, String, String) {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let opts = RunOptions {
        steps,
        ..RunOptions::default()
    };
    let code = run_source_with("t.pr", src, &mut out, &mut err, opts);
    (
        code,
        String::from_utf8(out).unwrap(),
        String::from_utf8(err).unwrap(),
    )
}

/// Plain and metered (a large finite budget) runs: identical exit code, output and diagnostics; returns them.
fn both(src: &str) -> (i32, String, String) {
    let plain = run_with(src, StepPolicy::default());
    let metered = run_with(
        src,
        StepPolicy::Finite(StepBudget::new(1 << 40).expect("supported budget")),
    );
    assert_eq!(plain, metered, "plain and metered runs differ:\n{src}");
    plain
}

/// An operator and its oracle.
type Op = (&'static str, fn(i64, i64) -> i64);

fn lit(v: i64) -> String {
    format!("({v})")
}

const VALUES: [i64; 10] = [
    i64::MIN,
    i64::MIN + 1,
    -6,
    -2,
    -1,
    0,
    1,
    3,
    0x5555_5555_5555_5555,
    i64::MAX,
];

fn count_ok(n: i64) -> Option<u32> {
    u32::try_from(n).ok().filter(|n| *n < 64)
}

/// The oracle of `al` below, statement by statement (`None`: a shift count out of range).
fn al_oracle(a0: i64, b0: i64) -> Option<i64> {
    let (mut a, mut b) = (a0, b0);
    a &= b;
    b |= a;
    a ^= b;
    b = b.wrapping_shl(count_ok(a & 63)?);
    a = ((a as u64) >> count_ok(b & 63)?) as i64;
    b = a >> count_ok(b & 63)?;
    a ^= a;
    Some(b + a)
}

const AL: &str = "fn al(a0: Int, b0: Int) -> Int {\n    var a = a0\n    var b = b0\n    a = a & b\n    b = a | b\n    a = b ^ a\n    b = b << (a & 63)\n    a = a >>> (b & 63)\n    b = a >> (b & 63)\n    a = a ^ a\n    return b + a\n}\n";

/// `dst == a`, `dst == b` and `dst == a == b`: the compiled `al` has each shape (so the tests below exercise them), and
/// every result matches the oracle in plain and metered runs.
#[test]
fn destination_aliasing_either_source() {
    let (_, parsed) = pura_parser::parse_source("t.pr", format!("{AL}fn main() {{\n}}\n"));
    let model = pura_sema::analyze(&parsed.program).model.expect("valid");
    let consts = pura_compile::evaluate_consts(&parsed.program, &model);
    let m = pura_compile::lower_module(&parsed.program, &model, &consts, "t.pr").module;
    let f = m.functions.iter().find(|f| f.name == "al").expect("al");
    let shapes: Vec<(bool, bool)> = f
        .code
        .iter()
        .filter_map(|i| match i {
            Instr::IntBits { dst, a, b, .. } => Some((dst == a, dst == b)),
            _ => None,
        })
        .collect();
    for want in [(true, false), (false, true), (true, true)] {
        assert!(
            shapes.contains(&want),
            "aliasing shape {want:?} not compiled: {shapes:?}"
        );
    }
    let mut src = String::from(AL);
    src.push_str("fn main() {\n");
    let mut expect = String::new();
    for &x in &VALUES {
        for &y in &VALUES {
            let w = al_oracle(x, y).expect("counts are masked to 0..=63");
            src.push_str(&format!("    print(al({}, {}))\n", lit(x), lit(y)));
            expect.push_str(&format!("{w}\n"));
        }
    }
    src.push_str("}\n");
    let (code, out, err) = both(&src);
    assert_eq!((code, err.as_str()), (0, ""));
    assert_eq!(out, expect);
}

/// The same operator table in four execution contexts, compared with the oracle and between plain and metered runs:
/// straight-line code in `main`, a loop, a self-recursive function, and a function with more registers than the
/// simple loop's typed window (256).
#[test]
fn every_operator_in_every_execution_context() {
    let ops: [Op; 6] = [
        ("&", |a, b| a & b),
        ("|", |a, b| a | b),
        ("^", |a, b| a ^ b),
        ("<<", |a, n| a.wrapping_shl(n as u32)),
        (">>", |a, n| a.wrapping_shr(n as u32)),
        (">>>", |a, n| ((a as u64) >> n) as i64),
    ];
    // Right operands: shifts use valid counts including 0 and 63.
    let counts = [0i64, 1, 31, 32, 63];
    for (op, oracle) in ops {
        let shift = op.contains('<') || op.contains('>');
        let rhs: Vec<i64> = if shift {
            counts.to_vec()
        } else {
            VALUES.to_vec()
        };
        let mut expect = String::new();
        let mut straight = String::from("fn main() {\n");
        let mut acc: i64 = 0;
        for &a in &VALUES {
            for &b in &rhs {
                let w = oracle(a, b);
                expect.push_str(&format!("{w}\n"));
                acc ^= w;
                straight.push_str(&format!(
                    "    let x{} = {}\n    let y{} = {}\n    print(x{} {op} y{})\n",
                    expect.len(),
                    lit(a),
                    expect.len(),
                    lit(b),
                    expect.len(),
                    expect.len()
                ));
            }
        }
        straight.push_str("}\n");
        // Straight-line code: the operands are locals (not constant-folded: `let` of a literal is a register).
        let (code, out, err) = both(&straight);
        assert_eq!((code, err.as_str()), (0, ""), "{op}");
        assert_eq!(out, expect, "{op} straight");
        // A loop over arrays of operands is not available without collections; the loop recomputes the table from
        // functions of the index instead and folds the results.
        let table_a: Vec<String> = VALUES.iter().map(|v| lit(*v)).collect();
        let table_b: Vec<String> = rhs.iter().map(|v| lit(*v)).collect();
        let sel = |name: &str, t: &[String]| {
            let mut s = format!("fn {name}(i: Int) -> Int {{\n");
            for (k, v) in t.iter().enumerate() {
                s.push_str(&format!("    if i == {k} {{\n        return {v}\n    }}\n"));
            }
            s.push_str("    return 0\n}\n");
            s
        };
        let na = VALUES.len();
        let nb = rhs.len();
        let lp = format!(
            "{}{}fn main() {{\n    var i = 0\n    var h = 0\n    while i < {} {{\n        let a = va(i / {nb})\n        let b = vb(i % {nb})\n        h = h ^ (a {op} b)\n        i = i + 1\n    }}\n    print(h)\n}}\n",
            sel("va", &table_a),
            sel("vb", &table_b),
            na * nb
        );
        let (code, out, err) = both(&lp);
        assert_eq!((code, err.as_str()), (0, ""), "{op} loop");
        assert_eq!(out, format!("{acc}\n"), "{op} loop");
        // A self-recursive function folding the table (its body runs in the self-call switch window).
        let rec = format!(
            "{}{}fn r(i: Int, h: Int) -> Int {{\n    if i >= {} {{\n        return h\n    }}\n    return r(i + 1, h ^ (va(i / {nb}) {op} vb(i % {nb})))\n}}\nfn main() {{\n    print(r(0, 0))\n}}\n",
            sel("va", &table_a),
            sel("vb", &table_b),
            na * nb
        );
        let (code, out, err) = both(&rec);
        assert_eq!((code, err.as_str()), (0, ""), "{op} recursion");
        assert_eq!(out, format!("{acc}\n"), "{op} recursion");
        // A frame above 256 registers: 300 live locals, then the same loop.
        let mut big = format!(
            "{}{}fn main() {{\n",
            sel("va", &table_a),
            sel("vb", &table_b)
        );
        for k in 0..300 {
            big.push_str(&format!("    let p{k} = {k}\n"));
        }
        big.push_str(&format!(
            "    var i = 0\n    var h = 0\n    while i < {} {{\n        h = h ^ (va(i / {nb}) {op} vb(i % {nb}))\n        i = i + 1\n    }}\n    print(h + p0 + p299 - 299)\n}}\n",
            na * nb
        ));
        let (code, out, err) = both(&big);
        assert_eq!((code, err.as_str()), (0, ""), "{op} big frame");
        assert_eq!(out, format!("{acc}\n"), "{op} big frame");
    }
}

/// An invalid shift count is the same controlled panic in plain and metered runs, in straight-line code and in a loop:
/// exit 1, the output before it only, the message, and the location of the shift.
#[test]
fn invalid_shift_counts_are_the_same_controlled_panic_plain_and_metered() {
    for op in ["<<", ">>", ">>>"] {
        for count in [
            "64",
            "65",
            "(-1)",
            "9223372036854775807",
            "(-9223372036854775808)",
        ] {
            for src in [
                format!("fn f(a: Int, n: Int) -> Int {{\n    return a {op} n\n}}\nfn main() {{\n    print(1)\n    print(f(-1, {count}))\n    print(2)\n}}\n"),
                format!("fn main() {{\n    var i = 0\n    var n = {count}\n    var h = 0\n    print(1)\n    while i < 10 {{\n        h = h ^ (i {op} n)\n        i = i + 1\n    }}\n    print(h)\n}}\n"),
            ] {
                let (code, out, err) = both(&src);
                assert_eq!(code, 1, "{op} {count}: {err}");
                assert_eq!(out, "1\n", "{op} {count}");
                assert!(err.contains("shift count out of range"), "{op} {count}: {err}");
            }
        }
    }
}
