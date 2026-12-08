//! End-to-end CLI demonstrations (M0.4 Batch 3, step 9). Real `.pr` programs are run through the
//! whole pipeline + VM via `run_source`, with **independent** expectations for stdout, stderr, and
//! the exit code. Results are **observed** (the VM actually executes them), distinct from the
//! hand-authored expected values. The normative language syntax and `main` signature are unchanged.

use pura_cli::{exit, run_source};

/// Runs a program, returning (stdout, stderr, exit_code).
fn run(src: &str) -> (String, String, i32) {
    let mut out: Vec<u8> = Vec::new();
    let mut err: Vec<u8> = Vec::new();
    let code = run_source("prog.pr", src, &mut out, &mut err);
    (
        String::from_utf8(out).unwrap(),
        String::from_utf8(err).unwrap(),
        code,
    )
}

fn ok_stdout(src: &str, expected_stdout: &str) {
    let (out, err, code) = run(src);
    assert_eq!(code, exit::SUCCESS, "stderr: {err}");
    assert_eq!(out, expected_stdout);
    assert!(err.is_empty(), "unexpected stderr: {err}");
}

#[test]
fn hello_world() {
    ok_stdout("fn main() { print(\"Hello, World!\") }", "Hello, World!\n");
}

#[test]
fn arithmetic() {
    ok_stdout("fn main() { print(1 + 2 * 3) }", "7\n");
}

#[test]
fn functions_and_calls() {
    ok_stdout(
        "fn add(a: Int, b: Int) -> Int { return a + b }\nfn main() { print(add(2, 3)) }",
        "5\n",
    );
}

#[test]
fn conditionals() {
    ok_stdout(
        "fn main() { if 1 < 2 { print(\"yes\") } else { print(\"no\") } }",
        "yes\n",
    );
}

#[test]
fn loops() {
    ok_stdout(
        "fn main() {\n  var i = 0\n  while i < 3 {\n    print(i)\n    i = i + 1\n  }\n}",
        "0\n1\n2\n",
    );
}

#[test]
fn fibonacci_20() {
    ok_stdout(
        "fn fib(n: Int) -> Int {\n  if n < 2 { return n }\n  return fib(n - 1) + fib(n - 2)\n}\nfn main() { print(fib(20)) }",
        "6765\n",
    );
}

#[test]
fn factorial_10() {
    ok_stdout(
        "fn fact(n: Int) -> Int {\n  if n < 2 { return 1 }\n  return n * fact(n - 1)\n}\nfn main() { print(fact(10)) }",
        "3628800\n",
    );
}

#[test]
fn gcd_48_18() {
    ok_stdout(
        "fn gcd(a: Int, b: Int) -> Int {\n  if b == 0 { return a }\n  return gcd(b, a % b)\n}\nfn main() { print(gcd(48, 18)) }",
        "6\n",
    );
}

#[test]
fn sum_0_to_999999() {
    ok_stdout(
        "fn main() {\n  var s = 0\n  var i = 0\n  while i < 1000000 {\n    s = s + i\n    i = i + 1\n  }\n  print(s)\n}",
        "499999500000\n",
    );
}

#[test]
fn utf8_strings() {
    ok_stdout("fn main() { print(\"héllo 日本 🦀\") }", "héllo 日本 🦀\n");
}

#[test]
fn short_circuit_avoids_runtime_error() {
    // `false && (1/0 == 0)` short-circuits → the division is not executed → no runtime error.
    ok_stdout(
        "fn main() { if false && (1 / 0 == 0) { print(\"bad\") } else { print(\"ok\") } }",
        "ok\n",
    );
}

// ---- controlled errors: non-zero exit, diagnostic on stderr ----------------------------

#[test]
fn runtime_division_by_zero_reports_on_stderr() {
    let (out, err, code) = run("fn f(a: Int) -> Int { return a / 0 }\nfn main() { let x = f(1) }");
    assert_eq!(code, exit::RUNTIME_ERROR);
    assert!(out.is_empty(), "stdout should be empty, got: {out}");
    assert!(err.contains("division by zero"), "stderr: {err}");
    assert!(
        err.contains("-->"),
        "stderr should carry a source location: {err}"
    );
}

#[test]
fn runtime_integer_overflow_reports_on_stderr() {
    let (_out, err, code) = run("fn main() { let x = 9223372036854775807 + 1 }");
    assert_eq!(code, exit::RUNTIME_ERROR);
    assert!(err.contains("integer overflow"), "stderr: {err}");
}

#[test]
fn syntax_error_is_a_compile_error() {
    let (out, err, code) = run("fn main() { let x = }");
    assert_eq!(code, exit::COMPILE_ERROR);
    assert!(out.is_empty());
    assert!(err.contains("syntax"), "stderr: {err}");
}

#[test]
fn semantic_error_is_a_compile_error() {
    let (_out, err, code) = run("fn main() { let x = y }");
    assert_eq!(code, exit::COMPILE_ERROR);
    assert!(err.contains("semantic"), "stderr: {err}");
}

#[test]
fn output_finalization_failure_is_not_a_silent_success_r13() {
    use std::io::Write;
    // A writer that accepts writes but fails to flush → the CLI must report it and exit non-zero,
    // never a silent success.
    struct FlushFails {
        buf: Vec<u8>,
    }
    impl Write for FlushFails {
        fn write(&mut self, b: &[u8]) -> std::io::Result<usize> {
            self.buf.extend_from_slice(b);
            Ok(b.len())
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Err(std::io::Error::other("flush failed"))
        }
    }
    let mut out = FlushFails { buf: Vec::new() };
    let mut err: Vec<u8> = Vec::new();
    let code = run_source("prog.pr", "fn main() { print(\"x\") }", &mut out, &mut err);
    assert_eq!(code, exit::OUTPUT_ERROR);
    assert_eq!(
        out.buf, b"x\n",
        "the output was written before the flush failed"
    );
    assert!(String::from_utf8_lossy(&err).contains("finalize output"));
}

#[test]
fn warnings_do_not_block_execution() {
    // Unreachable code after a return is a non-blocking warning (E0019); the program still runs, with the same
    // stdout and exit status, and the warning is reported on stderr.
    let (out, err, code) =
        run("fn f() -> Int { return 1\n  print(\"unreachable\") }\nfn main() { print(f()) }");
    assert_eq!(code, exit::SUCCESS, "stderr: {err}");
    assert_eq!(out, "1\n");
    assert!(err.contains("E0019"), "the warning is reported: {err}");
}
