//! The `pura` command-line binary (M0.4). Usage: `pura run <file.pr>`.
//!
//! Reads the source file, runs the full pipeline + VM, writes program output to stdout and
//! diagnostics to stderr, and exits with `0` on success or a non-zero code on failure.

use std::io::Write;
use std::process::ExitCode;

use pura_cli::{exit, run_source};

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    let code = real_main(&args);
    ExitCode::from(u8::try_from(code).unwrap_or(1))
}

fn real_main(args: &[String]) -> i32 {
    let mut stdout = std::io::stdout().lock();
    let mut stderr = std::io::stderr().lock();

    // Usage: `pura run <file.pr>`. `.pr` is the official source extension.
    match args.get(1).map(String::as_str) {
        Some("run") => {}
        _ => {
            let _ = writeln!(stderr, "usage: pura run <file.pr>");
            return exit::USAGE;
        }
    }
    let Some(path) = args.get(2) else {
        let _ = writeln!(stderr, "usage: pura run <file.pr>");
        return exit::USAGE;
    };

    let bytes = match std::fs::read(path) {
        Ok(b) => b,
        Err(e) => {
            let _ = writeln!(stderr, "error: cannot read `{path}`: {e}");
            return exit::INPUT_ERROR;
        }
    };
    let src = match String::from_utf8(bytes) {
        Ok(s) => s,
        Err(_) => {
            let _ = writeln!(stderr, "error: `{path}` is not valid UTF-8");
            return exit::INPUT_ERROR;
        }
    };

    // `run_source` owns output finalization (it flushes `stdout` and reports a flush failure via a
    // non-zero exit code), so no separate flush is needed here.
    run_source(path, &src, &mut stdout, &mut stderr)
}
