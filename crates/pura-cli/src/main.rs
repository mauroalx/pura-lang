//! The `pura` command-line binary. Usage: `pura run <file.pr> [--package-root DIR] [--root ALIAS=DIR]...`.
//!
//! Reads the program through the Linux source provider (the entry file and every imported module), runs the full
//! pipeline + VM, writes program output to stdout and diagnostics to stderr, and exits with `0` on success or a
//! non-zero code on failure.

use std::io::Write;
use std::process::ExitCode;

use pura_cli::{exit, run_path_with, RunArgs, RunOptions};

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    let code = real_main(&args);
    ExitCode::from(u8::try_from(code).unwrap_or(1))
}

fn real_main(args: &[String]) -> i32 {
    let mut stdout = std::io::stdout().lock();
    let mut stderr = std::io::stderr().lock();
    let Some(run_args) = parse_args(args) else {
        let _ = writeln!(
            stderr,
            "usage: pura run <file.pr> [--package-root DIR] [--root ALIAS=DIR]..."
        );
        return exit::USAGE;
    };
    // `run_path_with` owns output finalization (it flushes `stdout` and reports a flush failure via a
    // non-zero exit code), so no separate flush is needed here.
    run_path_with(&run_args, &mut stdout, &mut stderr, RunOptions::default())
}

/// `pura run <file.pr> [--package-root DIR] [--root ALIAS=DIR]...`. `.pr` is the official source extension.
fn parse_args(args: &[String]) -> Option<RunArgs> {
    if args.get(1).map(String::as_str) != Some("run") {
        return None;
    }
    let mut out = RunArgs::default();
    let mut path = None;
    let mut rest = args.iter().skip(2);
    while let Some(a) = rest.next() {
        match a.as_str() {
            "--package-root" => out.package_root = Some(rest.next()?.clone()),
            "--root" => {
                let (alias, dir) = rest.next()?.split_once('=')?;
                out.roots.push((alias.to_string(), dir.to_string()));
            }
            _ if path.is_none() => path = Some(a.clone()),
            _ => return None,
        }
    }
    out.path = path?;
    Some(out)
}
