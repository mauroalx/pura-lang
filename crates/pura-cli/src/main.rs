//! The `pura` command-line binary. Usage: `pura run <file.pr> [--package-root DIR] [--root ALIAS=DIR]...`.
//!
//! Reads the program through the Linux source provider (the entry file and every imported module), runs the full
//! pipeline + VM, writes program output to stdout and diagnostics to stderr, and exits with `0` on success or a
//! non-zero code on failure.

use std::io::Write;
use std::process::ExitCode;

use pura_cli::{exit, run_path_with, RunArgs, RunOptions, StepPolicy, MAX_STEP_BUDGET};

fn main() -> ExitCode {
    // Arguments are taken as the operating system gives them: a path need not be valid UTF-8.
    let args: Vec<std::ffi::OsString> = std::env::args_os().collect();
    let code = real_main(&args);
    ExitCode::from(u8::try_from(code).unwrap_or(1))
}

fn real_main(args: &[std::ffi::OsString]) -> i32 {
    let mut stdout = std::io::stdout().lock();
    let mut stderr = std::io::stderr().lock();
    let Some((run_args, options)) = parse_args(args) else {
        let _ = writeln!(
            stderr,
            "usage: pura run <file.pr> [--package-root DIR] [--root ALIAS=DIR]... [--max-steps N]\n\
             --max-steps N: stop after N execution steps (0 to {MAX_STEP_BUDGET}); without it there is no limit"
        );
        return exit::USAGE;
    };
    // `run_path_with` owns output finalization (it flushes `stdout` and reports a flush failure via a
    // non-zero exit code), so no separate flush is needed here.
    run_path_with(&run_args, &mut stdout, &mut stderr, options)
}

/// `pura run <file.pr> [--package-root DIR] [--root ALIAS=DIR]...`. `.pr` is the official source extension. Paths are
/// taken as given; an alias must be valid UTF-8 (it is a module name), so a non-UTF-8 alias is a usage error.
fn parse_args(args: &[std::ffi::OsString]) -> Option<(RunArgs, RunOptions)> {
    if args.get(1).and_then(|a| a.to_str()) != Some("run") {
        return None;
    }
    let mut out = RunArgs::default();
    let mut options = RunOptions::default();
    let mut path = None;
    let mut rest = args.iter().skip(2);
    while let Some(a) = rest.next() {
        match a.to_str() {
            Some("--package-root") => out.package_root = Some(rest.next()?.into()),
            Some("--root") => out.roots.push(root_spec(rest.next()?)?),
            // A finite step budget: decimal digits only, `0 ..= MAX_STEP_BUDGET`. Out of range, malformed or given
            // twice (whether or not an entry file follows) is a usage error.
            Some("--max-steps") => {
                if options.steps != StepPolicy::Ordinary {
                    return None;
                }
                options.steps = StepPolicy::finite(decimal_u64(rest.next()?.to_str()?)?)?;
            }
            _ if path.is_none() => path = Some(a.into()),
            _ => return None,
        }
    }
    out.path = path?;
    Some((out, options))
}

/// A non-empty string of ASCII decimal digits as a `u64` (no sign, no spaces); `None` otherwise or on overflow.
fn decimal_u64(s: &str) -> Option<u64> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    s.parse().ok()
}

/// `ALIAS=DIR`: the alias is the UTF-8 text before the first `=`, the directory is the rest, taken as given.
#[cfg(unix)]
fn root_spec(spec: &std::ffi::OsStr) -> Option<(String, std::path::PathBuf)> {
    use std::os::unix::ffi::OsStrExt;
    let bytes = spec.as_bytes();
    let eq = bytes.iter().position(|&b| b == b'=')?;
    let alias = std::str::from_utf8(&bytes[..eq]).ok()?;
    Some((
        alias.to_string(),
        std::ffi::OsStr::from_bytes(&bytes[eq + 1..]).into(),
    ))
}

/// `ALIAS=DIR` on a system whose paths are not byte strings: both parts must be valid Unicode.
#[cfg(not(unix))]
fn root_spec(spec: &std::ffi::OsStr) -> Option<(String, std::path::PathBuf)> {
    let (alias, dir) = spec.to_str()?.split_once('=')?;
    Some((alias.to_string(), dir.into()))
}
