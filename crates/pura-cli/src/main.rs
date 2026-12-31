//! The `pura` command-line binary. Usage: `pura run <file.pr> [--package-root DIR] [--root ALIAS=DIR]...`.
//!
//! Reads the program through the Linux source provider (the entry file and every imported module), runs the full
//! pipeline + VM, writes program output to stdout and diagnostics to stderr, and exits with `0` on success or a
//! non-zero code on failure.

use std::io::Write;
use std::process::ExitCode;

use pura_cli::{
    exit, run_path_with, ResourcePolicy, RunArgs, RunOptions, StepPolicy, MAX_STEP_BUDGET,
    MAX_SUPPORTED_CALL_DEPTH, MAX_SUPPORTED_SOURCE_BYTES,
};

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
        const D: ResourcePolicy = ResourcePolicy::DEFAULT;
        let _ = writeln!(
            stderr,
            "usage: pura run <file.pr> [--package-root DIR] [--root ALIAS=DIR]... [--max-steps N] [LIMIT FLAGS]\n\
             --max-steps N: stop after N execution steps (0 to {MAX_STEP_BUDGET}); without it there is no limit\n\
             limit flags (each at most once; SIZE is decimal, optionally with a KiB, MiB or GiB suffix):\n\
             --max-heap-bytes SIZE|unlimited   object payload bytes (default {})\n\
             --max-objects N|unlimited         live objects (default {})\n\
             --max-call-depth N                active calls (default {})\n\
             --max-prepare-work N|unlimited    preparation work before the first instruction (default {})\n\
             --max-decoded-bytes SIZE|unlimited  per-run decoded program data (default {})\n\
             --max-source-bytes SIZE           source of the whole program, 1 to {MAX_SUPPORTED_SOURCE_BYTES} (default {})",
            D.max_heap_bytes, D.max_objects, D.max_call_depth, D.max_prepare_work, D.max_decoded_bytes, D.max_source_bytes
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
    let mut seen: Vec<&str> = Vec::new();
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
            // Resource limits: each flag at most once; a malformed or out-of-range value is a usage error.
            Some(
                flag @ ("--max-heap-bytes"
                | "--max-objects"
                | "--max-call-depth"
                | "--max-prepare-work"
                | "--max-decoded-bytes"
                | "--max-source-bytes"),
            ) => {
                if seen.contains(&flag) {
                    return None;
                }
                seen.push(flag);
                let v = rest.next()?.to_str()?;
                let r = &mut options.resources;
                match flag {
                    "--max-heap-bytes" => r.max_heap_bytes = limit_value(v, u64::MAX, true, true)?,
                    "--max-objects" => {
                        r.max_objects =
                            u32::try_from(limit_value(v, u64::from(u32::MAX), false, true)?)
                                .ok()?;
                    }
                    "--max-call-depth" => {
                        let max = u64::from(MAX_SUPPORTED_CALL_DEPTH);
                        r.max_call_depth =
                            u32::try_from(limit_value(v, max, false, false)?).ok()?;
                    }
                    "--max-prepare-work" => {
                        r.max_prepare_work = limit_value(v, u64::MAX, false, true)?
                    }
                    "--max-decoded-bytes" => {
                        r.max_decoded_bytes = limit_value(v, u64::MAX, true, true)?
                    }
                    "--max-source-bytes" => {
                        // At least one byte: an empty limit could admit no program at all.
                        let n = limit_value(v, MAX_SUPPORTED_SOURCE_BYTES, true, false)?;
                        r.max_source_bytes = (n > 0).then_some(n)?;
                    }
                    _ => return None,
                }
            }
            _ if path.is_none() => path = Some(a.into()),
            _ => return None,
        }
    }
    out.path = path?;
    Some((out, options))
}

/// A limit flag's value: `unlimited` (when `allow_unlimited`; it means `max`), or decimal digits, optionally followed
/// (when `sizes`) by a binary size suffix `KiB`, `MiB` or `GiB`. `None` if malformed, on overflow, or above `max`.
fn limit_value(s: &str, max: u64, sizes: bool, allow_unlimited: bool) -> Option<u64> {
    if s == "unlimited" {
        return allow_unlimited.then_some(max);
    }
    let (digits, shift) = match s.len().checked_sub(3).map(|i| s.split_at(i)) {
        Some((d, "KiB")) if sizes => (d, 10),
        Some((d, "MiB")) if sizes => (d, 20),
        Some((d, "GiB")) if sizes => (d, 30),
        _ => (s, 0),
    };
    let n = decimal_u64(digits)?;
    let v = n.checked_mul(1u64 << shift)?;
    (v <= max).then_some(v)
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
