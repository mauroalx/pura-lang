//! Writes the bytecode seed corpus (current format) for the fuzz targets into a directory.
//!
//! Usage (from the repository root): `cargo run -p pura-cli --example fuzz_seeds -- <output directory>`
//!
//! The directory is created if needed; existing files with the same names are overwritten, nothing else
//! is touched. The expected SHA-256 of every file is listed in `fuzz/seeds/v8-corpus.sha256`.

mod corpus;

use std::process::ExitCode;

fn main() -> ExitCode {
    let Some(out) = std::env::args_os().nth(1) else {
        eprintln!("usage: fuzz_seeds <output directory>");
        return ExitCode::from(2);
    };
    let out = std::path::PathBuf::from(out);
    let seeds = match corpus::generate() {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::FAILURE;
        }
    };
    if let Err(e) = std::fs::create_dir_all(&out) {
        eprintln!("error: cannot create {}: {e}", out.display());
        return ExitCode::FAILURE;
    }
    for (name, bytes) in &seeds {
        let path = out.join(name);
        if let Err(e) = std::fs::write(&path, bytes) {
            eprintln!("error: cannot write {}: {e}", path.display());
            return ExitCode::FAILURE;
        }
        println!("{name}: {} bytes", bytes.len());
    }
    ExitCode::SUCCESS
}
