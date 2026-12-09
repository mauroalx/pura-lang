#!/usr/bin/env bash
# Local validation that mirrors CI (ci.yml). Run from the repository root.
# Toolchain is pinned by rust-toolchain.toml (1.95.0 + rustfmt + clippy).
# This script RUNS the checks when executed; it makes no claim on its own.
set -euo pipefail

echo "== toolchain =="
rustc --version
cargo --version

echo "== rustfmt =="
cargo fmt --all -- --check

echo "== check =="
cargo check --workspace --locked

echo "== clippy =="
cargo clippy --workspace --all-targets --locked -- -D warnings

echo "== dependency gate =="
bash scripts/check-deps.sh

echo "== test (debug) =="
cargo test --workspace --locked

echo "== test (release) =="
cargo test --workspace --locked --release

echo "== OK: all local validation passed =="
