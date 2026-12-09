#!/usr/bin/env bash
# Dependency gate entry point (CI, scripts/validate.sh, maintainer gates). The policy is
# scripts/dependency-policy.json; the checks are in scripts/check-deps.py (Python 3.11+ standard library only).
# The graph is read with `--locked --offline`: run `cargo fetch --locked` first when the registry cache is cold.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 2
exec python3 scripts/check-deps.py
