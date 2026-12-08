#!/usr/bin/env bash
# Dependency gate. The language core has no external dependencies. One narrowly scoped exception exists: the Linux
# source provider (crates/pura-source-linux) depends on `rustix`, pinned to one exact version.
#
# Checks, each by its own exit status:
#   1. Cargo.lock holds exactly the allowlisted registry packages, at the exact versions and checksums below.
#      The list includes packages that are locked but never compiled for the supported targets: Cargo.lock records
#      every target's optional dependencies.
#   2. Only crates/pura-source-linux depends on `rustix`, directly or transitively, for any target.
#   3. The core crates (lexer, parser, semantic analysis, bytecode, verifier, VM, module resolver and their support
#      crates) have no registry dependency at all, for any target.
#   4. The provider's active registry dependencies are exactly rustix, bitflags and linux-raw-sys on x86-64 and
#      64-bit ARM Linux, and none on every other checked target.
# Network access is not needed when the registry index is already cached (--offline is tried first).
set -uo pipefail
cd "$(dirname "$0")/.." || exit 2

ALLOW="bitflags 2.13.2 3ded4057c258ba199e2d26386d3af3780957ecaee6c4ef4041c6b4b8b97c0b06
errno 0.3.15 e35d6e78f4cebb90e51d543db8fe41528851d6deeef6ef21ebd4bfdc1e784776
libc 0.2.191 65cd87c9a6d60536580b316ad985726104730a5151c99845f2490428ef91240a
linux-raw-sys 0.12.1 32a66949e030da00e8c7d4434b251670a91556f4144941d37452769c25d58a53
rustix 1.1.6 e5e76742e5294153d4dde1207dbec5bdd81eef6fabdc0d2118babadabfd858aa
windows-link 0.2.1 f0805222e57f7521d6a62e36fa9163bc891acd422f971defe97d64e70d0a4fe5
windows-sys 0.61.2 ae137229bcbd6cdf0f7b80a31df61766145077ddf49416a728b02cb3921ff3fc"
CORE="pura-span pura-diagnostics pura-ast pura-lexer pura-parser pura-sema pura-bytecode pura-compile pura-vm pura-modules pura-cli"
SUPPORTED="x86_64-unknown-linux-gnu aarch64-unknown-linux-gnu x86_64-unknown-linux-musl aarch64-unknown-linux-musl"
OTHER="riscv64gc-unknown-linux-gnu powerpc64le-unknown-linux-gnu x86_64-pc-windows-msvc aarch64-apple-darwin"
FAIL=0
fail() { echo "FAIL: $*"; FAIL=1; }

tree() { cargo tree --locked --offline "$@" 2>/dev/null || cargo tree --locked "$@"; }

# 1. Exact lockfile allowlist.
locked=$(awk '/^\[\[package\]\]/{n="";v="";s="";c=""} /^name = /{n=$3} /^version = /{v=$3} /^source = /{s=$3}
  /^checksum = /{c=$3} /^$/{if(s!="") print n" "v" "c; s=""} END{if(s!="") print n" "v" "c}' Cargo.lock | tr -d '"' | sort)
if [ "$locked" != "$(echo "$ALLOW" | sort)" ]; then
  fail "Cargo.lock registry packages differ from the allowlist"
  diff <(echo "$ALLOW" | sort) <(echo "$locked")
else
  echo "ok: Cargo.lock registry packages match the allowlist exactly ($(echo "$ALLOW" | wc -l) entries)"
fi

# 2. Who depends on rustix (all targets, normal and build edges).
users=$(tree --target all -e normal,build -i rustix --prefix none -f '{p}' | awk '{print $1}' | sort -u)
expect=$(printf 'pura-source-linux\nrustix\n')
if [ "$users" != "$expect" ]; then fail "unexpected crates depend on rustix: $(echo $users)"; else
  echo "ok: only pura-source-linux depends on rustix"; fi

# 3. The core has no registry dependency for any target.
core_ok=1
for c in $CORE; do
  ext=$(tree -p "$c" --target all -e normal,build --prefix none -f '{p}' | grep -v '(/' | grep -v '^\s*$' | sort -u)
  if [ -n "$ext" ]; then fail "$c has registry dependencies: $(echo $ext)"; core_ok=0; fi
done
[ "$core_ok" -eq 1 ] && echo "ok: core crates have no registry dependency (all targets)"

# 4. Active provider dependencies per target.
for t in $SUPPORTED $OTHER; do
  act=$(tree -p pura-source-linux --target "$t" -e normal,build --prefix none -f '{p}' | grep -v '(/' | awk '{print $1}' | sort -u | tr '\n' ' ')
  case " $SUPPORTED " in
    *" $t "*) want="bitflags linux-raw-sys rustix " ;;
    *) want="" ;;
  esac
  if [ "$act" != "$want" ]; then fail "$t: active registry dependencies '$act', expected '$want'"; else
    echo "ok: $t active registry dependencies: ${act:-none}"; fi
done

if [ "$FAIL" -ne 0 ]; then echo "DEPENDENCY GATE: FAILED"; exit 1; fi
echo "DEPENDENCY GATE: PASSED"
