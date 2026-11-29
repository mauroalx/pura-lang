#!/usr/bin/env bash
# Documentation + publication-hygiene checks for the PUBLIC repository. Run from the repo root.
#
# Supported checks (intentionally simple — not a full Markdown validator):
#   1. Required public documents exist.
#   2. Publication hygiene — generic classes only (home/system paths, "-dev" repo URLs, internal
#      "development/" paths, secret token shapes); hard failure. No private identifiers are embedded
#      here; exact private-identifier scanning is a separate PRIVATE maintainer step.
#   3. Relative Markdown links resolve (warning).
#   4. Uppercase legacy doc-name usage (warning).
# Limitations: no anchor/heading validation, no external-link checking, no prose/style linting.
#   Scans docs + listed root governance files only — NOT code or test fixtures, so legitimate
#   Unicode/multilingual fixtures are never flagged.
#
# Exit status: 0 = pass (possibly with warnings); 1 = failure (missing doc, leakage, OR an
#   OPERATIONAL error in find/grep/discovery — an operational error is NEVER reported as clean).
set -uo pipefail

fail=0
warn=0
tmp_links="$(mktemp)"; tmp_md="$(mktemp)"
trap 'rm -f "$tmp_links" "$tmp_md"' EXIT

echo "== required public documents =="
required=(README.md LICENSE CONTRIBUTING.md GOVERNANCE.md CODE_OF_CONDUCT.md SECURITY.md SUPPORT.md
          AGENTS.md
          docs/language-reference.md docs/getting-started.md docs/known-limitations.md
          docs/conformance.md docs/rfcs/README.md docs/adr/README.md docs/internals/README.md)
for f in "${required[@]}"; do
  if [ ! -f "$f" ]; then echo "MISSING: $f"; fail=1; fi
done

echo "== publication hygiene (generic classes; hard failure) =="
# This public check uses GENERIC hygiene classes only and embeds no private identifiers, so the
# published repository contains zero literal private names. Exact private-identifier scanning (e.g. an
# internal repo name or planning-doc paths) is performed by the maintainer's PRIVATE publication-
# validation step, which is not part of this repository.
scan_candidates=(README.md CONTRIBUTING.md GOVERNANCE.md CODE_OF_CONDUCT.md SECURITY.md SUPPORT.md AGENTS.md docs)
scan_paths=()
for p in "${scan_candidates[@]}"; do [ -e "$p" ] && scan_paths+=("$p"); done
# Generic classes: local/home/system absolute paths; a "-dev" sibling repo URL; an internal
# "development/" docs path; and common secret token shapes.
patterns='(/home/|/root/|/Users/)|github\.com/[A-Za-z0-9._-]+-dev([/"[:space:]]|$)|/development/|ghp_[A-Za-z0-9]{30,}|-----BEGIN [A-Z ]*PRIVATE KEY|AKIA[0-9A-Z]{16}'
if [ "${#scan_paths[@]}" -eq 0 ]; then
  echo "OPERATIONAL ERROR: no scan targets present"; fail=1
else
  grep -rnE "$patterns" "${scan_paths[@]}" 2>/dev/null; rc=$?
  case "$rc" in
    0) echo "HYGIENE FAILURE: disallowed reference(s) found above."; fail=1 ;;
    1) echo "ok: no hygiene violations" ;;
    *) echo "OPERATIONAL ERROR: grep failed (rc=$rc)"; fail=1 ;;
  esac
fi

echo "== discover Markdown files =="
# Root governance docs (explicit) + docs/ (via find). find's failure is detected explicitly:
# process substitution would hide it, so find runs on its own line and its rc is checked.
: > "$tmp_md"
for f in README.md CONTRIBUTING.md GOVERNANCE.md CODE_OF_CONDUCT.md SECURITY.md SUPPORT.md AGENTS.md; do
  [ -f "$f" ] && printf '%s\n' "$f" >> "$tmp_md"
done
if [ -d docs ]; then
  find docs -name '*.md' -type f >> "$tmp_md" 2>/dev/null
  find_rc=$?
  if [ "$find_rc" -ne 0 ]; then
    echo "OPERATIONAL ERROR: find failed during Markdown discovery (rc=$find_rc)"; fail=1
  fi
fi
echo "discovered $(wc -l < "$tmp_md" | tr -d ' ') Markdown file(s)"

echo "== relative Markdown links resolve (warning) =="
while IFS= read -r md; do
  [ -z "$md" ] && continue
  dir="$(dirname "$md")"
  links="$(grep -oE '\]\([^)]+\.md(#[^)]*)?\)' "$md" 2>/dev/null)"; grc=$?
  if [ "$grc" -gt 1 ]; then echo "OPERATIONAL ERROR: link extraction failed in $md (rc=$grc)"; fail=1; continue; fi
  printf '%s\n' "$links" | sed -E 's/^\]\(([^)#]+).*/\1/' | while IFS= read -r link; do
    case "$link" in http*|/*|mailto:*|"") continue;; esac
    [ -f "$dir/$link" ] || printf '%s -> %s\n' "$md" "$link" >> "$tmp_links"
  done
done < "$tmp_md"
broken="$(wc -l < "$tmp_links" | tr -d ' ')"
if [ "$broken" -ne 0 ]; then
  echo "WARN: $broken broken relative link(s):"; sed 's/^/  - /' "$tmp_links"; warn=1
else
  echo "ok: relative links resolve"
fi

echo "== uppercase legacy doc names (warning) =="
if [ "${#scan_paths[@]}" -gt 0 ]; then
  grep -rnE 'KNOWN_LIMITATIONS|FEATURE_MATRIX' "${scan_paths[@]}" 2>/dev/null; urc=$?
  case "$urc" in
    0) echo "WARN: uppercase legacy doc name(s) above"; warn=1 ;;
    1) echo "ok: no uppercase legacy names" ;;
    *) echo "OPERATIONAL ERROR: grep failed (rc=$urc)"; fail=1 ;;
  esac
fi

echo "----"
if [ "$fail" -ne 0 ]; then echo "DOCS CHECK: FAILED"; exit 1; fi
if [ "$warn" -ne 0 ]; then echo "DOCS CHECK: PASSED (with warnings)"; else echo "DOCS CHECK: PASSED"; fi
exit 0
