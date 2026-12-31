#!/usr/bin/env python3
"""Dependency gate: enforces scripts/dependency-policy.json, the single authoritative dependency policy.

Every check fails closed:
  0. The dependency graph is acquired with `cargo metadata --locked --offline` for each policy target. A failed,
     empty or incomplete acquisition (the command fails, the output is not the expected JSON, a workspace crate is
     missing) is a gate failure, never an empty valid graph. `--offline` means nothing is ever downloaded here; CI runs
     `cargo fetch --locked` first, which fetches only the locked, checksummed versions.
  1. Cargo.lock: every package with a source is a policy registry entry with that exact version and checksum and the
     crates.io source. Every package without a source is a workspace crate named in the policy, with its manifest
     inside the workspace. Git and other sources are refused. Provenance is read from the structured `source` field,
     never from formatted text.
  2. Core sovereignty, per target: no core crate reaches a registry package, the provider crate or any workspace crate
     outside the core (the driver, the platform provider, the standard-library kernels), directly or transitively,
     through normal, build or development edges. (`cargo metadata` lists every edge whose target matches, optional or
     not, a superset of what compiles; that makes this check stricter, never weaker.)
  3. Ownership: only the provider depends directly on a registry package with a direct owner. Each authorized
     transitive consumer reaches registry packages only through its named provider dependency, and directly depends
     on no registry package.
  4. Per target, the active registry set equals the policy's set exactly. "Active" is what Cargo's feature resolver
     compiles, read from `cargo tree --workspace -e normal,build` (whose exit status and every output line are checked),
     and cross-checked against the metadata provenance. A locked-inactive package becoming active fails here.
  5. Per target, each active registry package has exactly the policy's features (from the same `cargo tree` run).
Exit status: 0 passed; 1 a policy violation; 2 the graph could not be acquired or the policy is malformed.
"""
import json
import os
import subprocess
import sys
import tomllib

ROOT = os.path.realpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
FAILURES = []


def fail(msg):
    FAILURES.append(msg)
    print("FAIL: " + msg)


def fatal(msg):
    print("FAIL (graph not acquired): " + msg)
    print("DEPENDENCY GATE: FAILED")
    sys.exit(2)


def load_policy():
    try:
        with open(os.path.join(ROOT, "scripts", "dependency-policy.json"), encoding="utf-8") as f:
            p = json.load(f)
        reg = {e["name"]: e for e in p["registry"]}
        if len(reg) != len(p["registry"]):
            fatal("duplicate registry entry in the policy")
        return p, reg
    except (OSError, ValueError, KeyError, TypeError) as e:
        fatal(f"policy unreadable: {e}")


def metadata(target):
    cmd = ["cargo", "metadata", "--format-version", "1", "--locked", "--offline", "--filter-platform", target,
           "--manifest-path", os.path.join(ROOT, "Cargo.toml")]
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=600)
    except (OSError, subprocess.TimeoutExpired) as e:
        fatal(f"{target}: cargo metadata did not run: {e}")
    if r.returncode != 0:
        fatal(f"{target}: cargo metadata exited {r.returncode}: {r.stderr.strip()[:500]}")
    try:
        m = json.loads(r.stdout)
        nodes = m["resolve"]["nodes"]
        pkgs = m["packages"]
        members = m["workspace_members"]
    except (ValueError, KeyError, TypeError) as e:
        fatal(f"{target}: malformed cargo metadata output: {e}")
    if not nodes or not pkgs or not members:
        fatal(f"{target}: empty dependency graph")
    return m


def tree(target):
    """(name, version, features) of every package Cargo compiles for `target` (normal and build edges)."""
    cmd = ["cargo", "tree", "--locked", "--offline", "--workspace", "--target", target, "-e", "normal,build",
           "--prefix", "none", "--format", "{p}|{f}", "--manifest-path", os.path.join(ROOT, "Cargo.toml")]
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=600)
    except (OSError, subprocess.TimeoutExpired) as e:
        fatal(f"{target}: cargo tree did not run: {e}")
    if r.returncode != 0:
        fatal(f"{target}: cargo tree exited {r.returncode}: {r.stderr.strip()[:500]}")
    out = set()
    for line in r.stdout.splitlines():
        if not line.strip():
            continue
        head, sep, feats = line.partition("|")
        parts = head.split()
        if not sep or len(parts) < 2 or not parts[1].startswith("v"):
            fatal(f"{target}: unparseable cargo tree line {line!r}")
        features = tuple(sorted(f for f in feats.strip().split(",") if f)) if feats.strip() else ()
        out.add((parts[0], parts[1][1:], features))
    if not out:
        fatal(f"{target}: cargo tree produced no packages")
    return out


def main():
    policy, reg = load_policy()
    workspace = set(policy["workspace"])
    core = set(policy["core"])
    provider = policy["provider"]
    consumers = policy["transitive_consumers"]
    registry_source = policy["registry_source"]

    # 1. Lockfile.
    try:
        with open(os.path.join(ROOT, "Cargo.lock"), "rb") as f:
            lock = tomllib.load(f)
        packages = lock["package"]
    except (OSError, tomllib.TOMLDecodeError, KeyError) as e:
        fatal(f"Cargo.lock unreadable: {e}")
    seen_registry = set()
    seen_path = set()
    for p in packages:
        name, version, source = p.get("name"), p.get("version"), p.get("source")
        if source is None:
            if name not in workspace:
                fail(f"Cargo.lock: path package `{name}` is not a policy workspace crate")
            seen_path.add(name)
            continue
        if source != registry_source:
            fail(f"Cargo.lock: `{name}` {version} has an unapproved source `{source}`")
            continue
        e = reg.get(name)
        if e is None or e["version"] != version or e["checksum"] != p.get("checksum"):
            fail(f"Cargo.lock: registry package `{name}` {version} (checksum {p.get('checksum')}) is not allowlisted "
                 f"exactly")
            continue
        seen_registry.add(name)
    if seen_registry != set(reg):
        fail(f"Cargo.lock: allowlisted registry packages missing from the lockfile: {sorted(set(reg) - seen_registry)}")
    if seen_path != workspace:
        fail(f"Cargo.lock: workspace crates differ from the policy: missing {sorted(workspace - seen_path)}, "
             f"extra {sorted(seen_path - workspace)}")
    else:
        print(f"ok: Cargo.lock holds exactly the {len(reg)} allowlisted registry packages and the "
              f"{len(workspace)} workspace crates")

    for target, expected_active in policy["targets"].items():
        m = metadata(target)
        by_id = {p["id"]: p for p in m["packages"]}
        node = {n["id"]: n for n in m["resolve"]["nodes"]}
        name_of = {i: by_id[i]["name"] for i in by_id}
        # Workspace crates, by provenance: no source and a manifest inside the workspace root.
        ws_ids = {}
        for i in m["workspace_members"]:
            p = by_id.get(i)
            if p is None:
                fatal(f"{target}: workspace member {i} missing from the package list")
            if p["source"] is not None or not os.path.realpath(p["manifest_path"]).startswith(ROOT + os.sep):
                fail(f"{target}: workspace member `{p['name']}` has an unexpected provenance")
            ws_ids[p["name"]] = i
        if set(ws_ids) != workspace:
            fatal(f"{target}: incomplete graph: workspace crates {sorted(ws_ids)} != policy {sorted(workspace)}")
        for i, p in by_id.items():
            if p["source"] is None and p["name"] not in workspace:
                fail(f"{target}: unapproved path dependency `{p['name']}` ({p['manifest_path']})")
            elif p["source"] is not None and p["source"] != registry_source:
                fail(f"{target}: `{p['name']}` has an unapproved source `{p['source']}`")

        def is_registry(i):
            return by_id[i]["source"] is not None

        def edges(i, kinds):
            for d in node[i]["deps"]:
                ks = {k["kind"] for k in d["dep_kinds"]}
                if ks & kinds:
                    yield d["pkg"]

        def closure(start, kinds):
            seen, stack = set(), [start]
            while stack:
                x = stack.pop()
                for y in edges(x, kinds):
                    if y not in seen:
                        seen.add(y)
                        stack.append(y)
            return seen

        all_kinds = {None, "build", "dev"}
        # 2. Core sovereignty.
        for c in sorted(core):
            bad = sorted(name_of[x] for x in closure(ws_ids[c], all_kinds)
                         if is_registry(x) or name_of[x] == provider or name_of[x] not in core)
            if bad:
                fail(f"{target}: core crate `{c}` reaches {bad}")
        # 3. Ownership.
        for w, i in ws_ids.items():
            for d in edges(i, all_kinds):
                if not is_registry(d):
                    continue
                e = reg.get(name_of[d])
                if w != provider or e is None or e["direct_owner"] != provider:
                    fail(f"{target}: `{w}` depends directly on registry package `{name_of[d]}`")
            if w in consumers:
                via = consumers[w]
                direct = {name_of[d] for d in edges(i, all_kinds)}
                if via not in direct:
                    fail(f"{target}: `{w}` no longer depends on its authorized provider `{via}`")
                reach = {name_of[x] for x in closure(i, all_kinds) if is_registry(x)}
                through = {name_of[x] for x in closure(ws_ids[via], all_kinds) if is_registry(x)}
                if not reach <= through:
                    fail(f"{target}: `{w}` reaches {sorted(reach - through)} outside its provider")
            elif w != provider and w not in core:
                reach = sorted(name_of[x] for x in closure(i, all_kinds) if is_registry(x))
                if reach:
                    fail(f"{target}: `{w}` reaches registry packages {reach} without authorization")
        # 4. Active set and 5. features, as compiled.
        compiled = tree(target)
        ws_in_tree = {n for (n, _, _) in compiled if n in workspace}
        if ws_in_tree != workspace:
            fatal(f"{target}: incomplete cargo tree: workspace crates {sorted(ws_in_tree)}")
        prov = {(by_id[i]["name"], by_id[i]["version"]): by_id[i]["source"] for i in by_id}
        active = {(n, v, f) for (n, v, f) in compiled if n not in workspace}
        for (n, v, _) in active:
            if prov.get((n, v)) != registry_source:
                fail(f"{target}: compiled package `{n}` {v} has no approved registry provenance")
        names = sorted({n for (n, _, _) in active})
        if names != sorted(expected_active):
            fail(f"{target}: active registry packages {names}, expected {sorted(expected_active)}")
        for (n, v, f) in sorted(active):
            e = reg.get(n)
            if e is None:
                continue
            if e["status"] != "active":
                fail(f"{target}: locked-inactive package `{n}` is active")
            if list(f) != sorted(e["features"]):
                fail(f"{target}: `{n}` features {list(f)}, expected {sorted(e['features'])}")
        if not [f for f in FAILURES if f.startswith(target)]:
            print(f"ok: {target}: active registry packages {names or 'none'}; core sovereign; ownership as authorized")

    if FAILURES:
        print("DEPENDENCY GATE: FAILED")
        sys.exit(1)
    print("DEPENDENCY GATE: PASSED")


if __name__ == "__main__":
    main()
