#!/usr/bin/env python3
"""Generates the benchmark workloads deterministically into a directory given on the command line.

Each workload is a directory holding `main.pr` (plus modules), `expected.out` (the program's exact standard output,
computed here independently of the implementation under test) and `workload.json` (identity, version and run
parameters). The workloads are generated, not committed: some are large, and one has a very deep module path. The
generator is the source of truth; `content_sha256` in each `workload.json` identifies the exact generated files.

Workload versions: a workload's `version` changes whenever its program or expected output changes; results of
different versions are never compared.
"""
import hashlib
import json
import os
import shutil
import sys

GENERATOR_VERSION = 2
WORKLOADS = {}


def workload(wid, version, category, description, files, expected, *, iters=10, warmup=2, max_steps=None,
             conformance=False, cli=True, stages="all", tags=()):
    WORKLOADS[wid] = {
        "meta": {
            "id": wid, "version": version, "category": category, "description": description,
            "iters": iters, "warmup": warmup, "max_steps": max_steps, "conformance": conformance,
            "cli": cli, "stages": stages, "tags": list(tags),
        },
        "files": files, "expected": expected,
    }


def lines(*xs):
    return "".join(f"{x}\n" for x in xs)


def b(v):
    return "true" if v else "false"


# --- startup -------------------------------------------------------------------------------------------------------
workload("startup_hello", 1, "startup", "Smallest program: process start, compilation and one print.",
         {"main.pr": 'fn main() {\n    print("hello")\n}\n'}, lines("hello"), iters=30, warmup=3)

# --- integer loops (reconstructions of the historical loop measurements) ----------------------------------------------
def int_loop(n):
    return ("fn main() {\n    var sum = 0\n    var i = 0\n"
            f"    while i < {n} {{\n        sum = sum + i\n        i = i + 1\n    }}\n    print(sum)\n}}\n")


workload("int_loop_10m", 1, "vm-arith", "Integer accumulation loop, 10,000,000 iterations.",
         {"main.pr": int_loop(10_000_000)}, lines(sum(range(10_000_000))), iters=7, warmup=1, tags=["historical"])
workload("int_loop_1b", 1, "vm-arith-long",
         "Integer accumulation loop, 1,000,000,000 iterations. Needs a step budget above the VM default; "
         "measured only through the stage timer with an explicit finite budget.",
         {"main.pr": int_loop(1_000_000_000)}, lines(999_999_999 * 1_000_000_000 // 2),
         iters=3, warmup=0, max_steps=10_000_000_000, cli=False, stages="vm", tags=["historical", "long"])


def fib(n):
    a, b_ = 0, 1
    for _ in range(n):
        a, b_ = b_, a + b_
    return a


workload("fib30_recursive", 1, "vm-calls", "Naive recursive Fibonacci(30): 1,664,079 calls.",
         {"main.pr": "fn fib(n: Int) -> Int {\n    if n < 2 { return n }\n    return fib(n - 1) + fib(n - 2)\n}\n"
                     "fn main() {\n    print(fib(30))\n}\n"}, lines(fib(30)), iters=10, warmup=2, tags=["historical"])

# --- the historical programs, byte for byte (an informal 2026-12-07 investigation on the A2 release) ------------------
# Their text is reproduced exactly; `historical_sha256` is the SHA-256 of the original file. The published timings of
# that investigation were single informal runs and are not comparable with these measurements.
def hist_loop(n):
    return ("fn main() {\n    var i = 1\n    var total = 0\n\n"
            f"    while i <= {n} {{\n        total = total + i\n        i = i + 1\n    }}\n\n    print(total)\n}}\n")


HIST_FIB = ("fn fibonacci(n: Int) -> Int {\n    if n <= 1 {\n        return n\n    }\n\n"
            "    return fibonacci(n - 1) + fibonacci(n - 2)\n}\n\nfn main() {\n    print(fibonacci(30))\n}\n")
workload("hist_loop_10m", 1, "historical", "The historical 10,000,000-iteration loop (`bench.pr`), byte for byte.",
         {"main.pr": hist_loop(10_000_000)}, lines(10_000_000 * 10_000_001 // 2), iters=7, warmup=1,
         tags=["historical-exact", "sha256:5d479dd041d205b9"])
workload("hist_loop_100m", 1, "historical",
         "The historical 100,000,000-iteration loop (`bench_100m.pr`), byte for byte; above the default step budget.",
         {"main.pr": hist_loop(100_000_000)}, lines(100_000_000 * 100_000_001 // 2), iters=5, warmup=0,
         max_steps=10_000_000_000, cli=False, stages="vm", tags=["historical-exact", "sha256:7a922200a883e62b", "long"])
workload("hist_loop_1b", 1, "historical",
         "The historical 1,000,000,000-iteration loop (`bench_1b.pr`), byte for byte; above the default step budget.",
         {"main.pr": hist_loop(1_000_000_000)}, lines(1_000_000_000 * 1_000_000_001 // 2), iters=3, warmup=0,
         max_steps=10_000_000_000, cli=False, stages="vm", tags=["historical-exact", "sha256:e56b840c2b6ba54c", "long"])
workload("hist_fib30", 1, "historical", "The historical recursive Fibonacci(30) (`fib.pr`), byte for byte.",
         {"main.pr": HIST_FIB}, lines(fib(30)), iters=10, warmup=2, tags=["historical-exact", "sha256:6a6b75f093f4cada"])

# --- arithmetic and control flow --------------------------------------------------------------------------------------
N = 2_000_000
workload("float_loop", 1, "vm-arith", "Float arithmetic and comparison in a loop, 2,000,000 iterations.",
         {"main.pr": "fn main() {\n    var x = 0.0\n    var i = 0\n    var hits = 0\n"
                     f"    while i < {N} {{\n        x = x * 0.5 + 1.25\n        if x > 2.0 {{ hits = hits + 1 }}\n"
                     "        i = i + 1\n    }\n    print(hits)\n}\n"},
         lines(sum(1 for _ in range(1))), iters=7)
# x converges to 2.5 from below: 0 -> 1.25 -> 1.875 -> 2.1875 ... (> 2.0 from the third iteration on).
_x, _hits = 0.0, 0
for _ in range(N):
    _x = _x * 0.5 + 1.25
    _hits += _x > 2.0
WORKLOADS["float_loop"]["expected"] = lines(_hits)

_c = [0, 0, 0, 0]
for i in range(N):
    if i % 7 == 0:
        _c[0] += 1
    elif i % 5 == 0 and i % 3 != 0:
        _c[1] += 1
    elif i % 2 == 0 or i % 11 == 0:
        _c[2] += 1
    else:
        _c[3] += 1
workload("branches_bool", 1, "vm-control", "Integer remainder, boolean operators and an else-if chain, 2,000,000 iterations.",
         {"main.pr": "fn main() {\n    var a = 0\n    var b = 0\n    var c = 0\n    var d = 0\n    var i = 0\n"
                     f"    while i < {N} {{\n"
                     "        if i % 7 == 0 { a = a + 1 }\n"
                     "        else if i % 5 == 0 && i % 3 != 0 { b = b + 1 }\n"
                     "        else if i % 2 == 0 || i % 11 == 0 { c = c + 1 }\n"
                     "        else { d = d + 1 }\n        i = i + 1\n    }\n    print(a, b, c, d)\n}\n"},
         lines(" ".join(map(str, _c))), iters=7)

# --- calls --------------------------------------------------------------------------------------------------------------
workload("direct_calls", 1, "vm-calls", "Direct call of a small function, 2,000,000 calls.",
         {"main.pr": "fn add(a: Int, b: Int) -> Int {\n    return a + b\n}\n"
                     f"fn main() {{\n    var s = 0\n    var i = 0\n    while i < {N} {{\n        s = add(s, i)\n"
                     "        i = i + 1\n    }\n    print(s)\n}\n"}, lines(sum(range(N))), iters=7)
workload("closures_cells", 1, "vm-closures",
         "Indirect calls of closures: a counter closure over a shared capture cell and a pure closure, 1,000,000 iterations.",
         {"main.pr": "fn make_counter() -> fn() -> Int {\n    var n = 0\n    return fn() -> Int {\n        n = n + 1\n"
                     "        return n\n    }\n}\nfn main() {\n    let next = make_counter()\n"
                     "    let twice = fn(x: Int) -> Int { return x * 2 }\n    var s = 0\n    var i = 0\n"
                     "    while i < 1000000 {\n        s = s + twice(next())\n        i = i + 1\n    }\n    print(s)\n}\n"},
         lines(sum(2 * k for k in range(1, 1_000_001))), iters=7)

# --- composites ---------------------------------------------------------------------------------------------------------
M = 500_000
workload("records_eq", 1, "vm-composites", "Record construction, field access and structural equality, 500,000 iterations.",
         {"main.pr": "record P { x: Int, y: Int }\nfn main() {\n    var s = 0\n    var same = 0\n    var i = 0\n"
                     f"    while i < {M} {{\n        let p = P {{ x: i, y: i * 2 }}\n        let q = P {{ x: i, y: i + i }}\n"
                     "        s = s + p.x + q.y\n        if p == q { same = same + 1 }\n        i = i + 1\n    }\n"
                     "    print(s, same)\n}\n"},
         lines(f"{sum(i + 2 * i for i in range(M))} {M}"), iters=7)
workload("enums_match", 1, "vm-composites", "Enum construction and pattern matching with payloads, 500,000 iterations.",
         {"main.pr": "enum Shape { Dot, Square(Int), Rect(Int, Int) }\n"
                     "fn area(s: Shape) -> Int {\n    return match s {\n        Dot => 0,\n        Square(a) => a * a,\n"
                     "        Rect(w, h) => w * h,\n    }\n}\n"
                     f"fn main() {{\n    var s = 0\n    var i = 0\n    while i < {M} {{\n        let k = i % 3\n"
                     "        var sh = Shape::Dot\n        if k == 1 { sh = Shape::Square(i % 100) }\n"
                     "        else if k == 2 { sh = Shape::Rect(i % 10, 3) }\n        s = s + area(sh)\n        i = i + 1\n"
                     "    }\n    print(s)\n}\n"},
         lines(sum((0 if i % 3 == 0 else (i % 100) ** 2 if i % 3 == 1 else (i % 10) * 3) for i in range(M))), iters=7)
workload("generics", 1, "vm-generics",
         "Generic function calls and generic record construction with runtime type resolution, 500,000 iterations.",
         {"main.pr": "record Pair<A, B> { first: A, second: B }\n"
                     "fn pick<T: Comparable>(a: T, b: T) -> T {\n    if a > b { return a }\n    return b\n}\n"
                     "fn swap<A, B>(p: Pair<A, B>) -> Pair<B, A> {\n    return Pair::<B, A> { first: p.second, second: p.first }\n}\n"
                     f"fn main() {{\n    var s = 0\n    var i = 0\n    while i < {M} {{\n"
                     "        let p = swap::<Int, Int>(Pair { first: i, second: i % 7 })\n        s = s + pick(p.first, p.second)\n"
                     "        i = i + 1\n    }\n    print(s)\n}\n"},
         lines(sum(max(i % 7, i) for i in range(M))), iters=7)

# --- errors and cleanup ---------------------------------------------------------------------------------------------------
workload("option_result", 1, "vm-errors", "Result returns with `?` propagation and Option matching, 300,000 iterations.",
         {"main.pr": "fn half(n: Int) -> Result<Int, Error> {\n    if n % 2 == 0 { return Ok(n / 2) }\n"
                     "    return Err(error(\"odd\"))\n}\n"
                     "fn quarter(n: Int) -> Result<Int, Error> {\n    let h = half(n)?\n    return half(h)\n}\n"
                     "fn find(n: Int) -> Option<Int> {\n    if n % 3 == 0 { return Some(n) }\n    return None\n}\n"
                     "fn main() {\n    var ok = 0\n    var failed = 0\n    var found = 0\n    var i = 0\n"
                     "    while i < 300000 {\n        let q = match quarter(i) {\n            Ok(v) => v,\n"
                     "            Err(_) => -1,\n        }\n        if q < 0 { failed = failed + 1 } else { ok = ok + q }\n"
                     "        let f = match find(i) {\n            Some(_) => 1,\n            None => 0,\n        }\n"
                     "        found = found + f\n        i = i + 1\n    }\n    print(ok, failed, found)\n}\n"},
         lines(f"{sum(i // 4 for i in range(300_000) if i % 4 == 0)} {sum(1 for i in range(300_000) if i % 4)} "
               f"{sum(1 for i in range(300_000) if i % 3 == 0)}"), iters=7)
workload("defer_cleanup", 1, "vm-cleanup", "A function registering two deferred calls, called 300,000 times.",
         {"main.pr": "fn note(n: Int) {}\nfn work(n: Int) -> Int {\n    defer note(n)\n    defer note(n + 1)\n"
                     "    return n % 10\n}\nfn main() {\n    var s = 0\n    var i = 0\n    while i < 300000 {\n"
                     "        s = s + work(i)\n        i = i + 1\n    }\n    print(s)\n}\n"},
         lines(sum(i % 10 for i in range(300_000))), iters=7)
workload("using_resources", 1, "vm-cleanup",
         "Scoped acquisition and release of a conformance test resource, 5,000 iterations (each prints two lines).",
         {"main.pr": "fn main() {\n    var i = 0\n    while i < 5000 {\n        using l = test_lock(\"r\") {\n"
                     "            i = i + 1\n        }\n    }\n    print(i)\n}\n"},
         "lock r\nunlock r\n" * 5000 + "5000\n", iters=7, conformance=True, cli=False,
         tags=["conformance-catalog"])

# --- strings and output ------------------------------------------------------------------------------------------------
_words = ["apple", "banana", "cherry", "date", "elder", "fig", "grape"]
workload("strings_compare_print", 1, "vm-strings",
         "String equality and ordering in a loop (300,000 iterations), then 20,000 formatted output lines.",
         {"main.pr": "fn word(k: Int) -> String {\n" + "".join(
             f"    if k == {i} {{ return \"{w}\" }}\n" for i, w in enumerate(_words[:-1])) + f"    return \"{_words[-1]}\"\n}}\n"
             "fn main() {\n    var less = 0\n    var eq = 0\n    var i = 0\n    while i < 300000 {\n"
             "        let a = word(i % 7)\n        let b = word((i / 7) % 7)\n        if a < b { less = less + 1 }\n"
             "        if a == b { eq = eq + 1 }\n        i = i + 1\n    }\n    print(less, eq)\n    var j = 0\n"
             "    while j < 20000 {\n        print(\"line\", j, j % 2 == 0, word(j % 7))\n        j = j + 1\n    }\n}\n"},
         lines(f"{sum(1 for i in range(300_000) if _words[i % 7] < _words[(i // 7) % 7])} "
               f"{sum(1 for i in range(300_000) if _words[i % 7] == _words[(i // 7) % 7])}")
         + "".join(f"line {j} {b(j % 2 == 0)} {_words[j % 7]}\n" for j in range(20_000)), iters=7)

# --- multi-module compilation ---------------------------------------------------------------------------------------------
def modules_files(nmod, nfn):
    files = {}
    for m in range(nmod):
        body = "".join(f"pub fn f{m}_{k}(x: Int) -> Int {{\n    return x + {k}\n}}\n" for k in range(nfn))
        body += f"pub const K{m} = {m}\npub record R{m} {{ v: Int }}\n"
        files[f"pkg/m{m}.pr"] = body
    files["pkg/reexp.pr"] = "".join(f"pub from pkg.m{m} import f{m}_0\n" for m in range(nmod))
    head = "import pkg.reexp as re\n" + "".join(f"from pkg.m{m} import *\n" for m in range(0, nmod, 2)) \
        + "".join(f"import pkg.m{m} as q{m}\n" for m in range(1, nmod, 2))
    calls = "".join(f"    s = s + f{m}_1(1) + R{m} {{ v: K{m} }}.v\n" for m in range(0, nmod, 2)) \
        + "".join(f"    s = s + q{m}.f{m}_1(1) + q{m}.R{m} {{ v: q{m}.K{m} }}.v\n" for m in range(1, nmod, 2)) \
        + "".join(f"    s = s + re.f{m}_0(0)\n" for m in range(nmod))
    files["main.pr"] = head + "fn main() {\n    var s = 0\n" + calls + "    print(s)\n}\n"
    expected = sum(2 + m for m in range(nmod))
    return files, lines(expected)


_f, _e = modules_files(40, 60)
workload("modules_compile", 1, "compile-modules",
         "40 modules of 60 functions, a constant and a record each; wildcard, aliased and re-exported imports.",
         _f, _e, iters=10)

# --- verifier and decoder stress (ordinary scale) ---------------------------------------------------------------------------
def joins(n):
    body = "fn f(x: Int) -> Int {\n    var a = 0\n    var b = 1\n"
    for k in range(n):
        body += f"    if x % {k + 2} == 0 {{ a = a + {k} }} else {{ b = b + a }}\n"
    return body + "    return a + b\n}\nfn main() {\n    print(f(12))\n}\n"


def joins_expected(n, x=12):
    a, b_ = 0, 1
    for k in range(n):
        if x % (k + 2) == 0:
            a += k
        else:
            b_ += a
    return lines(a + b_)


workload("verifier_joins", 1, "compile-verify", "One function with 1,500 sequential if/else joins over two registers.",
         {"main.pr": joins(1500)}, joins_expected(1500), iters=10)
_fns = 3000
workload("large_module", 1, "compile-decode",
         "3,000 small functions in one module (encoding, decoding and verification volume).",
         {"main.pr": "".join(f"fn g{k}(x: Int) -> Int {{\n    if x > {k} {{ return x - {k} }}\n    return x + {k}\n}}\n"
                             for k in range(_fns)) + "fn main() {\n    print(g0(1) + g2999(5000))\n}\n"},
         lines((1 - 0) + (5000 - 2999)), iters=10)

# --- adversarial scaling within the accepted limits ----------------------------------------------------------------------
def deep_canonical(seg_len, nseg, ndecl):
    seg = "s" + "a" * (seg_len - 1)
    path = "/".join([seg] * nseg)
    body = "pub fn probe() -> Int {\n    return 1\n}\n" + "".join(f"pub fn f{i}() {{}}\n" for i in range(ndecl))
    return {f"{path}.pr": body,
            "main.pr": f"import {'.'.join([seg] * nseg)} as m\nfn main() {{\n    print(m.probe())\n}}\n"}


workload("adv_deep_canonical", 1, "adversarial-compile",
         "1,000 functions in a module whose path is 32 segments of 64 bytes (canonical-name cost, within the limits).",
         deep_canonical(64, 32, 1000), lines(1), iters=5)


def wildcard_binding(nfn, name_len, nimp):
    pad = "n" * name_len
    files = {"lib/big.pr": "".join(f"pub fn {pad}{i}() -> Int {{\n    return {i}\n}}\n" for i in range(nfn))}
    for k in range(nimp):
        files[f"imp/i{k}.pr"] = f"from lib.big import *\npub fn use{k}() -> Int {{\n    return {pad}{k % nfn}()\n}}\n"
    files["main.pr"] = "".join(f"import imp.i{k} as i{k}\n" for k in range(nimp)) + "fn main() {\n    var s = 0\n" + \
        "".join(f"    s = s + i{k}.use{k}()\n" for k in range(nimp)) + "    print(s)\n}\n"
    return files, lines(sum(k % nfn for k in range(nimp)))


_f, _e = wildcard_binding(500, 200, 60)
workload("adv_wildcard_binding", 1, "adversarial-compile",
         "500 public functions with 200-byte names, wildcard-imported by 60 modules (name-binding cost).", _f, _e, iters=5)


def content_hash(w):
    h = hashlib.sha256()
    for rel in sorted(w["files"]):
        data = w["files"][rel].encode("utf-8")
        h.update(rel.encode("utf-8") + b"\0" + str(len(data)).encode() + b"\0" + data)
    h.update(b"expected\0" + w["expected"].encode("utf-8"))
    return h.hexdigest()


def write_all(root):
    if os.path.exists(root):
        shutil.rmtree(root)
    for wid, w in sorted(WORKLOADS.items()):
        d = os.path.join(root, wid)
        for rel, text in w["files"].items():
            p = os.path.join(d, rel)
            os.makedirs(os.path.dirname(p), exist_ok=True)
            with open(p, "w", encoding="utf-8", newline="\n") as f:
                f.write(text)
        with open(os.path.join(d, "expected.out"), "w", encoding="utf-8", newline="\n") as f:
            f.write(w["expected"])
        meta = dict(w["meta"], content_sha256=content_hash(w), generator_version=GENERATOR_VERSION)
        with open(os.path.join(d, "workload.json"), "w", encoding="utf-8", newline="\n") as f:
            json.dump(meta, f, indent=1, sort_keys=True)
            f.write("\n")


if __name__ == "__main__":
    if len(sys.argv) != 2 or sys.argv[1].startswith("-"):
        print("usage: gen_workloads.py OUTPUT_DIR", file=sys.stderr)
        sys.exit(2)
    write_all(sys.argv[1])
    print(f"{len(WORKLOADS)} workloads (generator version {GENERATOR_VERSION}) written to {sys.argv[1]}")
