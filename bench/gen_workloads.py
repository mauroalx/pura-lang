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

GENERATOR_VERSION = 5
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


# --- collections, integrated through the VM (layer (b)) ----------------------------------------------------------------
# Each program exercises one collection path through source, lowering, verification and the VM; the expected output is
# computed here by a direct model. Strings cannot be built at run time yet, so string keys come from literal tables.
WORDS = [f"w{i:02d}" for i in range(64)]
LONG_KEYS = ["k" * 56 + f"{i:08d}" for i in range(32)]  # 64-byte keys sharing a 56-byte prefix


def words_lit(ws):
    return "[" + ", ".join(f'"{w}"' for w in ws) + "]"


def coll_list_build_index(n):
    src = ("fn main() {\n    let xs: List<Int> = []\n    var i = 0\n"
           f"    while i < {n} {{\n        xs.push(i % 1000)\n        i = i + 1\n    }}\n"
           "    var sum = 0\n    var j = 0\n"
           f"    while j < {n} {{\n        sum = sum + xs[j]\n        j = j + 1\n    }}\n"
           "    print(xs.len(), sum)\n}\n")
    return src, lines(f"{n} {sum(i % 1000 for i in range(n))}")


def coll_list_for(n):
    src = ("fn main() {\n    let xs: List<Int> = []\n    var i = 0\n"
           f"    while i < {n} {{\n        xs.push(i % 7)\n        i = i + 1\n    }}\n"
           "    var a = 0\n    for x in xs {\n        a = a + x\n    }\n"
           "    var b = 0\n    for k, x in xs.enumerate() {\n        if x == 3 { continue }\n        b = b + k\n    }\n"
           "    print(a, b)\n}\n")
    a = sum(i % 7 for i in range(n))
    bb = sum(k for k in range(n) if k % 7 != 3)
    return src, lines(f"{a} {bb}")


def coll_map_count(n):
    src = (f"fn main() {{\n    let words: List<String> = {words_lit(WORDS)}\n"
           "    let counts: Map<String, Int> = [:]\n    var i = 0\n"
           f"    while i < {n} {{\n        let w = words[(i * 7) % 64]\n"
           "        let c = match counts.get(w) {\n            Some(v) => v\n            None => 0\n        }\n"
           "        counts[w] = c + 1\n        i = i + 1\n    }\n"
           "    var total = 0\n    for k, v in counts.entries() {\n        total = total + v\n    }\n"
           '    print(counts.len(), total, counts["w00"])\n}\n')
    c = {}
    for i in range(n):
        w = WORDS[(i * 7) % 64]
        c[w] = c.get(w, 0) + 1
    return src, lines(f"{len(c)} {sum(c.values())} {c['w00']}")


def coll_map_long_keys(n):
    src = (f"fn main() {{\n    let keys: List<String> = {words_lit(LONG_KEYS)}\n"
           "    let m: Map<String, Int> = [:]\n    var i = 0\n"
           f"    while i < {n} {{\n        let k = keys[i % 32]\n"
           "        if m.contains_key(k) {\n            m[k] = m[k] + i\n        } else {\n            m[k] = i\n        }\n"
           "        i = i + 1\n    }\n"
           f'    print(m.len(), m["{LONG_KEYS[5]}"])\n}}\n')
    m = {}
    for i in range(n):
        k = LONG_KEYS[i % 32]
        m[k] = m.get(k, 0) + i
    return src, lines(f"{len(m)} {m[LONG_KEYS[5]]}")


def coll_map_record_keys(n):
    src = ("record P { x: Int, y: Int }\n"
           "fn main() {\n    let m: Map<P, Int> = [:]\n    var i = 0\n"
           f"    while i < {n} {{\n        let k = P {{ x: i % 100, y: (i / 100) % 10 }}\n"
           "        m[k] = i\n        i = i + 1\n    }\n"
           "    print(m.len(), m[P { x: 7, y: 3 }])\n}\n")
    m = {}
    for i in range(n):
        m[(i % 100, (i // 100) % 10)] = i
    return src, lines(f"{len(m)} {m[(7, 3)]}")


def coll_set_membership(n):
    src = (f"fn main() {{\n    let words: List<String> = {words_lit(WORDS)}\n"
           "    let s: Set<String> = Set::new()\n    var hits = 0\n    var i = 0\n"
           f"    while i < {n} {{\n        let w = words[(i * 13) % 64]\n"
           "        if s.contains(w) {\n            hits = hits + 1\n        } else {\n            s.insert(w)\n        }\n"
           "        if i % 97 == 0 {\n            s.remove(w)\n        }\n"
           "        i = i + 1\n    }\n    print(s.len(), hits)\n}\n")
    st = []
    hits = 0
    for i in range(n):
        w = WORDS[(i * 13) % 64]
        if w in st:
            hits += 1
        else:
            st.append(w)
        if i % 97 == 0 and w in st:
            st.remove(w)
    return src, lines(f"{len(st)} {hits}")


def coll_nested(n):
    src = ("fn main() {\n    let rows: List<Map<Int, List<Int>>> = []\n    var i = 0\n"
           f"    while i < {n} {{\n        let row: Map<Int, List<Int>> = [i % 5: [i, i + 1]]\n"
           "        row[99] = [i]\n        rows.push(row)\n        i = i + 1\n    }\n"
           "    var total = 0\n    for r in rows {\n        for k, v in r.entries() {\n            total = total + v.len() + k\n        }\n    }\n"
           "    print(rows.len(), total)\n}\n")
    total = sum(2 + (i % 5) + 1 + 99 for i in range(n))
    return src, lines(f"{n} {total}")


def coll_churn(n):
    src = ("fn alive(w: Weak<List<Int>>) -> Bool {\n    return match w.upgrade() {\n        Some(l) => true\n        None => false\n    }\n}\n"
           "fn main() {\n    var live = 0\n    var i = 0\n"
           f"    while i < {n} {{\n        var xs: List<Int> = [i, i + 1, i + 2, i + 3]\n"
           "        let w = weak(xs)\n        let c = xs.clone()\n        c.clear()\n"
           "        if alive(w) { live = live + 1 }\n        xs = []\n        if alive(w) { live = live + 100 }\n"
           "        i = i + 1\n    }\n    print(live)\n}\n")
    return src, lines(f"{n}")


def coll_map_iter_after_removal(n):
    src = ("fn main() {\n    let m: Map<Int, Int> = [:]\n    var i = 0\n"
           f"    while i < {n} {{\n        m[i] = i\n        i = i + 1\n    }}\n"
           f"    var j = 0\n    while j < {n} {{\n        if j % 10 != 0 {{ let _ = m.remove(j) }}\n        j = j + 1\n    }}\n"
           "    var total = 0\n    var rounds = 0\n    while rounds < 20 {\n"
           "        for k, v in m.entries() {\n            total = total + v\n        }\n        rounds = rounds + 1\n    }\n"
           "    print(m.len(), total)\n}\n")
    kept = [k for k in range(n) if k % 10 == 0]
    return src, lines(f"{len(kept)} {20 * sum(kept)}")


for _wid, _fn, _sizes, _desc in [
    ("coll_list_build_index", coll_list_build_index, (100_000, 1_000_000), "List: push-built, read by index (IndexGet)."),
    ("coll_list_for", coll_list_for, (100_000, 1_000_000), "List: for and enumerate with continue (IterInit/IterNext)."),
    ("coll_map_count", coll_map_count, (100_000, 1_000_000), "Map word count: get (Option) + index write."),
    ("coll_map_long_keys", coll_map_long_keys, (100_000,), "Map with 64-byte shared-prefix String keys (key work)."),
    ("coll_map_record_keys", coll_map_record_keys, (100_000,), "Map with record keys (composite key work), 1,000 keys."),
    ("coll_set_membership", coll_set_membership, (100_000, 1_000_000), "Set contains/insert/remove (native boundary)."),
    ("coll_nested", coll_nested, (100_000,), "Nested List<Map<Int, List<Int>>> built by literals and pushes."),
    ("coll_churn", coll_churn, (100_000,), "Ownership churn: literal, weak, clone, clear, release per iteration."),
    ("coll_map_iter_after_removal", coll_map_iter_after_removal, (100_000,), "Map entries iteration after removing 90%."),
]:
    for _n in _sizes:
        _src, _exp = _fn(_n)
        _id = f"{_wid}_{_n // 1000}k"
        workload(_id, 1, "collections", f"{_desc} n={_n}.", {"main.pr": _src}, _exp, iters=10, warmup=2,
                 tags=["collections", "layer-b"])
        workload(_id + "_metered", 1, "collections-metered", f"{_desc} n={_n}; finite step budget.",
                 {"main.pr": _src}, _exp, iters=10, warmup=2, max_steps=4_000_000_000,
                 tags=["collections", "layer-b", "metered"])


# --- collections with controlled CARDINALITY (distinct live keys), separate from operation count ----------------------
# Each family has a build-only workload and a build+steady-state workload over the same cardinality, so the steady-state
# cost is the difference. Keys: Int (multiplicative scatter), and String from a generated literal table (strings cannot
# be built at run time): heterogeneous keys and keys sharing a 48-byte prefix.
def scatter(i, n):
    return (i * 7919) % (n * 4) + 1  # distinct for i < n (7919 prime, coprime with 4n unless n is its multiple)


def card_int(kind, n, phase):
    ops = 200_000
    build = (f"    let m: {'Map<Int, Int>' if kind == 'map' else 'Set<Int>'} = {'[:]' if kind == 'map' else 'Set::new()'}\n"
             f"    var i = 0\n    while i < {n} {{\n"
             + (f"        m[(i * 7919) % {n * 4} + 1] = i\n" if kind == "map" else f"        s_ins(m, (i * 7919) % {n * 4} + 1)\n")
             + "        i = i + 1\n    }\n")
    if kind == "set":
        build = build.replace("let m:", "let m:").replace("s_ins(m, ", "m.insert(").replace("+ 1)\n", "+ 1)\n")
        build = build.replace("        m.insert(", "        let _ = m.insert(")
    body = build
    keys = [scatter(i, n) for i in range(n)]
    present = set(keys)
    if phase == "build":
        body += "    print(m.len())\n"
        exp = f"{n}"
    else:
        # steady state: `ops` lookups alternating hit (an existing key) and miss (an even key never inserted when 4n
        # spacing leaves gaps), then remove and reinsert a tenth of the keys, then iterate.
        look = "m.contains_key(k)" if kind == "map" else "m.contains(k)"
        body += (f"    var hits = 0\n    var j = 0\n    while j < {ops} {{\n"
                 f"        var k = {n * 4 + 2} + j % 1000\n"
                 f"        if j % 2 == 0 {{ k = (((j / 2) % {n}) * 7919) % {n * 4} + 1 }}\n"
                 f"        if {look} {{ hits = hits + 1 }}\n        j = j + 1\n    }}\n")
        if kind == "map":
            body += (f"    var r = 0\n    while r < {max(1, n // 10)} {{\n        let k = (r * 7919) % {n * 4} + 1\n"
                     "        let v = m.remove(k)\n        m[k] = r\n        r = r + 1\n    }\n"
                     "    var total = 0\n    for k, v in m.entries() { total = total + 1 }\n")
        else:
            body += (f"    var r = 0\n    while r < {max(1, n // 10)} {{\n        let k = (r * 7919) % {n * 4} + 1\n"
                     "        let a = m.remove(k)\n        let b = m.insert(k)\n        r = r + 1\n    }\n"
                     "    var total = 0\n    for k in m { total = total + 1 }\n")
        body += "    print(m.len(), hits, total)\n"
        exp = f"{n} {ops // 2} {n}"
    return "fn main() {\n" + body + "}\n", lines(exp)


def card_str(n, shared, phase):
    pre = "p" * 48 if shared else ""
    ks = [f"{pre}{(i * 2654435761) % (1 << 32):08x}k{i}" for i in range(n)]
    tab = "[" + ", ".join(f'"{k}"' for k in ks) + "]"
    body = (f"    let keys: List<String> = {tab}\n    let m: Map<String, Int> = [:]\n"
            f"    var i = 0\n    while i < {n} {{\n        m[keys[i]] = i\n        i = i + 1\n    }}\n")
    ops = 200_000
    if phase == "build":
        body += "    print(m.len())\n"
        exp = f"{n}"
    else:
        body += (f"    var hits = 0\n    var j = 0\n    while j < {ops} {{\n"
                 f"        if m.contains_key(keys[j % {n}]) {{ hits = hits + 1 }}\n        j = j + 1\n    }}\n"
                 '    if m.contains_key("absent-key") { hits = hits + 1 }\n'
                 "    print(m.len(), hits)\n")
        exp = f"{n} {ops}"
    return "fn main() {\n" + body + "}\n", lines(exp)


def card_nested(n, phase):
    body = (f"    let m: Map<Int, List<Int>> = [:]\n    var i = 0\n    while i < {n} {{\n"
            "        m[i] = [i, i + 1, i + 2]\n        i = i + 1\n    }\n")
    if phase == "build":
        body += "    print(m.len())\n"; exp = f"{n}"
    else:
        body += (f"    var t = 0\n    var j = 0\n    while j < 200000 {{\n        t = t + m[j % {n}][1]\n        j = j + 1\n    }}\n"
                 "    print(m.len(), t)\n")
        exp = f"{n} {sum((j % n) + 1 for j in range(200_000))}"
    return "fn main() {\n" + body + "}\n", lines(exp)


_card = []
for _n in (10, 1_000, 100_000, 1_000_000):
    for _kind in ("map", "set"):
        for _ph in ("build", "steady"):
            _card.append((f"card_{_kind}_int_{_n}_{_ph}", lambda k=_kind, n=_n, ph=_ph: card_int(k, n, ph),
                          f"{_kind.capitalize()}<Int> with {_n} distinct keys: {_ph}."))
for _n in (10, 1_000, 10_000):
    for _shared in (False, True):
        for _ph in ("build", "steady"):
            _card.append((f"card_map_str{'_prefix' if _shared else ''}_{_n}_{_ph}",
                          lambda n=_n, sh=_shared, ph=_ph: card_str(n, sh, ph),
                          f"Map<String, Int> with {_n} distinct {'shared-prefix ' if _shared else ''}keys: {_ph}."))
for _n in (1_000, 100_000):
    for _ph in ("build", "steady"):
        _card.append((f"card_nested_{_n}_{_ph}", lambda n=_n, ph=_ph: card_nested(n, ph),
                      f"Map<Int, List<Int>> with {_n} heap-valued entries: {_ph}."))
for _id, _f, _desc in _card:
    _src, _exp = _f()
    workload(_id, 1, "collections-cardinality", _desc, {"main.pr": _src}, _exp, iters=5, warmup=1,
             tags=["collections", "layer-b", "cardinality"])
    workload(_id + "_metered", 1, "collections-cardinality-metered", _desc + " Finite step budget.", {"main.pr": _src},
             _exp, iters=5, warmup=1, max_steps=4_000_000_000, tags=["collections", "layer-b", "cardinality", "metered"])


# --- String hit/miss/churn and order/content checksums against an independent model ------------------------------------
# The String cardinality workloads above perform only successful lookups; these mirror the Int steady state: alternating
# hit and miss lookups (misses from a disjoint literal table), removal and reinsertion of a tenth of the keys, and an
# iteration whose checksum depends on insertion ORDER and stored VALUES (position-weighted), computed here by a model.
def str_keys(n, shared, salt):
    pre = "p" * 48 if shared else ""
    return [f"{pre}{((i + salt) * 2654435761) % (1 << 32):08x}{salt}k{i}" for i in range(n)]


def card_str_churn(n, shared):
    ks = str_keys(n, shared, 0); miss = str_keys(min(n, 1000), shared, 7)
    ops = 100_000; tenth = max(1, n // 10)
    src = ("fn main() {\n"
           f"    let keys: List<String> = [{', '.join(repr(k).replace(chr(39), chr(34)) for k in ks)}]\n"
           f"    let absent: List<String> = [{', '.join(repr(k).replace(chr(39), chr(34)) for k in miss)}]\n"
           "    let m: Map<String, Int> = [:]\n"
           f"    var i = 0\n    while i < {n} {{\n        m[keys[i]] = i\n        i = i + 1\n    }}\n"
           f"    var hits = 0\n    var j = 0\n    while j < {ops} {{\n"
           f"        if j % 2 == 0 {{\n            if m.contains_key(keys[(j / 2) % {n}]) {{ hits = hits + 1 }}\n"
           f"        }} else {{\n            if m.contains_key(absent[j % {len(miss)}]) {{ hits = hits + 1000000 }}\n        }}\n"
           "        j = j + 1\n    }\n"
           f"    var r = 0\n    while r < {tenth} {{\n        let v = m.remove(keys[r])\n        m[keys[r]] = r + {n}\n        r = r + 1\n    }}\n"
           "    var pos = 0\n    var check = 0\n"
           "    for k, v in m.entries() {\n        check = (check * 31 + v * (pos % 97 + 1)) % 1000000007\n        pos = pos + 1\n    }\n"
           "    print(m.len(), hits, check)\n}\n")
    order = list(range(tenth, n)) + list(range(tenth))  # reinserted keys move to the end, in reinsertion order
    vals = {i: i for i in range(n)}
    for r in range(tenth): vals[r] = r + n
    check = 0
    for pos, i in enumerate(order):
        check = (check * 31 + vals[i] * (pos % 97 + 1)) % 1000000007
    return src, lines(f"{n} {ops // 2} {check}")


def set_order_check(n):
    # Set<Int> with scattered keys: insertion order and membership after removal/reinsertion, checksum by position.
    key = lambda i: (i * 7919) % (n * 4) + 1
    tenth = max(1, n // 10)
    src = ("fn main() {\n    let s: Set<Int> = Set::new()\n"
           f"    var i = 0\n    while i < {n} {{\n        let _ = s.insert((i * 7919) % {n * 4} + 1)\n        i = i + 1\n    }}\n"
           f"    var r = 0\n    while r < {tenth} {{\n        let k = (r * 7919) % {n * 4} + 1\n        let a = s.remove(k)\n        let b = s.insert(k)\n        r = r + 1\n    }}\n"
           "    var pos = 0\n    var check = 0\n"
           "    for e in s {\n        check = (check * 31 + e * (pos % 97 + 1)) % 1000000007\n        pos = pos + 1\n    }\n"
           "    print(s.len(), check)\n}\n")
    order = [key(i) for i in range(tenth, n)] + [key(r) for r in range(tenth)]
    check = 0
    for pos, e in enumerate(order):
        check = (check * 31 + e * (pos % 97 + 1)) % 1000000007
    return src, lines(f"{n} {check}")


_cp7 = []
for _n in (10, 1_000, 10_000):
    for _sh in (False, True):
        _cp7.append((f"card_map_str{'_prefix' if _sh else ''}_{_n}_churn", lambda n=_n, sh=_sh: card_str_churn(n, sh),
                     f"Map<String, Int>, {_n} {'shared-prefix ' if _sh else ''}keys: hit/miss lookups, churn, ordered checksum."))
for _n in (1_000, 100_000, 1_000_000):
    _cp7.append((f"card_set_int_{_n}_order", lambda n=_n: set_order_check(n), f"Set<Int>, {_n} keys: churn and ordered checksum."))
for _id, _f, _desc in _cp7:
    _src, _exp = _f()
    workload(_id, 1, "collections-cardinality", _desc, {"main.pr": _src}, _exp, iters=5, warmup=1,
             tags=["collections", "layer-b", "cardinality", "model-checked"])
    workload(_id + "_metered", 1, "collections-cardinality-metered", _desc + " Finite step budget.", {"main.pr": _src},
             _exp, iters=5, warmup=1, max_steps=4_000_000_000, tags=["collections", "layer-b", "cardinality", "metered", "model-checked"])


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
