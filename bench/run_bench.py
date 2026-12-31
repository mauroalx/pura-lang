#!/usr/bin/env python3
"""Reproducible benchmark driver for Pura (standard library only).

Subcommands:
  run      Build a candidate commit, generate the workloads and measure them. Writes a self-describing results
           directory: environment, build identities, workload hashes, raw samples (JSON lines) and a summary.
  compare  Compare two results directories (median ratios with dispersion); never across methodology or workload
           versions.

Measurement modes (`--mode`):
  stages   The per-stage timer (`crates/pura-cli/examples/bench_stages`): lexing, parsing, resolution, analysis,
           constants, lowering, encoding, decoding, verification, VM execution and teardown, timed in one process
           over in-memory sources.
  cli      End-to-end `pura run main.pr` processes: wall time, user and system CPU time and peak RSS of the child
           (from wait4), with the program's output and exit status checked.
  perf     `perf stat` hardware counters of end-to-end runs (separate runs: counting perturbs timing).

Builds: the `pura` binary is built from a pristine `git archive` of the candidate. The stage timer is built from a
second extraction of the candidate with the harness's timer source and manifest line overlaid (the library code under
test stays the candidate's). Each build lives in a directory keyed by the candidate's tree, the toolchain and the
harness version; a stamp records the binaries' SHA-256 and is re-checked before reuse.
"""
import argparse
import datetime
import hashlib
import json
import os
import platform
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

METHODOLOGY_VERSION = 4  # v4: a workload's step budget applies in every mode (before: only the stage timer); v3: interleaved paired comparison (`interleave`); v2: peak RSS from GNU time
HARNESS_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_DIR = os.path.dirname(HARNESS_DIR)
TIMER_REL = "crates/pura-cli/examples/bench_stages/main.rs"
# For candidates whose VM `Limits` predates the execution-step policy (a plain `max_steps` field), the timer's
# step-policy block is replaced by this equivalent, so one timer source measures old and new candidates alike.
LEGACY_STEP_API = """fn set_step_budget(limits: &mut Limits, steps: Option<u64>) -> String {
    if let Some(s) = steps {
        limits.max_steps = s;
    }
    format!("finite:{}", limits.max_steps)
}
"""
DEV_DEP_LINE = 'pura-lexer = { path = "../pura-lexer" }'


def sh(cmd, **kw):
    r = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if r.returncode != 0:
        raise SystemExit(f"command failed ({r.returncode}): {' '.join(cmd)}\n{r.stderr[-2000:]}")
    return r.stdout


def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def harness_identity():
    h = hashlib.sha256()
    for rel in ["bench/run_bench.py", "bench/gen_workloads.py", TIMER_REL]:
        with open(os.path.join(REPO_DIR, rel), "rb") as f:
            h.update(rel.encode() + b"\0" + f.read())
    return h.hexdigest()


def toolchain():
    return {"rustc": sh(["rustc", "-vV"]).strip(), "cargo": sh(["cargo", "-V"]).strip()}


def read(p, default=""):
    try:
        with open(p) as f:
            return f.read().strip()
    except OSError:
        return default


def environment(cpu):
    cpuinfo = read("/proc/cpuinfo")
    model = next((l.split(":", 1)[1].strip() for l in cpuinfo.splitlines() if l.startswith("model name")), "")
    mhz = [float(l.split(":", 1)[1]) for l in cpuinfo.splitlines() if l.startswith("cpu MHz")]
    env = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "host_kernel": platform.release(),
        "platform": platform.platform(),
        "machine": platform.machine(),
        "cpu_model": model,
        "logical_cpus": os.cpu_count(),
        "pinned_cpu": cpu,
        "pinned_cpu_max_khz": read(f"/sys/devices/system/cpu/cpu{cpu}/cpufreq/cpuinfo_max_freq") if cpu is not None else None,
        "pinned_cpu_kind": ("performance" if cpu is not None and str(cpu) in expand(read("/sys/devices/cpu_core/cpus"))
                            else "efficiency" if cpu is not None and str(cpu) in expand(read("/sys/devices/cpu_atom/cpus"))
                            else "unknown"),
        "scaling_governor": read(f"/sys/devices/system/cpu/cpu{cpu or 0}/cpufreq/scaling_governor"),
        "intel_no_turbo": read("/sys/devices/system/cpu/intel_pstate/no_turbo", "n/a"),
        "cpu_mhz_snapshot": {"min": min(mhz) if mhz else None, "max": max(mhz) if mhz else None},
        "loadavg": read("/proc/loadavg"),
        "mem_available_kib": next((int(l.split()[1]) for l in read("/proc/meminfo").splitlines()
                                   if l.startswith("MemAvailable:")), None),
        "perf_event_paranoid": read("/proc/sys/kernel/perf_event_paranoid"),
        "python": sys.version.split()[0],
        "gnu_time": subprocess.run([GNU_TIME, "--version"], capture_output=True, text=True).stdout.splitlines()[:1],
        "rustflags": os.environ.get("RUSTFLAGS", ""),
    }
    env.update(toolchain())
    return env


def expand(cpus):
    out = set()
    for part in filter(None, cpus.split(",")):
        a, _, b = part.partition("-")
        out.update(str(i) for i in range(int(a), int(b or a) + 1))
    return out


def build(candidate, cache):
    tree = sh(["git", "-C", REPO_DIR, "rev-parse", f"{candidate}^{{tree}}"]).strip()
    commit = sh(["git", "-C", REPO_DIR, "rev-parse", f"{candidate}^{{commit}}"]).strip()
    tc = toolchain()
    # The build depends on the tree, the toolchain and the stage timer's source only (not on the driver or generator).
    timer_sha = sha256_file(os.path.join(REPO_DIR, TIMER_REL))
    key = hashlib.sha256(json.dumps([tree, tc, timer_sha], sort_keys=True).encode()).hexdigest()[:20]
    bdir = os.path.join(cache, "builds", f"{tree[:12]}-{key}")
    stamp_p = os.path.join(bdir, "stamp.json")
    pura = os.path.join(bdir, "pristine", "target", "release", "pura")
    timer = os.path.join(bdir, "overlay", "target", "release", "examples", "bench_stages")
    if os.path.exists(stamp_p):
        stamp = json.load(open(stamp_p))
        if (stamp.get("tree") == tree and stamp.get("toolchain") == tc and os.path.exists(pura) and os.path.exists(timer)
                and sha256_file(pura) == stamp["pura_sha256"] and sha256_file(timer) == stamp["bench_stages_sha256"]):
            stamp["reused"] = True
            return stamp, pura, timer
        shutil.rmtree(bdir)
    os.makedirs(bdir)
    env = dict(os.environ)
    env.pop("RUSTC_WRAPPER", None)
    env["CARGO_INCREMENTAL"] = "0"
    # Pristine: the candidate exactly as committed.
    src = os.path.join(bdir, "pristine")
    os.makedirs(src)
    subprocess.run(f"git -C '{REPO_DIR}' archive '{commit}' | tar -x -C '{src}'", shell=True, check=True)
    sh(["cargo", "build", "--release", "--locked", "--offline", "-p", "pura-cli", "--bin", "pura"], cwd=src, env=env)
    # Overlay: the candidate plus the harness's stage timer (and its manifest line, when absent).
    ov = os.path.join(bdir, "overlay")
    os.makedirs(ov)
    subprocess.run(f"git -C '{REPO_DIR}' archive '{commit}' | tar -x -C '{ov}'", shell=True, check=True)
    os.makedirs(os.path.dirname(os.path.join(ov, TIMER_REL)), exist_ok=True)
    timer_src = open(os.path.join(REPO_DIR, TIMER_REL)).read()
    legacy_api = "pub max_steps" in open(os.path.join(ov, "crates/pura-vm/src/limits.rs")).read()
    if legacy_api:
        a = timer_src.index("// BEGIN STEP-POLICY API")
        b = timer_src.index("// END STEP-POLICY API")
        timer_src = timer_src[:a] + "// LEGACY STEP API (candidate predates StepPolicy)\n" + LEGACY_STEP_API + timer_src[b:]
    # A candidate that predates the collection natives has no `NativeHost::with_collections`: the timer's host is then
    # the catalog alone (exactly what that candidate's own `pura run` uses).
    no_collections = "fn with_collections" not in open(os.path.join(ov, "crates/pura-vm/src/native/collections.rs")).read() \
        if os.path.exists(os.path.join(ov, "crates/pura-vm/src/native/collections.rs")) else True
    if no_collections:
        if timer_src.count("\n    .with_collections();") != 1:
            raise SystemExit("stage timer: collection-host line not found for a candidate without collections")
        timer_src = timer_src.replace("\n    .with_collections();", ";", 1)
    open(os.path.join(ov, TIMER_REL), "w").write(timer_src)
    manifest = os.path.join(ov, "crates/pura-cli/Cargo.toml")
    text = open(manifest).read()
    overlaid_manifest = DEV_DEP_LINE not in text
    if overlaid_manifest:
        text = text.replace("\n[lints]", f"\n[dev-dependencies]\n{DEV_DEP_LINE}\n\n[lints]", 1)
        open(manifest, "w").write(text)
    sh(["cargo", "build", "--release", "--offline", "-p", "pura-cli", "--example", "bench_stages"], cwd=ov, env=env)
    stamp = {
        "candidate": commit, "tree": tree, "toolchain": tc, "harness": harness_identity(),
        "profile": "release", "cargo_incremental": "0", "rustflags": env.get("RUSTFLAGS", ""),
        "cargo_lock_sha256": sha256_file(os.path.join(src, "Cargo.lock")),
        "pura_sha256": sha256_file(pura), "bench_stages_sha256": sha256_file(timer),
        "timer_overlay": {"source": TIMER_REL, "manifest_line_added": overlaid_manifest,
                          "legacy_step_api": legacy_api, "host_without_collections": no_collections},
        "built_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(), "reused": False,
    }
    json.dump(stamp, open(stamp_p, "w"), indent=1)
    return stamp, pura, timer


def wrapped(cmd, cpu, mem):
    """`cmd` under an address-space limit (prlimit) and CPU pinning (taskset); both exec in place."""
    pin = ["taskset", "-c", str(cpu)] if cpu is not None else []
    return ["prlimit", f"--as={mem}", "--"] + pin + cmd


# On Linux a process's peak RSS (`ru_maxrss`) includes the peak of the image it replaced at exec, so a process
# spawned by this driver would report at least the driver's own resident size. Peak RSS is therefore read from GNU
# time, which forks the measured process from its own small image (its floor, about 2 MiB, is recorded per run).
GNU_TIME = "/usr/bin/time"


def run_cli(pura, wdir, cpu, mem, out_path, extra=()):
    """One end-to-end run (`pura run main.pr` plus `extra` options); returns the sample dict."""
    tfile = out_path + ".time"
    with open(out_path, "wb") as out, open(out_path + ".err", "wb") as err:
        t0 = time.perf_counter_ns()
        p = subprocess.Popen([GNU_TIME, "-f", "%M %x", "-o", tfile, "--"] +
                             wrapped([pura, "run", "main.pr", *extra], cpu, mem),
                             cwd=wdir, stdout=out, stderr=err, stdin=subprocess.DEVNULL)
        _, status, ru = os.wait4(p.pid, 0)
        t1 = time.perf_counter_ns()
        p.returncode = os.waitstatus_to_exitcode(status)
    fields = open(tfile).read().split()
    os.remove(tfile)
    return {"wall_ns": t1 - t0, "user_s": ru.ru_utime, "sys_s": ru.ru_stime, "maxrss_kib": int(fields[-2]),
            "exit": int(fields[-1]), "wrapper_exit": p.returncode}


PERF_EVENTS = ["instructions", "cycles", "branches", "branch-misses", "cache-misses", "page-faults"]


def perf_events(cpu):
    core = cpu is not None and str(cpu) in expand(read("/sys/devices/cpu_core/cpus"))
    return [(f"cpu_core/{e}/u" if core and e != "page-faults" else (f"{e}:u" if e != "page-faults" else e))
            for e in PERF_EVENTS]


def step_args(m):
    """The `pura run` options of a workload: its finite step budget, when it has one (in every mode)."""
    return ["--max-steps", str(m["max_steps"])] if m["max_steps"] else []


def run_perf(pura, wdir, cpu, mem, out_path, extra=()):
    evs = perf_events(cpu)
    with open(out_path, "wb") as out:
        r = subprocess.run(wrapped(["perf", "stat", "-x", ",", "-e", ",".join(evs), "--", pura, "run", "main.pr",
                                    *extra], cpu, mem),
                           cwd=wdir, stdout=out, stderr=subprocess.PIPE, stdin=subprocess.DEVNULL, text=True)
    counters = {}
    for line in r.stderr.splitlines():
        f = line.split(",")
        if len(f) >= 3 and f[2]:
            name = perf_name(f[2])
            counters[name] = None if f[0] in ("<not counted>", "<not supported>") else float(f[0])
    s = {"exit": r.returncode, "counters": counters, "events": evs}
    # A refused or failed `perf stat` (for example counters denied by `perf_event_paranoid`) is kept with its message,
    # so the run can fail closed with the reason instead of reporting an empty counter table.
    if r.returncode != 0 or any(counters.get(perf_name(e)) is None for e in evs):
        s["stderr_head"] = r.stderr[:600]
    return s


def perf_name(event):
    """The counter name `run_perf` records for a requested event."""
    return event.replace("cpu_core/", "").replace("/u", "").replace(":u", "")


def perf_failures(samples):
    """Why a perf-mode measurement is unusable (empty when every sample exited 0 and counted every requested event)."""
    why = []
    if not samples:
        why.append("no perf sample")
    for k, s in enumerate(samples):
        missing = [perf_name(e) for e in s["events"] if s["counters"].get(perf_name(e)) is None]
        if s["exit"] != 0 or missing:
            head = s.get("stderr_head", "").strip().splitlines()
            why.append(f"sample {k}: exit {s['exit']}" + (f", not counted: {', '.join(missing)}" if missing else "") +
                       (f"; perf said: {' '.join(x.strip() for x in head[:3])[:240]}" if head else ""))
    return why


def stats(xs):
    xs = sorted(xs)
    n = len(xs)
    med = statistics.median(xs)
    mad = statistics.median([abs(x - med) for x in xs])
    q = (lambda p: xs[min(n - 1, max(0, round(p * (n - 1))))])
    return {"n": n, "median": med, "mad": mad, "min": xs[0], "max": xs[-1], "p10": q(0.1), "p90": q(0.9),
            "mean": statistics.fmean(xs), "stdev": statistics.stdev(xs) if n > 1 else 0.0}


def cmd_run(a):
    cache = os.path.abspath(a.cache)
    os.makedirs(cache, exist_ok=True)
    out = os.path.abspath(a.out)
    if os.path.exists(out):
        raise SystemExit(f"results directory exists: {out}")
    os.makedirs(os.path.join(out, "raw"))
    stamp, pura, timer = build(a.candidate, cache)
    wroot = os.path.join(cache, "workloads", stamp["harness"][:16])
    if not os.path.isdir(wroot):
        sh([sys.executable, os.path.join(HARNESS_DIR, "gen_workloads.py"), wroot])
    metas = {d: json.load(open(os.path.join(wroot, d, "workload.json"))) for d in sorted(os.listdir(wroot))}
    selected = a.workloads.split(",") if a.workloads else [w for w, m in metas.items() if "long" not in m["tags"]]
    for w in selected:
        if w not in metas:
            raise SystemExit(f"unknown workload {w}")
    modes = a.mode.split(",")
    env_before = environment(a.cpu)
    rng = random.Random(a.seed)
    summary = {"methodology_version": METHODOLOGY_VERSION, "label": a.label, "build": stamp,
               "environment_before": env_before, "seed": a.seed, "modes": modes, "workloads": {}}
    order = []
    for w in selected:
        m = metas[w]
        wdir = os.path.join(wroot, w)
        expected = open(os.path.join(wdir, "expected.out"), "rb").read()
        res = {"meta": m, "results": {}}
        iters = a.iters or m["iters"]
        warm = m["warmup"] if a.warmup is None else a.warmup
        if "stages" in modes:
            cmd = [timer, "--dir", wdir, "--iters", str(iters), "--warmup", str(warm), "--stages", m["stages"],
                   "--program-output", os.path.join(out, "raw", f"{w}.stages.out")]
            if m["max_steps"]:
                cmd += ["--max-steps", str(m["max_steps"])]
            if m["conformance"]:
                cmd += ["--conformance"]
            t0 = time.time()
            r = subprocess.run(wrapped(cmd, a.cpu, a.mem), capture_output=True, text=True)
            order.append(["stages", w, t0])
            open(os.path.join(out, "raw", f"{w}.stages.jsonl"), "w").write(r.stdout)
            recs = [json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")]
            got = open(os.path.join(out, "raw", f"{w}.stages.out"), "rb").read() if os.path.exists(
                os.path.join(out, "raw", f"{w}.stages.out")) else b""
            summ = next((x for x in recs if x["type"] == "summary"), {})
            per = {}
            for x in recs:
                if x["type"] == "sample" and not x["warmup"]:
                    per.setdefault(x["stage"], {"ns": [], "peak_kib": []})
                    per[x["stage"]]["ns"].append(x["ns"])
                    per[x["stage"]]["peak_kib"].append(x["peak_kib"])
            res["results"]["stages"] = {
                "exit": r.returncode, "outcome": summ.get("outcome"), "encoded_bytes": summ.get("encoded_bytes"),
                "output_correct": got == expected,
                "stages": {s: {"ns": stats(v["ns"]), "peak_kib": stats(v["peak_kib"])} for s, v in per.items()},
            }
        if "cli" in modes and m["cli"]:
            samples = []
            plan = ["warmup"] * warm + ["sample"] * iters
            for k, kind in enumerate(plan):
                op = os.path.join(out, "raw", f"{w}.cli.{k}.out")
                t0 = time.time()
                s = run_cli(pura, wdir, a.cpu, a.mem, op, step_args(m))
                order.append(["cli", w, t0])
                s["output_correct"] = open(op, "rb").read() == expected
                s["kind"] = kind
                samples.append(s)
                if k > 0:
                    os.remove(op)
                    os.remove(op + ".err")
            with open(os.path.join(out, "raw", f"{w}.cli.jsonl"), "w") as f:
                for s in samples:
                    f.write(json.dumps(s) + "\n")
            ss = [s for s in samples if s["kind"] == "sample"]
            res["results"]["cli"] = {
                "all_exit_zero": all(s["exit"] == 0 for s in samples),
                "all_output_correct": all(s["output_correct"] for s in samples),
                "wall_ns": stats([s["wall_ns"] for s in ss]), "user_s": stats([s["user_s"] for s in ss]),
                "sys_s": stats([s["sys_s"] for s in ss]), "maxrss_kib": stats([s["maxrss_kib"] for s in ss]),
            }
        if "perf" in modes and m["cli"]:
            samples = []
            for k in range(a.perf_iters):
                op = os.path.join(out, "raw", f"{w}.perf.{k}.out")
                samples.append(run_perf(pura, wdir, a.cpu, a.mem, op, step_args(m)))
                os.remove(op)
            with open(os.path.join(out, "raw", f"{w}.perf.jsonl"), "w") as f:
                for s in samples:
                    f.write(json.dumps(s) + "\n")
            names = sorted({k for s in samples for k in s["counters"]})
            res["results"]["perf"] = {
                "all_exit_zero": all(s["exit"] == 0 for s in samples), "events": samples[0]["events"] if samples else [],
                "failures": perf_failures(samples),
                "counters": {k: stats([s["counters"][k] for s in samples if s["counters"].get(k) is not None])
                             for k in names if any(s["counters"].get(k) is not None for s in samples)},
            }
        summary["workloads"][w] = res
    summary["environment_after"] = environment(a.cpu)
    summary["sample_order"] = order
    json.dump(summary, open(os.path.join(out, "summary.json"), "w"), indent=1)
    write_report(summary, os.path.join(out, "report.md"))
    bad = [w for w, r in summary["workloads"].items()
           if ("stages" in r["results"] and not (r["results"]["stages"]["output_correct"] and r["results"]["stages"]["exit"] == 0))
           or ("cli" in r["results"] and not (r["results"]["cli"]["all_output_correct"] and r["results"]["cli"]["all_exit_zero"]))]
    # Perf mode fails closed: a sample that exited non-zero or did not count a requested event makes the run fail,
    # with perf's own message (a counter table with missing events is not a measurement).
    perf_bad = {w: r["results"]["perf"]["failures"] for w, r in summary["workloads"].items()
                if "perf" in r["results"] and r["results"]["perf"]["failures"]}
    for w, why in perf_bad.items():
        print(f"PERF FAILED: {w}: " + " | ".join(why), file=sys.stderr)
    bad += [w for w in perf_bad if w not in bad]
    print(f"results: {out}" + (f"; INCORRECT OR FAILED: {', '.join(bad)}" if bad else "; all outputs correct"))
    return 1 if bad else 0


def fmt_ns(ns):
    return f"{ns / 1e6:.3f} ms" if ns < 1e9 else f"{ns / 1e9:.3f} s"


def write_report(s, path):
    b = s["build"]
    lines = [f"# Benchmark results — {s['label']}", "",
             f"- Candidate `{b['candidate']}` (tree `{b['tree']}`); methodology v{s['methodology_version']}; harness `{b['harness'][:16]}`",
             f"- `pura` sha256 `{b['pura_sha256'][:16]}`; stage timer sha256 `{b['bench_stages_sha256'][:16]}`; build reused: {b['reused']}",
             f"- Toolchain: {b['toolchain']['rustc'].splitlines()[0]}; CPU {s['environment_before']['cpu_model']}, pinned "
             f"{s['environment_before']['pinned_cpu']} ({s['environment_before']['pinned_cpu_kind']}); governor "
             f"{s['environment_before']['scaling_governor']}; load before/after {s['environment_before']['loadavg']} / "
             f"{s['environment_after']['loadavg']}", ""]
    for w, r in s["workloads"].items():
        lines.append(f"## {w} (v{r['meta']['version']}, `{r['meta']['content_sha256'][:12]}`)")
        if "cli" in r["results"]:
            c = r["results"]["cli"]
            lines.append(f"- CLI: wall median {fmt_ns(c['wall_ns']['median'])} (MAD {fmt_ns(c['wall_ns']['mad'])}, "
                         f"n={c['wall_ns']['n']}), user {c['user_s']['median']:.3f} s, peak RSS {c['maxrss_kib']['median']:.0f} KiB; "
                         f"outputs correct: {c['all_output_correct']}, exits 0: {c['all_exit_zero']}")
        if "stages" in r["results"]:
            st = r["results"]["stages"]
            parts = ", ".join(f"{k} {fmt_ns(v['ns']['median'])}" for k, v in st["stages"].items())
            lines.append(f"- Stages (median): {parts}; encoded {st['encoded_bytes']} B; output correct: {st['output_correct']}")
        if "perf" in r["results"]:
            pc = r["results"]["perf"]["counters"]
            lines.append("- perf (median): " + ", ".join(f"{k} {v['median']:.4g}" for k, v in pc.items()))
        lines.append("")
    open(path, "w").write("\n".join(lines))


def cmd_interleave(a):
    """Paired comparison: every round runs each candidate once (rotating the order), end to end, timed and counted."""
    cache = os.path.abspath(a.cache)
    out = os.path.abspath(a.out)
    if os.path.exists(out):
        raise SystemExit(f"results directory exists: {out}")
    os.makedirs(os.path.join(out, "raw"))
    cands = []
    for spec in a.candidates.split(","):
        # `label=commit` or `label=commit+steps=N`: the latter runs `pura run --max-steps N` (a finite step budget,
        # for candidates that support the option), so one candidate can be measured in both execution modes.
        label, _, rest = spec.partition("=")
        commit, _, opt = rest.partition("+")
        extra = []
        if opt:
            key, _, val = opt.partition("=")
            if key != "steps" or not val.isdigit():
                raise SystemExit(f"bad candidate option: {spec}")
            extra = ["--max-steps", val]
        stamp, pura, timer = build(commit, cache)
        cands.append({"label": label, "stamp": stamp, "pura": pura, "timer": timer, "extra": extra})
    wroot = os.path.join(cache, "workloads", cands[0]["stamp"]["harness"][:16])
    if not os.path.isdir(wroot):
        sh([sys.executable, os.path.join(HARNESS_DIR, "gen_workloads.py"), wroot])
    metas = {d: json.load(open(os.path.join(wroot, d, "workload.json"))) for d in sorted(os.listdir(wroot))}
    selected = a.workloads.split(",") if a.workloads else [w for w, m in metas.items() if m["cli"] and "long" not in m["tags"]]
    evs = ["cpu_core/instructions/u", "cpu_core/cycles/u"] if a.cpu is not None and str(a.cpu) in expand(
        read("/sys/devices/cpu_core/cpus")) else ["instructions:u", "cycles:u"]
    summary = {"methodology_version": METHODOLOGY_VERSION, "kind": "interleaved", "label": a.label,
               "candidates": [{"label": c["label"], "build": c["stamp"], "run_options": c["extra"]} for c in cands],
               "environment_before": environment(a.cpu), "rounds": a.rounds, "warmup_rounds": a.warmup_rounds,
               "events": evs, "workloads": {}}
    for w in selected:
        wdir = os.path.join(wroot, w)
        expected = open(os.path.join(wdir, "expected.out"), "rb").read()
        rec = {c["label"]: [] for c in cands}
        for r in range(a.warmup_rounds + a.rounds):
            order = cands[r % len(cands):] + cands[:r % len(cands)]
            for c in order:
                op = os.path.join(out, "raw", f"{w}.{c['label']}.out")
                # A candidate's explicit `steps=` option overrides the workload's own budget.
                s = run_cli(c["pura"], wdir, a.cpu, a.mem, op, c["extra"] or step_args(metas[w]))
                s["output_correct"] = open(op, "rb").read() == expected
                pf = op + ".perf"
                pr = subprocess.run(wrapped(["perf", "stat", "-x", ",", "-o", pf, "-e", ",".join(evs), "--",
                                             c["pura"], "run", "main.pr", *c["extra"]], a.cpu, a.mem),
                                    cwd=wdir, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                cnt = {}
                for line in open(pf).read().splitlines():
                    f = line.split(",")
                    if len(f) >= 3 and f[2] and not line.startswith("#"):
                        try:
                            cnt["instructions" if "instructions" in f[2] else "cycles"] = float(f[0])
                        except ValueError:
                            pass
                s.update(cnt)
                s["perf_exit"] = pr.returncode
                s["round"] = r
                s["warmup"] = r < a.warmup_rounds
                rec[c["label"]].append(s)
                for x in (op, op + ".err", pf):
                    if os.path.exists(x):
                        os.remove(x)
        with open(os.path.join(out, "raw", f"{w}.jsonl"), "w") as f:
            for lab, ss in rec.items():
                for s in ss:
                    f.write(json.dumps(dict(s, candidate=lab)) + "\n")
        base = cands[0]["label"]
        res = {"meta": metas[w], "correct": all(s["output_correct"] and s["exit"] == 0 for ss in rec.values() for s in ss),
               "candidates": {}}
        for c in cands:
            ss = [s for s in rec[c["label"]] if not s["warmup"]]
            bb = [s for s in rec[base] if not s["warmup"]]
            entry = {"wall_ns": stats([s["wall_ns"] for s in ss]), "user_s": stats([s["user_s"] for s in ss]),
                     "maxrss_kib": stats([s["maxrss_kib"] for s in ss])}
            for k in ("instructions", "cycles"):
                if all(k in s for s in ss):
                    entry[k] = stats([s[k] for s in ss])
            if c["label"] != base:
                entry["paired_ratio"] = {}
                for k in ("wall_ns", "user_s", "instructions", "cycles", "maxrss_kib"):
                    pairs = [(x[k], y[k]) for x, y in zip(ss, bb) if k in x and k in y and y[k]]
                    if pairs:
                        entry["paired_ratio"][k] = stats([x / y for x, y in pairs])
            res["candidates"][c["label"]] = entry
        summary["workloads"][w] = res
    summary["environment_after"] = environment(a.cpu)
    json.dump(summary, open(os.path.join(out, "summary.json"), "w"), indent=1)
    lines = [f"# Interleaved comparison — {a.label}", "",
             f"Candidates: " + ", ".join(f"{c['label']} = `{c['stamp']['candidate'][:12]}`" for c in cands) +
             f"; base = {cands[0]['label']}; rounds {a.rounds} (+{a.warmup_rounds} warm-up), order rotated per round.", "",
             "| workload | candidate | wall ratio (median of paired) | p10–p90 | instructions ratio | cycles ratio | RSS ratio |",
             "|---|---|---|---|---|---|---|"]
    for w, r in summary["workloads"].items():
        for lab, e in r["candidates"].items():
            pr = e.get("paired_ratio")
            if not pr:
                continue
            g = lambda k: f"{pr[k]['median']:.3f}" if k in pr else "-"
            lines.append(f"| {w} | {lab} | {g('wall_ns')} | {pr['wall_ns']['p10']:.3f}–{pr['wall_ns']['p90']:.3f} | "
                         f"{g('instructions')} | {g('cycles')} | {g('maxrss_kib')} |")
    open(os.path.join(out, "report.md"), "w").write("\n".join(lines) + "\n")
    bad = [w for w, r in summary["workloads"].items() if not r["correct"]]
    print(f"results: {out}" + (f"; INCORRECT OR FAILED: {', '.join(bad)}" if bad else "; all outputs correct"))
    return 1 if bad else 0


def cmd_compare(a):
    A = json.load(open(os.path.join(a.base, "summary.json")))
    B = json.load(open(os.path.join(a.candidate, "summary.json")))
    if A["methodology_version"] != B["methodology_version"]:
        raise SystemExit("methodology versions differ: not comparable")
    rows = []
    for w in sorted(set(A["workloads"]) & set(B["workloads"])):
        ma, mb = A["workloads"][w]["meta"], B["workloads"][w]["meta"]
        if ma["content_sha256"] != mb["content_sha256"]:
            rows.append((w, "-", "workload content differs: not compared", "", ""))
            continue
        for mode, key in (("cli", "wall_ns"), ("cli", "maxrss_kib")):
            ra, rb = A["workloads"][w]["results"].get(mode), B["workloads"][w]["results"].get(mode)
            if ra and rb:
                x, y = ra[key], rb[key]
                noise = max(x["mad"] / x["median"] if x["median"] else 0, y["mad"] / y["median"] if y["median"] else 0)
                rows.append((w, f"{mode}.{key}", f"{y['median'] / x['median']:.3f}", f"{noise:.3f}", ""))
        sa, sb = A["workloads"][w]["results"].get("stages"), B["workloads"][w]["results"].get("stages")
        if sa and sb:
            for st in sa["stages"]:
                if st in sb["stages"]:
                    x, y = sa["stages"][st]["ns"], sb["stages"][st]["ns"]
                    noise = max(x["mad"] / x["median"], y["mad"] / y["median"])
                    rows.append((w, f"stage.{st}", f"{y['median'] / x['median']:.3f}", f"{noise:.3f}", ""))
    print(f"# Comparison: {A['label']} -> {B['label']} (candidate/base median ratio; relative MAD as noise)")
    print("| workload | metric | ratio | noise |")
    print("|---|---|---|---|")
    for r in rows:
        print(f"| {r[0]} | {r[1]} | {r[2]} | {r[3]} |")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sp = p.add_subparsers(dest="cmd", required=True)
    r = sp.add_parser("run")
    r.add_argument("--candidate", required=True, help="commit to measure (any revision of this repository)")
    r.add_argument("--label", required=True)
    r.add_argument("--out", required=True, help="new results directory")
    r.add_argument("--cache", default=os.path.join(os.path.expanduser("~"), ".cache", "pura-bench"))
    r.add_argument("--mode", default="stages,cli")
    r.add_argument("--workloads", default="", help="comma-separated ids (default: all but those tagged long)")
    r.add_argument("--iters", type=int, default=0, help="override the workload's iteration count")
    r.add_argument("--warmup", type=int, default=None)
    r.add_argument("--perf-iters", type=int, default=5)
    r.add_argument("--cpu", type=int, default=4, help="CPU to pin to (taskset); -1 disables pinning")
    r.add_argument("--mem", type=int, default=4 << 30, help="address-space limit per measured process, bytes")
    r.add_argument("--seed", type=int, default=0)
    i = sp.add_parser("interleave", help="paired, interleaved end-to-end comparison of several candidates")
    i.add_argument("--candidates", required=True, help="label=commit,label=commit,... (the first is the base)")
    i.add_argument("--label", required=True)
    i.add_argument("--out", required=True)
    i.add_argument("--cache", default=os.path.join(os.path.expanduser("~"), ".cache", "pura-bench"))
    i.add_argument("--workloads", default="")
    i.add_argument("--rounds", type=int, default=9)
    i.add_argument("--warmup-rounds", type=int, default=1)
    i.add_argument("--cpu", type=int, default=4)
    i.add_argument("--mem", type=int, default=4 << 30)
    c = sp.add_parser("compare")
    c.add_argument("base")
    c.add_argument("candidate")
    a = p.parse_args()
    if a.cmd == "interleave":
        if a.cpu is not None and a.cpu < 0:
            a.cpu = None
        sys.exit(cmd_interleave(a))
    if a.cmd == "run":
        if a.cpu is not None and a.cpu < 0:
            a.cpu = None
        sys.exit(cmd_run(a))
    cmd_compare(a)


if __name__ == "__main__":
    main()
