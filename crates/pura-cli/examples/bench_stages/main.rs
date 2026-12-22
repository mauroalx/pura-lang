//! Per-stage timing of the compilation pipeline and the VM, for the benchmark harness (`bench/`).
//!
//! An engineering tool, not part of the product: it drives the public library APIs the command-line tool uses, over a
//! workload directory held in memory, and times each stage separately (lexing, parsing, module resolution, semantic
//! analysis, constant evaluation, lowering, encoding, decoding, verification, VM execution, teardown). Sources come
//! from memory, so file loading is not part of any stage here; the end-to-end `pura run` measurement covers it.
//!
//! Usage: `bench_stages --dir DIR [--iters N] [--warmup W] [--max-steps S] [--conformance] [--stages LIST]
//!         [--program-output FILE]`
//!
//! - `DIR/main.pr` is the entry; every other `*.pr` below `DIR` is an application module whose logical path is its
//!   relative path with `/` replaced by `.` (`geo/shapes.pr` is `geo.shapes`); files below `DIR/lib_ALIAS/` belong to
//!   a library package imported as `@ALIAS`.
//! - `--max-steps` overrides only the VM's step budget (default: the VM default); the other VM limits keep their
//!   defaults. `--conformance` uses the conformance native catalog (test resources).
//! - `--stages` selects what is timed: `all` (default) or `vm` (compile once, untimed; time only execution).
//!
//! Output: one JSON object per line on stdout: a header, then one record per (iteration, stage) with the elapsed
//! nanoseconds and the process's resident set (VmRSS) and peak (VmHWM, reset before the stage through
//! `/proc/self/clear_refs` when permitted), then a summary with the program's exit outcome. Warm-up iterations are
//! reported with `"warmup": true`. The program's output of the last iteration goes to `--program-output`.
use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::time::Instant;

use pura_bytecode::{decode, encode, verify};
use pura_compile::{evaluate_program_consts_with_budget, lower_program_with_budget, CompileUnit};
use pura_modules::{
    resolve, AliasRecord, EntryInput, MemoryEntry, MemoryPackage, PackageId, PackageRecord,
    ResolutionLimits, ResolvedProgramInput,
};
use pura_sema::{analyze_modules, AnalysisOptions, BindingLimits, UnitInput};
use pura_vm::{Limits, NativeHost};

const BUDGET: usize = 100;

struct Args {
    dir: PathBuf,
    iters: usize,
    warmup: usize,
    max_steps: Option<u64>,
    conformance: bool,
    vm_only: bool,
    program_output: Option<PathBuf>,
}

fn parse_args() -> Result<Args, String> {
    let mut a = Args {
        dir: PathBuf::new(),
        iters: 5,
        warmup: 1,
        max_steps: None,
        conformance: false,
        vm_only: false,
        program_output: None,
    };
    let mut it = std::env::args().skip(1);
    while let Some(k) = it.next() {
        let mut val = || it.next().ok_or_else(|| format!("missing value for {k}"));
        match k.as_str() {
            "--dir" => a.dir = PathBuf::from(val()?),
            "--iters" => a.iters = val()?.parse().map_err(|e| format!("--iters: {e}"))?,
            "--warmup" => a.warmup = val()?.parse().map_err(|e| format!("--warmup: {e}"))?,
            "--max-steps" => {
                a.max_steps = Some(val()?.parse().map_err(|e| format!("--max-steps: {e}"))?)
            }
            "--conformance" => a.conformance = true,
            "--stages" => {
                a.vm_only = match val()?.as_str() {
                    "all" => false,
                    "vm" => true,
                    s => return Err(format!("--stages: unknown value {s}")),
                }
            }
            "--program-output" => a.program_output = Some(PathBuf::from(val()?)),
            _ => return Err(format!("unknown argument {k}")),
        }
    }
    if a.dir.as_os_str().is_empty() {
        return Err("--dir is required".into());
    }
    if a.iters == 0 {
        return Err("--iters must be at least 1".into());
    }
    Ok(a)
}

/// The workload's sources: (entry bytes, application modules by logical path, libraries by alias).
type Sources = (
    Vec<u8>,
    BTreeMap<String, Vec<u8>>,
    BTreeMap<String, BTreeMap<String, Vec<u8>>>,
);

fn collect(dir: &Path, rel: &Path, out: &mut Vec<(PathBuf, Vec<u8>)>) -> Result<(), String> {
    let mut entries: Vec<_> = fs::read_dir(dir)
        .map_err(|e| format!("{}: {e}", dir.display()))?
        .collect::<Result<_, _>>()
        .map_err(|e| format!("{}: {e}", dir.display()))?;
    entries.sort_by_key(std::fs::DirEntry::file_name);
    for e in entries {
        let p = e.path();
        let r = rel.join(e.file_name());
        let ty = e.file_type().map_err(|e| format!("{}: {e}", p.display()))?;
        if ty.is_dir() {
            collect(&p, &r, out)?;
        } else if ty.is_file() && p.extension().is_some_and(|x| x == "pr") {
            out.push((
                r,
                fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?,
            ));
        }
    }
    Ok(())
}

fn dotted(rel: &Path) -> String {
    let s = rel.with_extension("");
    s.components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect::<Vec<_>>()
        .join(".")
}

fn load(dir: &Path) -> Result<Sources, String> {
    let mut files = Vec::new();
    collect(dir, Path::new(""), &mut files)?;
    let mut entry = None;
    let mut app = BTreeMap::new();
    let mut libs: BTreeMap<String, BTreeMap<String, Vec<u8>>> = BTreeMap::new();
    for (rel, bytes) in files {
        let first = rel
            .components()
            .next()
            .map(|c| c.as_os_str().to_string_lossy().into_owned());
        if rel == Path::new("main.pr") {
            entry = Some(bytes);
        } else if let Some(alias) = first.as_deref().and_then(|f| f.strip_prefix("lib_")) {
            let inner: PathBuf = rel.components().skip(1).collect();
            libs.entry(alias.to_string())
                .or_default()
                .insert(dotted(&inner), bytes);
        } else {
            app.insert(dotted(&rel), bytes);
        }
    }
    Ok((entry.ok_or("the workload has no main.pr")?, app, libs))
}

fn input(src: &Sources) -> ResolvedProgramInput {
    let (entry, app, libs) = src;
    let mut pkg = MemoryPackage::new();
    for (k, v) in app {
        pkg = pkg.with_bytes(k, v.clone());
    }
    let mut packages = vec![PackageRecord {
        id: PackageId::Application,
        display_root: "app".to_string(),
        source: Box::new(pkg),
    }];
    let mut aliases = Vec::new();
    for (alias, files) in libs {
        let mut lp = MemoryPackage::new();
        for (k, v) in files {
            lp = lp.with_bytes(k, v.clone());
        }
        let id = PackageId::Library {
            name: alias.clone(),
            disambiguator: String::new(),
        };
        packages.push(PackageRecord {
            id: id.clone(),
            display_root: format!("lib_{alias}"),
            source: Box::new(lp),
        });
        aliases.push(AliasRecord {
            importer: PackageId::Application,
            alias: alias.clone(),
            target: id,
        });
    }
    ResolvedProgramInput {
        entry: EntryInput {
            display: "main.pr".to_string(),
            dir: Vec::new(),
            stem: "main".to_string(),
            source: Box::new(MemoryEntry::bytes(entry.clone())),
        },
        packages,
        aliases,
    }
}

/// (VmRSS, VmHWM) in KiB, from `/proc/self/status`; `(0, 0)` where unavailable.
fn rss() -> (u64, u64) {
    let s = fs::read_to_string("/proc/self/status").unwrap_or_default();
    let field = |name: &str| {
        s.lines()
            .find_map(|l| l.strip_prefix(name))
            .and_then(|v| v.trim().trim_end_matches("kB").trim().parse().ok())
            .unwrap_or(0)
    };
    (field("VmRSS:"), field("VmHWM:"))
}

/// Resets the peak resident set (`5` to `/proc/self/clear_refs`); `false` where the kernel refuses it.
fn reset_peak() -> bool {
    fs::write("/proc/self/clear_refs", b"5").is_ok()
}

struct Recorder {
    iter: usize,
    warmup: bool,
    peak_reset: bool,
}

struct Started {
    ok: bool,
    rss0: u64,
    t: Instant,
}

impl Recorder {
    fn begin(&self) -> Started {
        let ok = reset_peak();
        let (rss0, _) = rss();
        Started {
            ok,
            rss0,
            t: Instant::now(),
        }
    }

    fn end(&self, stage: &str, s: Started) {
        let ns = s.t.elapsed().as_nanos();
        let (rss1, hwm) = rss();
        let (ok, rss0) = (s.ok, s.rss0);
        println!(
            "{{\"type\":\"sample\",\"iter\":{},\"warmup\":{},\"stage\":\"{}\",\"ns\":{},\"rss_before_kib\":{},\"rss_after_kib\":{},\"peak_kib\":{},\"peak_reset\":{}}}",
            self.iter, self.warmup, stage, ns, rss0, rss1, hwm, ok && self.peak_reset
        );
    }

    fn time<T>(&self, stage: &str, f: impl FnOnce() -> T) -> T {
        let s = self.begin();
        let r = f();
        self.end(stage, s);
        r
    }
}

fn fail(stage: &str, msg: &str) -> ! {
    println!(
        "{{\"type\":\"failure\",\"stage\":\"{stage}\",\"message\":{:?}}}",
        msg
    );
    std::process::exit(3);
}

fn main() {
    let args = match parse_args() {
        Ok(a) => a,
        Err(e) => {
            eprintln!("bench_stages: {e}");
            std::process::exit(2);
        }
    };
    let src = load(&args.dir).unwrap_or_else(|e| fail("load", &e));
    let peak_reset = reset_peak();
    let mut limits = Limits::default();
    let step_policy = set_step_budget(&mut limits, args.max_steps);
    let host = if args.conformance {
        NativeHost::conformance()
    } else {
        NativeHost::standard()
    }
    .with_collections();
    let registry = host.registry();
    println!(
        "{{\"type\":\"header\",\"dir\":{:?},\"iters\":{},\"warmup\":{},\"step_policy\":\"{}\",\"conformance\":{},\"stages\":\"{}\",\"peak_reset_supported\":{},\"modules\":{},\"source_bytes\":{}}}",
        args.dir.display().to_string(),
        args.iters,
        args.warmup,
        step_policy,
        args.conformance,
        if args.vm_only { "vm" } else { "all" },
        peak_reset,
        1 + src.1.len() + src.2.values().map(BTreeMap::len).sum::<usize>(),
        src.0.len() + src.1.values().map(Vec::len).sum::<usize>()
            + src.2.values().flat_map(BTreeMap::values).map(Vec::len).sum::<usize>(),
    );

    let mut last_output = Vec::new();
    let mut last_outcome = String::new();
    let mut encoded_len = 0usize;
    for i in 0..args.warmup + args.iters {
        let rec = Recorder {
            iter: i,
            warmup: i < args.warmup,
            peak_reset,
        };
        let timed = !args.vm_only;
        let t = |stage: &str, f: &mut dyn FnMut()| {
            if timed {
                rec.time(stage, f);
            } else {
                f();
            }
        };
        // Lexing and parsing of every file in isolation (the resolver parses again, inside `resolve`).
        if timed {
            let texts: Vec<String> = std::iter::once(&src.0)
                .chain(src.1.values())
                .chain(src.2.values().flat_map(BTreeMap::values))
                .map(|b| String::from_utf8_lossy(b).into_owned())
                .collect();
            rec.time("lex", || {
                for s in &texts {
                    std::hint::black_box(pura_lexer::lex_with_budget(s, BUDGET));
                }
            });
            rec.time("parse", || {
                for s in &texts {
                    std::hint::black_box(pura_parser::parse_source_with_budget(
                        "m.pr",
                        s.as_str(),
                        BUDGET,
                    ));
                }
            });
        }
        let mut inp = Some(input(&src));
        let mut graph = None;
        t("resolve", &mut || {
            graph = Some(resolve(
                inp.take().expect("one resolution"),
                ResolutionLimits::DEFAULT,
                BUDGET,
            ));
        });
        let g = graph.expect("resolved");
        let Some(order) = g.order.clone() else {
            fail(
                "resolve",
                &format!(
                    "{:?}",
                    g.diagnostics.items().first().map(|d| d.message.clone())
                ),
            )
        };
        let mut pos = vec![usize::MAX; g.units.len()];
        for (p, &u) in order.iter().enumerate() {
            pos[u] = p;
        }
        let units: Vec<UnitInput<'_>> = order
            .iter()
            .map(|&u| UnitInput {
                canonical: g.units[u].canonical.clone(),
                is_entry: u == 0,
                program: &g.units[u].program,
                targets: g.units[u]
                    .targets
                    .iter()
                    .map(|t| pos[g.index[g.module(t.expect("complete graph"))]])
                    .collect(),
            })
            .collect();
        let mut analysis = None;
        t("analyze", &mut || {
            analysis = Some(analyze_modules(
                &units,
                BUDGET,
                AnalysisOptions {
                    conformance_catalog: args.conformance,
                },
                BindingLimits::DEFAULT,
            ));
        });
        let analysis = analysis.expect("analyzed");
        let Some(model) = analysis.model.as_ref() else {
            fail(
                "analyze",
                &format!(
                    "{:?}",
                    analysis
                        .diagnostics
                        .items()
                        .first()
                        .map(|d| d.message.clone())
                ),
            )
        };
        let cunits: Vec<CompileUnit<'_>> = units
            .iter()
            .map(|u| CompileUnit {
                canonical: &u.canonical,
                is_entry: u.is_entry,
                program: u.program,
            })
            .collect();
        let mut consts = None;
        t("consts", &mut || {
            consts = Some(evaluate_program_consts_with_budget(&cunits, model, BUDGET))
        });
        let consts = consts.expect("consts");
        if consts.diagnostics.has_errors() {
            fail("consts", "constant evaluation failed");
        }
        let mut low = None;
        t("lower", &mut || {
            low = Some(lower_program_with_budget(
                &cunits, model, &consts, "main.pr", BUDGET,
            ))
        });
        let low = low.expect("lowered");
        if low.diagnostics.has_errors() {
            fail("lower", "lowering failed");
        }
        let mut bytes = Vec::new();
        t("encode", &mut || {
            bytes = encode(&low.module).unwrap_or_else(|e| fail("encode", &format!("{e:?}")))
        });
        encoded_len = bytes.len();
        let mut decoded = None;
        t("decode", &mut || {
            decoded = Some(decode(&bytes).unwrap_or_else(|e| fail("decode", &format!("{e:?}"))))
        });
        let decoded = decoded.expect("decoded");
        let mut verified = None;
        t("verify", &mut || {
            verified = Some(
                verify(&decoded, &registry).unwrap_or_else(|e| fail("verify", &format!("{e}"))),
            );
        });
        let verified = verified.expect("verified");
        let mut out = Vec::new();
        let outcome = rec.time("vm", || pura_vm::run(&verified, &host, &mut out, &limits));
        last_outcome = match &outcome {
            Ok(_) => "ok".to_string(),
            Err(e) => format!("error: {e}"),
        };
        last_output = out;
        // Teardown: the verified module, the decoded and lowered modules, the analysis and the module graph.
        let started = timed.then(|| rec.begin());
        drop(verified);
        drop(decoded);
        drop(low);
        drop(consts);
        drop(cunits);
        drop(analysis);
        drop(units);
        drop(g);
        if let Some(s) = started {
            rec.end("teardown", s);
        }
    }
    if let Some(p) = &args.program_output {
        if let Err(e) = fs::File::create(p).and_then(|mut f| f.write_all(&last_output)) {
            fail("output", &format!("{}: {e}", p.display()));
        }
    }
    println!(
        "{{\"type\":\"summary\",\"outcome\":{:?},\"output_bytes\":{},\"encoded_bytes\":{}}}",
        last_outcome,
        last_output.len(),
        encoded_len
    );
}

// BEGIN STEP-POLICY API — the benchmark driver replaces this block with `LEGACY_STEP_API` below when it builds a
// candidate whose `Limits` predates `StepPolicy` (a `max_steps` field, always finite, default 10^8).
/// Applies `--max-steps` (a finite budget) or keeps the candidate's default; returns the effective policy.
fn set_step_budget(limits: &mut Limits, steps: Option<u64>) -> String {
    match steps {
        Some(s) => {
            limits.steps = pura_vm::StepPolicy::finite(s).expect("supported step budget");
            format!("finite:{s}")
        }
        None => format!("{:?}", limits.steps).to_lowercase(),
    }
}
// END STEP-POLICY API
