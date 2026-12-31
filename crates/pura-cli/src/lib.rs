//! Pura-Lang CLI driver (M0.4 Batch 3, step 9) — the **outer coordination layer**.
//!
//! `pura run file.pr` assembles the whole pipeline and executes the result:
//!
//! Source → Lexer → Parser → Semantic analysis → Constant evaluation → Bytecode compilation →
//! Verification → VM execution.
//!
//! The user never runs a separate compile step. The CLI is the layer that holds the **source map**
//! and associates a **runtime** error (the VM reports `func`/`pc`) with a **source span**; the VM and
//! `pura-vm` stay independent of the frontend/compiler — only this crate depends on both. Program
//! output goes to **stdout**; diagnostics go to **stderr**; the exit code is **0** on success and
//! **non-zero** on failure.

use std::io::Write;

use pura_bytecode::{verify, FuncIdx};
use pura_compile::{
    evaluate_program_consts_with_budget, lower_program_with_budget, CompileUnit, SourceMap,
};
use pura_diagnostics::{Diagnostics, DEFAULT_DIAGNOSTIC_BUDGET};
use pura_modules::{
    resolve, AliasRecord, EntryInput, MemoryEntry, MemoryPackage, PackageId, PackageRecord,
    ResolutionLimits, ResolvedProgramInput, SourceError,
};
use pura_sema::{analyze_modules, AnalysisOptions, BindingLimits, UnitInput};
use pura_source_linux::{AcquireError, LinuxSources};
use pura_span::{SourceFile, SourceSet};
/// The largest `--max-call-depth` the VM supports (re-exported for the command line).
pub use pura_vm::limits::MAX_SUPPORTED_CALL_DEPTH;
use pura_vm::native::{render_error_for_report, ReportBudget};
use pura_vm::{run, Limits, NativeHost, PanicReport, Secondary, VmError};
/// The execution-step policy of `RunOptions::steps` (re-exported for embedders and the command line).
pub use pura_vm::{StepBudget, StepPolicy, MAX_STEP_BUDGET};

/// Exit codes (stable within M0). `0` = success; every failure is non-zero.
pub mod exit {
    /// Successful execution.
    pub const SUCCESS: i32 = 0;
    /// A runtime (VM) failure.
    pub const RUNTIME_ERROR: i32 = 1;
    /// A detectable failure finalizing (flushing) program output.
    pub const OUTPUT_ERROR: i32 = 74;
    /// A compile-stage failure (lexical, syntax, semantic, const-eval, lowering, or verification).
    pub const COMPILE_ERROR: i32 = 2;
    /// A usage error (wrong arguments).
    pub const USAGE: i32 = 64;
    /// The input file could not be read (missing, unreadable, or invalid UTF-8).
    pub const INPUT_ERROR: i32 = 66;
}

/// The remaining slots of the single compilation-wide diagnostic budget, given the aggregate collected
/// so far. Threaded into the next stage so no stage can produce more than the whole compilation
/// has left: total diagnostics PRODUCED across all stages is bounded by one budget, not one per stage.
/// Returns `0` once the aggregate budget is exhausted (the compilation is already incomplete).
fn remaining_budget(aggregate: &Diagnostics) -> usize {
    if aggregate.budget_exhausted() {
        0
    } else {
        DEFAULT_DIAGNOSTIC_BUDGET.saturating_sub(aggregate.count())
    }
}

/// Options of [`run_source_with`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RunOptions {
    /// Compile and run against the conformance native catalog (the language natives plus test-only resource natives
    /// and handle types) instead of the language catalog. Used by the conformance suite; `pura run` never sets it.
    pub conformance_catalog: bool,
    /// The execution-step policy: ordinary (no cumulative instruction ceiling, the default) or a finite budget
    /// (`pura run --max-steps N`).
    pub steps: StepPolicy,
    /// The memory and preparation admission limits of the run (finite by default; see [`ResourcePolicy`]).
    pub resources: ResourcePolicy,
}

/// The resource admission policy of a `pura run` execution.
///
/// The VM library's own [`Limits::default`] refuses no program on memory grounds: an embedder chooses its policy. The
/// command line instead runs every program under **finite, fixed** limits ([`ResourcePolicy::DEFAULT`]), so a runaway
/// program stops with a controlled resource-limit error instead of exhausting the machine. The defaults do not depend
/// on the memory of the machine; each can be changed with its flag, and `unlimited` (where accepted) removes the limit
/// explicitly. A logical limit is not a bound on the process's resident memory: the allocator's overhead, the
/// interpreter's own structures and compilation are outside it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ResourcePolicy {
    /// [`Limits::max_heap_bytes`] (`--max-heap-bytes`).
    pub max_heap_bytes: u64,
    /// [`Limits::max_objects`] (`--max-objects`).
    pub max_objects: u32,
    /// [`Limits::max_call_depth`] (`--max-call-depth`; no `unlimited`: its supported maximum is finite).
    pub max_call_depth: u32,
    /// [`Limits::max_prepare_work`] (`--max-prepare-work`).
    pub max_prepare_work: u64,
    /// [`Limits::max_decoded_bytes`] (`--max-decoded-bytes`).
    pub max_decoded_bytes: u64,
    /// Bytes of all source files of the program together (`--max-source-bytes`), which also caps one file. Compilation
    /// memory grows with the source, before any runtime limit applies, so this is the bound on it.
    pub max_source_bytes: u64,
}

impl ResourcePolicy {
    /// The command line's default limits.
    pub const DEFAULT: Self = Self {
        max_heap_bytes: DEFAULT_MAX_HEAP_BYTES,
        max_objects: DEFAULT_MAX_OBJECTS,
        max_call_depth: DEFAULT_MAX_CALL_DEPTH,
        max_prepare_work: DEFAULT_MAX_PREPARE_WORK,
        max_decoded_bytes: DEFAULT_MAX_DECODED_BYTES,
        max_source_bytes: DEFAULT_MAX_SOURCE_BYTES,
    };

    /// `limits` with this policy's five limits in place of its own.
    #[must_use]
    pub fn apply(self, limits: Limits) -> Limits {
        Limits {
            max_heap_bytes: self.max_heap_bytes,
            max_objects: self.max_objects,
            max_call_depth: self.max_call_depth,
            max_prepare_work: self.max_prepare_work,
            max_decoded_bytes: self.max_decoded_bytes,
            ..limits
        }
    }
}

impl ResourcePolicy {
    /// The module-resolution limits of a compilation under this policy: the resolver's defaults with the total source
    /// size (and so the size of one file) bounded by `max_source_bytes`.
    #[must_use]
    pub fn resolution_limits(self) -> ResolutionLimits {
        let d = ResolutionLimits::DEFAULT;
        ResolutionLimits {
            max_total_source_bytes: self.max_source_bytes,
            max_file_bytes: d.max_file_bytes.min(self.max_source_bytes),
            ..d
        }
    }
}

impl Default for ResourcePolicy {
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// Default `--max-heap-bytes`: 384 MiB of object payload.
pub const DEFAULT_MAX_HEAP_BYTES: u64 = 384 << 20;
/// Default `--max-objects`: 2^22 live objects.
pub const DEFAULT_MAX_OBJECTS: u32 = 1 << 22;
/// Default `--max-call-depth`: the VM's own default call depth.
pub const DEFAULT_MAX_CALL_DEPTH: u32 = 1024;
/// Default `--max-prepare-work`: 2^24 preparation units.
pub const DEFAULT_MAX_PREPARE_WORK: u64 = 1 << 24;
/// Default `--max-decoded-bytes`: 64 MiB of per-run decoded program data.
pub const DEFAULT_MAX_DECODED_BYTES: u64 = 64 << 20;
/// Default `--max-source-bytes`: 4 MiB of source for the whole program.
pub const DEFAULT_MAX_SOURCE_BYTES: u64 = 4 << 20;
/// The largest `--max-source-bytes` the module resolver supports.
pub const MAX_SUPPORTED_SOURCE_BYTES: u64 = ResolutionLimits::CEILING.max_total_source_bytes;

/// Compiles and runs `src` (named `name` for diagnostics), writing program output to `out` and
/// diagnostics to `err`. Returns the process exit code. This is the full pipeline + VM; the caller
/// provides the streams so it is deterministically testable.
pub fn run_source(name: &str, src: &str, out: &mut dyn Write, err: &mut dyn Write) -> i32 {
    run_source_with(name, src, out, err, RunOptions::default())
}

/// [`run_source`] with explicit [`RunOptions`]. The source is supplied in memory and goes through exactly the same
/// pipeline as a program read from disk: module resolution (an in-memory entry, no packages), whole-program semantic
/// analysis, constant evaluation, lowering, verification and execution.
pub fn run_source_with(
    name: &str,
    src: &str,
    out: &mut dyn Write,
    err: &mut dyn Write,
    options: RunOptions,
) -> i32 {
    run_program(memory_input(name, src), name, out, err, options)
}

/// A resolver input for a single source held in memory: the entry, displayed as `name`, and an application package
/// without modules.
fn memory_input(name: &str, src: &str) -> ResolvedProgramInput {
    let stem = std::path::Path::new(name)
        .file_name()
        .and_then(|f| f.to_str())
        .map_or("", |f| f.strip_suffix(".pr").unwrap_or(f))
        .to_string();
    ResolvedProgramInput {
        entry: EntryInput {
            display: name.to_string(),
            dir: Vec::new(),
            stem,
            source: Box::new(MemoryEntry::new(src)),
        },
        packages: vec![PackageRecord {
            id: PackageId::Application,
            display_root: String::new(),
            source: Box::new(MemoryPackage::new()),
        }],
        aliases: Vec::new(),
    }
}

/// The front of the pipeline, shared by every way a program is supplied: module resolution, then the compile stages.
struct Compiled {
    graph: pura_modules::ModuleGraph,
    diags: Diagnostics,
    low: Option<pura_compile::LowerResult>,
}

/// Resolves and compiles a program. A SINGLE compilation-wide PRODUCTION budget is shared across the stages
/// (A1.0-F08 / BC-06): each stage runs with the budget remaining after the previous ones. The pipeline is fail-fast:
/// a stage that reports errors stops compilation (later stages assume a valid model). `low` is set only when every
/// stage succeeded.
fn compile_input(input: ResolvedProgramInput, source_name: &str, options: RunOptions) -> Compiled {
    let mut diags = Diagnostics::new();
    let limits = options.resources.resolution_limits();
    let graph = resolve(input, limits, DEFAULT_DIAGNOSTIC_BUDGET);
    diags.absorb(&graph.diagnostics);
    let Some(order) = graph.order.clone() else {
        return Compiled {
            graph,
            diags,
            low: None,
        };
    };
    if graph.diagnostics.has_errors() {
        return Compiled {
            graph,
            diags,
            low: None,
        };
    }
    // The modules in canonical order, each import target given by its position in that order.
    let mut pos = vec![usize::MAX; graph.units.len()];
    for (p, &u) in order.iter().enumerate() {
        pos[u] = p;
    }
    let mut targets_of: Vec<Vec<usize>> = Vec::with_capacity(order.len());
    for &u in &order {
        let mut targets = Vec::with_capacity(graph.units[u].targets.len());
        for t in &graph.units[u].targets {
            // A complete, ordered graph resolves every import.
            let Some(r) = t else {
                return Compiled {
                    graph,
                    diags,
                    low: None,
                };
            };
            targets.push(pos[graph.index[graph.module(*r)]]);
        }
        targets_of.push(targets);
    }
    let low = {
        let units: Vec<UnitInput<'_>> = order
            .iter()
            .zip(targets_of)
            .map(|(&u, targets)| UnitInput {
                canonical: graph.units[u].canonical.clone(),
                is_entry: graph.units[u].id == pura_modules::ModuleId::Entry,
                program: &graph.units[u].program,
                targets,
            })
            .collect();
        let analysis = analyze_modules(
            &units,
            remaining_budget(&diags),
            AnalysisOptions {
                conformance_catalog: options.conformance_catalog,
            },
            BindingLimits {
                max_binding_work: limits.max_binding_work,
                max_binding_bytes: limits.max_binding_bytes,
                max_declaration_name_bytes: limits.max_declaration_name_bytes,
                max_lookup_work: limits.max_resolution_work,
            },
        );
        diags.absorb(&analysis.diagnostics);
        match analysis.model {
            None => None,
            Some(model) => {
                let cunits: Vec<CompileUnit<'_>> = units
                    .iter()
                    .map(|u| CompileUnit {
                        canonical: &u.canonical,
                        is_entry: u.is_entry,
                        program: u.program,
                    })
                    .collect();
                let consts =
                    evaluate_program_consts_with_budget(&cunits, &model, remaining_budget(&diags));
                diags.absorb(&consts.diagnostics);
                if consts.diagnostics.has_errors() {
                    None
                } else {
                    let low = lower_program_with_budget(
                        &cunits,
                        &model,
                        &consts,
                        source_name,
                        remaining_budget(&diags),
                    );
                    diags.absorb(&low.diagnostics);
                    (!low.diagnostics.has_errors()).then_some(low)
                }
            }
        }
    };
    Compiled { graph, diags, low }
}

/// Compiles and runs a resolver input; `source_name` names the program in the source map.
fn run_program(
    input: ResolvedProgramInput,
    source_name: &str,
    out: &mut dyn Write,
    err: &mut dyn Write,
    options: RunOptions,
) -> i32 {
    run_compiled(
        compile_input(input, source_name, options),
        out,
        err,
        options,
    )
}

/// Verifies and runs a compiled program, or reports why it did not compile.
fn run_compiled(c: Compiled, out: &mut dyn Write, err: &mut dyn Write, options: RunOptions) -> i32 {
    let Compiled { graph, diags, low } = c;
    let Some(low) = low else {
        render_compile_diagnostics(&diags, &graph.sources, err);
        return exit::COMPILE_ERROR;
    };

    // Compilation-wide incompleteness gate (A1.0-F08 / BC-06): if the *aggregate* diagnostic
    // budget was exhausted anywhere across the stages, the compilation is INCOMPLETE and must NOT be
    // verified or executed — an exhausted global budget can never yield successful execution or program
    // output. This is enforced on the aggregate collector explicitly, not merely per stage.
    if diags.budget_exhausted() {
        render_compile_diagnostics(&diags, &graph.sources, err);
        return exit::COMPILE_ERROR;
    }

    // The compilation succeeded: whatever it reported are warnings. They go to stderr before verification and
    // execution, so they are visible whatever the run's outcome; they change neither the exit status nor stdout.
    render_compile_diagnostics(&diags, &graph.sources, err);

    // Only the sources are needed from here on (to render a runtime error); the parsed modules, the resolver's
    // tables and the diagnostics are released before verification and execution, not when the program ends.
    let sources = into_sources(graph);
    drop(diags);

    // Verification + execution. The host is the single source of native contracts.
    // The collection member natives follow the catalog (their indices are the catalog length plus their position).
    let host = match native_host(options.conformance_catalog) {
        Ok(h) => h,
        Err(e) => {
            let _ = writeln!(err, "error: {e}");
            return exit::RUNTIME_ERROR;
        }
    };
    let verified = match verify(&low.module, host.registry_ref()) {
        Ok(v) => v,
        Err(e) => {
            let _ = writeln!(err, "error: bytecode verification failed: {e}");
            return exit::COMPILE_ERROR;
        }
    };

    let limits = run_limits(&options);
    match run(&verified, &host, out, &limits) {
        Ok(_) => {
            // Output finalization: the CLI owns the final flush of program output. A detectable
            // flush failure is NOT a silent success — it is reported and yields a non-zero exit.
            // (Already-emitted bytes are not rolled back; external effects are not reverted.)
            if let Err(io_err) = out.flush() {
                let _ = writeln!(err, "error: failed to finalize output: {io_err}");
                return exit::OUTPUT_ERROR;
            }
            exit::SUCCESS
        }
        Err(e) => {
            render_runtime_error(&e, &low.source_map, &sources, err);
            render_limit_note(&e, err);
            exit::RUNTIME_ERROR
        }
    }
}

/// The native host of a run: the language catalog (`conformance`: the conformance catalog), with the kernels this
/// driver injects for its kernel natives. A host whose kernels are not all provided is refused here, before the module
/// is verified or run.
///
/// # Errors
/// The injected kernels do not provide every kernel native of the catalog.
pub fn native_host(conformance: bool) -> Result<NativeHost, pura_vm::HostError> {
    NativeHost::with_services(
        pura_natives::Catalog::language(conformance),
        pura_vm::HostServices {
            kernels: Some(&pura_std_kernels::KERNELS),
            platform: None,
        },
    )
}

/// Keeps a module graph's sources and releases everything else it holds (every module's syntax tree, the resolver's
/// indices and diagnostics).
fn into_sources(graph: pura_modules::ModuleGraph) -> SourceSet {
    graph.sources
}

/// How `pura run` finds a program on disk.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RunArgs {
    /// The entry file, as the user spelled it (any bytes the operating system accepts; shown lossily in messages).
    pub path: std::path::PathBuf,
    /// `--package-root DIR`: the application root. Without it, the entry file's directory is the root.
    pub package_root: Option<std::path::PathBuf>,
    /// `--root ALIAS=DIR`: library packages, imported as `@ALIAS`.
    pub roots: Vec<(String, std::path::PathBuf)>,
}

/// Compiles and runs the program whose entry file is `args.path`, reading every source through the Linux source
/// provider: confined beneath the authorized package roots, no symbolic links, regular files only, bounded reads.
/// There is no other way a source file is read. Entry-file failures are input errors (exit code 66).
pub fn run_path_with(
    args: &RunArgs,
    out: &mut dyn Write,
    err: &mut dyn Write,
    options: RunOptions,
) -> i32 {
    let shown = args.path.to_string_lossy();
    let path = shown.as_ref();
    let input = match path_input(args) {
        Ok(i) => i,
        Err(why) => {
            let _ = writeln!(err, "error: cannot read `{path}`: {why}");
            return exit::INPUT_ERROR;
        }
    };
    let compiled = compile_input(input, path, options);
    if let Some(f) = &compiled.graph.entry_failure {
        let (graph, diags) = (&compiled.graph, &compiled.diags);
        // The entry file itself could not be loaded: an input error, reported as such.
        match f {
            pura_modules::EntryFailure::InvalidUtf8 => {
                let _ = writeln!(err, "error: `{path}` is not valid UTF-8");
            }
            pura_modules::EntryFailure::Source(e) => {
                let _ = writeln!(err, "error: cannot read `{path}`: {}", entry_error_text(e));
            }
            pura_modules::EntryFailure::Limit => {
                render_compile_diagnostics(diags, &graph.sources, err);
            }
        }
        return exit::INPUT_ERROR;
    }
    run_compiled(compiled, out, err, options)
}

/// Compiles the program whose entry file is `args.path` (read through the Linux source provider, exactly as
/// [`run_path_with`] does) and returns the encoded bytecode module, or the rendered input or compile errors. For tools
/// and tests; `pura run` uses [`run_path_with`].
///
/// # Errors
///
/// The rendered diagnostics when the program cannot be read or compiled.
#[doc(hidden)]
pub fn compile_path_to_bytecode(args: &RunArgs, options: RunOptions) -> Result<Vec<u8>, String> {
    let input = path_input(args)?;
    let c = compile_input(input, &args.path.to_string_lossy(), options);
    match c.low {
        Some(low) if !c.diags.has_errors() => {
            let bytes = pura_bytecode::encode(&low.module).map_err(|e| format!("encode: {e:?}"))?;
            // The produced module must load: a module the decoder's default load limits would reject (too large, too
            // many functions, too many name bytes, …) is reported instead of being returned.
            ensure_loadable(&bytes, pura_bytecode::DecodeLimits::default())?;
            Ok(bytes)
        }
        _ => {
            let mut text = Vec::new();
            render_compile_diagnostics(&c.diags, &c.graph.sources, &mut text);
            Err(String::from_utf8_lossy(&text).into_owned())
        }
    }
}

/// The resolver input for a program on disk.
///
/// The application root is `--package-root` when given, otherwise the entry file's directory as spelled. A root is
/// acquired once, by the provider, through the path as the user spelled it: symbolic links in that spelling are part of
/// the authorized root. Everything beneath the root is resolved by the provider, which refuses any symbolic link, the
/// entry file included.
///
/// With `--package-root`, the entry's path relative to the root is derived **after** the root is acquired, and bound to
/// it ([`relative_to_root`]): nothing is canonicalized, so a symbolic link or `..` beneath the root in the user's
/// spelling is still seen, and refused, by the provider instead of being resolved away. If the entry is not beneath the
/// root, it is refused. A concurrent replacement of the root pathname after acquisition can at worst make this
/// derivation fail.
fn path_input(args: &RunArgs) -> Result<ResolvedProgramInput, String> {
    let p = args.path.as_path();
    // The spelling itself must name a file. A trailing separator, `.` or `..` requires a directory: path normalization
    // must not erase that requirement (`main.pr/` is not `main.pr`).
    let spelled = p.as_os_str().as_encoded_bytes();
    if spelled.is_empty() {
        return Err("the entry path is empty".to_string());
    }
    if spelled.ends_with(b"/")
        || spelled == b"."
        || spelled == b".."
        || spelled.ends_with(b"/.")
        || spelled.ends_with(b"/..")
    {
        return Err(
            "the entry path must name a file; this spelling requires a directory".to_string(),
        );
    }
    let file = p.file_name().ok_or_else(|| {
        "the entry path must name a file; this spelling requires a directory".to_string()
    })?;
    let sources = LinuxSources::acquire().map_err(|e| acquire_text(&e))?;
    let (root, display_root, rel) = match &args.package_root {
        None => {
            let parent = p
                .parent()
                .filter(|d| !d.as_os_str().is_empty())
                .unwrap_or_else(|| std::path::Path::new("."));
            let root = sources.root(parent).map_err(|e| acquire_text(&e))?;
            (
                root,
                p.parent()
                    .map_or(String::new(), |d| d.to_string_lossy().into_owned()),
                std::path::PathBuf::from(file),
            )
        }
        Some(root_path) => {
            let root = sources.root(root_path).map_err(|e| acquire_text(&e))?;
            let id = root.identity().map_err(|e| acquire_text(&e))?;
            let rel = relative_to_root(p, root_path, id).ok_or_else(|| {
                format!(
                    "the entry file is not inside the package root `{}`",
                    root_path.to_string_lossy()
                )
            })?;
            (root, root_path.to_string_lossy().into_owned(), rel)
        }
    };
    let entry = sources.entry(&root, &rel).map_err(|e| acquire_text(&e))?;
    // The entry's logical directory: its components beneath the root. A component that is not valid UTF-8 becomes a
    // lossy string, which is never a valid module segment, so relative imports from such a directory are refused (M0013)
    // rather than misread.
    let dir = rel
        .parent()
        .map(|d| {
            d.components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect()
        })
        .unwrap_or_default();
    // The entry occupies a logical location only when its file name is a module file name (`<segment>.pr`); any other
    // name (`main`, `hello-world.pr`, a non-UTF-8 name) runs as the entry but cannot be named by an import, so an import
    // of `main` from a program whose entry is the file `main` names `main.pr`, a different file.
    let stem = file
        .to_str()
        .and_then(|f| f.strip_suffix(".pr"))
        .unwrap_or("")
        .to_string();
    let mut packages = vec![PackageRecord {
        id: PackageId::Application,
        display_root,
        source: Box::new(sources.package(&root)),
    }];
    let mut aliases = Vec::new();
    // The whole library-root configuration is validated before any root is opened: if the resolver will reject it
    // (an invalid or reserved alias, an alias given twice, more packages or aliases than its limits allow), no
    // library root is acquired at all; each gets a source that is never read and the resolver reports the
    // configuration (`module:M0010`).
    let configuration_valid = {
        let limits = ResolutionLimits::DEFAULT;
        let mut seen = std::collections::HashSet::new();
        let count = args.roots.len() as u64;
        count.saturating_add(1) <= limits.max_packages
            && count <= limits.max_aliases
            && args.roots.iter().all(|(alias, _)| {
                pura_modules::ids::is_valid_segment(alias)
                    && alias != "std"
                    && seen.insert(alias.as_str())
            })
    };
    for (alias, dir) in &args.roots {
        let source: Box<dyn pura_modules::PackageSource> = if configuration_valid {
            let lib_root = sources.root(dir).map_err(|e| {
                format!(
                    "library root `{}`: {}",
                    dir.to_string_lossy(),
                    acquire_text(&e)
                )
            })?;
            Box::new(sources.package(&lib_root))
        } else {
            Box::new(UnreadPackage)
        };
        let id = PackageId::Library {
            name: alias.clone(),
            disambiguator: String::new(),
        };
        packages.push(PackageRecord {
            id: id.clone(),
            display_root: dir.to_string_lossy().into_owned(),
            source,
        });
        aliases.push(AliasRecord {
            importer: PackageId::Application,
            alias: alias.clone(),
            target: id,
        });
    }
    Ok(ResolvedProgramInput {
        entry: EntryInput {
            display: args.path.to_string_lossy().into_owned(),
            dir,
            stem,
            source: Box::new(entry),
        },
        packages,
        aliases,
    })
}

/// Checks that encoded bytecode loads under `limits` (decoding it), so that a producer never returns a module the
/// supported decoder would reject.
fn ensure_loadable(bytes: &[u8], limits: pura_bytecode::DecodeLimits) -> Result<(), String> {
    pura_bytecode::decode_with_limits(bytes, &limits)
        .map(|_| ())
        .map_err(|e| {
            format!(
                "the compiled module exceeds the bytecode load limits and would not load: {e:?}"
            )
        })
}

/// The source of a library root whose configuration the resolver rejects before reading anything (`module:M0010`):
/// its directory is never opened, and a read would be refused.
struct UnreadPackage;

impl pura_modules::PackageSource for UnreadPackage {
    fn read(
        &self,
        _path: &[String],
        _max_bytes: u64,
    ) -> Result<Vec<u8>, pura_modules::SourceError> {
        Err(pura_modules::SourceError::Rejected {
            reason: "invalid library root configuration",
        })
    }
}

/// The part of `entry` (as spelled) beneath the root, returned unresolved (`.` components dropped).
///
/// 1. If the entry is spelled through the root's own spelling (both absolute or both relative, component-wise prefix,
///    nothing resolved), the remainder is exactly what follows it.
/// 2. Otherwise (the root reached under another name, for example a symbolic-link alias of the root itself, or a root
///    above a relative entry such as `--package-root ..`), the **shortest** ancestor of the entry spelling (a relative
///    one anchored at the physical working directory) that is the directory with identity `root` (device, inode)
///    marks the root.
///
/// The remainder is never resolved here: a `..` in it is refused by the provider (plain names only), and a symbolic link
/// in it is refused by the kernel during confined resolution. Preferring the shortest ancestor matters: a longer one
/// that also equals the root (for example `root/link/..`, or a link pointing back to the root) would swallow a
/// symbolic link beneath the root into the "root" part and hide it.
fn relative_to_root(
    entry: &std::path::Path,
    root_spelling: &std::path::Path,
    root: (u64, u64),
) -> Option<std::path::PathBuf> {
    use std::path::{Path, PathBuf};
    let (e, r) = (plain_components(entry), plain_components(root_spelling));
    if entry.is_absolute() == root_spelling.is_absolute()
        && e.len() > r.len()
        && e[..r.len()] == r[..]
    {
        return Some(e[r.len()..].iter().collect());
    }
    // A relative entry is anchored at the working directory first, so that its ancestors include the directories above
    // it (`pura run main.pr --package-root ..`). The working directory is the kernel's physical path (no symbolic
    // link in it); the entry's own spelling is appended unchanged.
    let anchored;
    let entry = if entry.is_relative() {
        anchored = std::env::current_dir().ok()?.join(entry);
        anchored.as_path()
    } else {
        entry
    };
    let mut ancestors: Vec<&Path> = entry.ancestors().skip(1).collect();
    ancestors.reverse();
    for a in ancestors {
        if file_identity(a) == Some(root) {
            let rest = entry.strip_prefix(a).ok()?;
            return Some(plain_components(rest).into_iter().collect::<PathBuf>());
        }
    }
    None
}

/// The (device, inode) of the file `p` names, following symbolic links; `None` if it cannot be inspected (or on a
/// system without such identities, where no provider exists to compare it with).
fn file_identity(p: &std::path::Path) -> Option<(u64, u64)> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        std::fs::metadata(p).ok().map(|m| (m.dev(), m.ino()))
    }
    #[cfg(not(unix))]
    {
        let _ = p;
        None
    }
}

/// The components of `p` without `.` components.
fn plain_components(p: &std::path::Path) -> Vec<std::path::Component<'_>> {
    p.components()
        .filter(|c| !matches!(c, std::path::Component::CurDir))
        .collect()
}

fn acquire_text(e: &AcquireError) -> String {
    match e {
        AcquireError::FacilityUnavailable(why) => {
            format!("no safe source access on this system: {why}")
        }
        AcquireError::Root(why) => why.clone(),
        AcquireError::EntryPath(why) => (*why).to_string(),
    }
}

/// How an entry-file read failure is shown. A missing file keeps the operating system's wording.
fn entry_error_text(e: &SourceError) -> String {
    match e {
        SourceError::NotFound => pura_source_linux::not_found_text(),
        SourceError::Rejected {
            reason: "symbolic link",
        } => "the file is a symbolic link; sources are never read through a symbolic link"
            .to_string(),
        SourceError::Rejected { reason } => format!("source file rejected: {reason}"),
        SourceError::TooLarge => {
            "the file exceeds the source size limit (module:M0008)".to_string()
        }
        SourceError::FacilityUnavailable => "no safe source access on this system".to_string(),
        SourceError::Io(m) => m.clone(),
    }
}

/// Runs the compile stages (lexer → parser → semantic analysis → constant evaluation → lowering) and
/// returns **one** aggregate [`Diagnostics`]. A SINGLE compilation-wide PRODUCTION budget is shared
/// across the stages (A1.0-F08 / BC-06): each stage runs with the budget remaining after the
/// previous stages, so the total diagnostics produced across the whole compilation is bounded by one
/// budget, not one per stage. No verification or execution is performed. The pipeline is fail-fast: once
/// a stage reports errors (its output is then invalid for later stages) the accumulated diagnostics are
/// returned. This is the diagnostic contract a future `pura check` would use.
#[must_use]
pub fn compile_diagnostics(name: &str, src: &str) -> Diagnostics {
    compile_diagnostics_with(name, src, RunOptions::default())
}

/// [`compile_diagnostics`] under explicit options (for instance a larger `ResourcePolicy::max_source_bytes`).
#[must_use]
pub fn compile_diagnostics_with(name: &str, src: &str, options: RunOptions) -> Diagnostics {
    compile_input(memory_input(name, src), name, options).diags
}

fn render_compile_diagnostics(diags: &Diagnostics, sources: &SourceSet, err: &mut dyn Write) {
    for d in diags.items() {
        let _ = writeln!(err, "{}", d.render_in(sources));
    }
    // Warnings beyond the presentation budget are counted, not shown; they never affect the outcome.
    match diags.omitted_warnings() {
        0 => {}
        1 => {
            let _ = writeln!(err, "note: 1 more warning not shown");
        }
        n => {
            let _ = writeln!(err, "note: {n} more warnings not shown");
        }
    }
}

/// The `(func, pc)` a runtime error is attributed to, when it maps to a specific instruction.
fn error_location(e: &VmError) -> Option<(u32, u32)> {
    use VmError as E;
    match *e {
        E::UninitializedRegister { func, pc, .. }
        | E::TypeError { func, pc, .. }
        | E::IntOverflow { func, pc }
        | E::DivByZero { func, pc }
        | E::RemByZero { func, pc }
        | E::ShiftCount { func, pc }
        | E::OutputWriteFailed { func, pc }
        | E::NativeNotFound { func, pc, .. }
        | E::NotPrintable { func, pc, .. }
        | E::FormatLimitExceeded { func, pc }
        | E::EqLimitExceeded { func, pc }
        | E::IndexOutOfBounds { func, pc, .. }
        | E::KeyNotFound { func, pc }
        | E::CollectionModifiedDuringIteration { func, pc }
        | E::KeyWorkLimitExceeded { func, pc, .. }
        | E::CollectionLengthExceeded { func, pc }
        | E::AcquisitionFailed { func, pc }
        | E::ResourceStale { func, pc }
        | E::ResourceTableExhausted { func, pc }
        | E::NotYetImplemented { func, pc, .. } => Some((func, pc)),
        // A frame too large for the run's limit is attributed to the start of the function that needs it.
        E::FrameTooLarge { func, .. } => Some((func, 0)),
        // Frame/aggregate/depth/budget/entry/registry errors are not tied to one instruction span.
        _ => None,
    }
}

/// `e` attributed to `(func, pc)` instead of its own instruction coordinate: the same variants as [`error_location`]
/// (except `FrameTooLarge`, which names a whole function), with every other field unchanged.
fn relocated(e: &VmError, to_func: u32, to_pc: u32) -> VmError {
    use VmError as E;
    let mut e = e.clone();
    match &mut e {
        E::UninitializedRegister { func, pc, .. }
        | E::TypeError { func, pc, .. }
        | E::IntOverflow { func, pc }
        | E::DivByZero { func, pc }
        | E::RemByZero { func, pc }
        | E::ShiftCount { func, pc }
        | E::OutputWriteFailed { func, pc }
        | E::NativeNotFound { func, pc, .. }
        | E::NotPrintable { func, pc, .. }
        | E::FormatLimitExceeded { func, pc }
        | E::EqLimitExceeded { func, pc }
        | E::IndexOutOfBounds { func, pc, .. }
        | E::KeyNotFound { func, pc }
        | E::CollectionModifiedDuringIteration { func, pc }
        | E::KeyWorkLimitExceeded { func, pc, .. }
        | E::CollectionLengthExceeded { func, pc }
        | E::AcquisitionFailed { func, pc }
        | E::ResourceStale { func, pc }
        | E::ResourceTableExhausted { func, pc }
        | E::NotYetImplemented { func, pc, .. } => {
            *func = to_func;
            *pc = to_pc;
        }
        _ => {}
    }
    e
}

/// The VM limits of a run with `options`: the library defaults, the step policy and the resource policy.
fn run_limits(options: &RunOptions) -> Limits {
    options.resources.apply(Limits {
        steps: options.steps,
        ..Limits::default()
    })
}

/// After a resource-limit termination caused by one of the command line's [`ResourcePolicy`] limits, names the flag
/// that sets it, so the user can raise it (or remove it) deliberately.
fn render_limit_note(e: &VmError, err: &mut dyn Write) {
    let flag = match e {
        VmError::HeapBytesExceeded { .. } => "--max-heap-bytes",
        VmError::ObjectLimitExceeded { .. } => "--max-objects",
        VmError::CallDepthExceeded { .. } => "--max-call-depth",
        VmError::PrepareWorkExceeded { .. } => "--max-prepare-work",
        VmError::DecodedBytesExceeded { .. } => "--max-decoded-bytes",
        _ => return,
    };
    let _ = writeln!(
        err,
        "help: this limit is set by `{flag}` (see `pura run` usage)"
    );
}

/// Renders a runtime error. A controlled panic whose unwinding recorded more than its primary failure also lists, in
/// order: the error that was in flight when the panicking cleanup ran, every failure of a cleanup run while unwinding
/// (bounded; the rest are counted), and the resource-limit or integrity failure that stopped the unwinding. `Error`
/// values share one presentation budget per report ([`ReportBudget`]): each is expanded in full only while the budget
/// allows, and otherwise shown in a bounded fallback form. Each line is written as soon as it is rendered (the report is
/// never assembled in memory), and the rendering stops at the first failed write. Rendering a report never runs program
/// code.
fn render_runtime_error<S: Locate + ?Sized>(
    e: &VmError,
    source_map: &SourceMap,
    sf: &S,
    err: &mut dyn Write,
) {
    let mut locs = LocationCache::default();
    let VmError::Panicked(r) = e else {
        let prefix = match runtime_code(e) {
            Some(code) => format!("error[{code}] (runtime)"),
            None => "error".to_string(),
        };
        let _ = render_located(&prefix, e, source_map, sf, &mut locs, err);
        return;
    };
    let _ = render_report(r, source_map, sf, &mut locs, err);
}

/// The lines of a panic report after the primary, in order; the first failed write ends it.
fn render_report<S: Locate + ?Sized>(
    r: &PanicReport,
    source_map: &SourceMap,
    sf: &S,
    locs: &mut LocationCache,
    err: &mut dyn Write,
) -> std::io::Result<()> {
    let mut budget = ReportBudget::new();
    render_located("error", &r.primary, source_map, sf, locs, err)?;
    if let Some(c) = &r.context {
        writeln!(
            err,
            "note: the error being handled when the cleanup panicked: {}",
            render_error_for_report(c, &mut budget)
        )?;
    }
    for s in &r.secondaries {
        match s {
            Secondary::CleanupError(c) => {
                writeln!(
                    err,
                    "note: a cleanup run while unwinding failed: {}",
                    render_error_for_report(c, &mut budget)
                )?;
            }
            Secondary::Panic(p) => {
                render_located(
                    "note: a cleanup run while unwinding panicked",
                    p,
                    source_map,
                    sf,
                    locs,
                    err,
                )?;
            }
        }
    }
    if r.omitted > 0 {
        writeln!(
            err,
            "note: {} further cleanup failure(s) not shown",
            r.omitted
        )?;
    }
    if let Some(t) = &r.terminated_by {
        render_located("error: unwinding stopped", t, source_map, sf, locs, err)?;
    }
    Ok(())
}

/// What one report has already computed about the source, so repeated entries do not repeat the work. A report has at
/// most `S + 2` located entries, so each map holds at most `S + 2` entries.
///
/// - `seen`: the location (line and column) of each offset rendered. A column counts the characters from the line
///   start, so each distinct offset costs one such count; a repeated offset costs nothing.
/// - `lines`: the bounds of each source line used, by line index. Finding them strips the line's trailing `\n`/`\r`
///   bytes, a run as long as the source allows, so each line is stripped once per report however many entries (at any
///   offsets) it has.
#[derive(Default)]
struct LocationCache {
    /// Keyed by the global offset, which identifies the file too.
    seen: std::collections::HashMap<u32, pura_span::LineCol>,
    /// Keyed by (file base, line index): line indices are per file.
    lines: std::collections::HashMap<(u32, usize), (usize, usize)>,
    /// How many line bounds were computed (one per distinct line in a report).
    line_scans: usize,
}

impl LocationCache {
    /// The line and column of the file-local `offset` of the file starting at global `base`.
    fn line_col(&mut self, sf: &SourceFile, base: u32, offset: u32) -> pura_span::LineCol {
        *self
            .seen
            .entry(base.saturating_add(offset))
            .or_insert_with(|| sf.line_col(offset))
    }

    /// The bounds of the line containing the file-local `offset` ([`SourceFile::line_bounds`]), computed once per line
    /// of each file.
    fn line_bounds(&mut self, sf: &SourceFile, base: u32, offset: u32) -> (usize, usize) {
        let scans = &mut self.line_scans;
        *self
            .lines
            .entry((base, sf.line_index(offset)))
            .or_insert_with(|| {
                *scans += 1;
                sf.line_bounds(offset)
            })
    }
}

/// The sources a report renders from: one file (single-file programs and tests) or the source set of a multi-file
/// program. Spans are global offsets; `locate` gives the file that contains one and the file's base.
trait Locate {
    fn locate_global(&self, offset: u32) -> Option<(u32, &SourceFile)>;
}

impl Locate for SourceFile {
    fn locate_global(&self, _offset: u32) -> Option<(u32, &SourceFile)> {
        Some((0, self))
    }
}

impl Locate for SourceSet {
    fn locate_global(&self, offset: u32) -> Option<(u32, &SourceFile)> {
        self.locate(offset)
            .map(|(_, sf, local)| (offset - local, sf))
    }
}

/// The most source bytes a located entry shows.
const EXCERPT_BYTES: usize = 256;

/// The source excerpt and caret line of a located entry: at most [`EXCERPT_BYTES`] of the line, in a window that starts
/// up to 128 bytes before the location (moved left when the line ends sooner), both ends cut back to character
/// boundaries; `…` marks text cut at either end. The caret line indents to the location within the window and draws
/// the span's bytes up to the window's end (at least one caret; `…` when the span continues). A line that fits shows
/// whole, with the caret line it always had. The line's bounds come from the report's cache (`locs`); only the window
/// is read. The caret count is in bytes and the indentation in characters, so both stay bounded by the window; for text
/// with multi-byte characters the carets may extend past the excerpt's visual width (display-column alignment is not
/// computed).
#[cfg(test)]
fn source_excerpt(
    sf: &SourceFile,
    span: pura_span::Span,
    locs: &mut LocationCache,
) -> (String, String) {
    source_excerpt_in(sf, 0, span, locs)
}

/// [`source_excerpt`] for a file starting at global `base`; `span` is file-local.
fn source_excerpt_in(
    sf: &SourceFile,
    base: u32,
    span: pura_span::Span,
    locs: &mut LocationCache,
) -> (String, String) {
    let src = sf.src.as_str();
    let mut lo = (span.lo as usize).min(src.len());
    while !src.is_char_boundary(lo) {
        lo -= 1;
    }
    let (ls, le) = locs.line_bounds(sf, base, lo as u32);
    let lo = lo.clamp(ls, le);
    let mut start = lo.saturating_sub(EXCERPT_BYTES / 2).max(ls);
    let mut end = (start + EXCERPT_BYTES).min(le);
    start = end.saturating_sub(EXCERPT_BYTES).max(ls);
    while !src.is_char_boundary(start) {
        start += 1;
    }
    while !src.is_char_boundary(end) {
        end -= 1;
    }
    let (lead, trail) = (start > ls, end < le);
    let excerpt = format!(
        "{}{}{}",
        if lead { "…" } else { "" },
        &src[start..end],
        if trail { "…" } else { "" }
    );
    let hi = (span.hi as usize).min(src.len());
    let indent = src[start..lo].chars().count() + usize::from(lead);
    let carets = hi.min(end).saturating_sub(lo).max(1);
    let caret = format!(
        "{}{}{}",
        " ".repeat(indent),
        "^".repeat(carets),
        if hi > end { "…" } else { "" }
    );
    (excerpt, caret)
}

/// Renders one failure as `<prefix>: <failure>`, adding the source location **only** when the source map provides one
/// — never fabricating a location. The location (`file:line:col`) is exact; the source line is shown as a bounded
/// excerpt ([`source_excerpt`]).
/// The stable code of a runtime termination, where one is defined: `R0001`, a finite step budget exhausted.
fn runtime_code(e: &VmError) -> Option<&'static str> {
    match e {
        VmError::StepBudgetExceeded { .. } => Some("R0001"),
        _ => None,
    }
}

fn render_located<S: Locate + ?Sized>(
    prefix: &str,
    e: &VmError,
    source_map: &SourceMap,
    sources: &S,
    locs: &mut LocationCache,
    err: &mut dyn Write,
) -> std::io::Result<()> {
    if let Some((func, pc)) = error_location(e) {
        // The header names the instruction's pre-inlining coordinate (the source map's origin table): the same text
        // as without the inlining pass. The span is looked up at the executed coordinate (it already is the callee's).
        let shown;
        let e = if matches!(e, VmError::FrameTooLarge { .. }) {
            e
        } else {
            let (of, op) = source_map.origin(FuncIdx(func), pc as usize);
            shown = relocated(e, of, op);
            &shown
        };
        if let Some(span) = source_map.span(FuncIdx(func), pc as usize) {
            // The span is global: find its file, then work in that file's offsets.
            if let Some((base, sf)) = sources.locate_global(span.lo) {
                let local = pura_span::Span::new(span.lo - base, span.hi.saturating_sub(base));
                let lc = locs.line_col(sf, base, local.lo);
                let (excerpt, caret) = source_excerpt_in(sf, base, local, locs);
                return writeln!(
                    err,
                    "{prefix}: {e}\n  --> {}:{}:{}\n   | {excerpt}\n   | {caret}",
                    sf.name, lc.line, lc.col
                );
            }
        }
    }
    // No source location available (e.g. a resource limit, or no mapping) — do not fabricate one.
    writeln!(err, "{prefix}: {e}")
}

#[cfg(test)]
mod incompleteness_gate_tests {
    use super::*;
    use pura_diagnostics::{Category, Diagnostic};

    /// Compiles a valid program that prints, then marks its aggregate diagnostic budget exhausted while its lowered code
    /// is still present. Through the pipeline this state does not arise (only errors exhaust the budget, and errors
    /// already prevent lowering), so the gate in `run_compiled` is defense in depth; this exercises it directly.
    #[test]
    fn an_incomplete_compilation_is_never_verified_or_run() {
        let mut c = compile_input(
            memory_input("g.pr", "fn main() {\n    print(42)\n}\n"),
            "g.pr",
            RunOptions::default(),
        );
        assert!(c.low.is_some() && !c.diags.has_errors());
        while !c.diags.budget_exhausted() {
            c.diags.push(Diagnostic::error(
                Category::Semantic,
                "E0001",
                "x",
                pura_span::Span::new(0, 0),
            ));
        }
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run_compiled(c, &mut out, &mut err, RunOptions::default());
        assert_eq!(code, exit::COMPILE_ERROR);
        assert!(
            out.is_empty(),
            "nothing runs: {:?}",
            String::from_utf8_lossy(&out)
        );
        assert!(String::from_utf8_lossy(&err).contains(pura_diagnostics::BUDGET_EXHAUSTED_CODE));
    }
}

#[cfg(test)]
mod report_tests {
    use super::*;
    use pura_vm::resources::ErrorObj;
    use std::rc::Rc;

    const MAX_PRINT_WORK: usize = 1 << 20;
    /// One fallback rendering: 256 message bytes, the ellipsis and metadata with two 20-digit numbers.
    const FALLBACK_MAX: usize = 256
        + "… (error too large to render: weight 18446744073709551615, at least 18446744073709551615 bytes)"
            .len();

    fn report(
        secondaries: Vec<Secondary>,
        context: Option<Rc<ErrorObj>>,
        omitted: u64,
    ) -> PanicReport {
        PanicReport {
            primary: VmError::DivByZero { func: 0, pc: 3 },
            context,
            secondaries,
            omitted,
            terminated_by: Some(VmError::StepBudgetExceeded { max: 9 }),
        }
    }

    fn render(r: &PanicReport, w: &mut dyn Write) -> std::io::Result<()> {
        render_report(
            r,
            &SourceMap::default(),
            &SourceFile::new("t.pr", ""),
            &mut LocationCache::default(),
            w,
        )
    }

    #[test]
    fn a_report_at_the_maximum_secondary_count_stays_bounded() {
        // The context and all 4,096 stored secondaries share one error whose charge alone is exactly the aggregate
        // budget: only the context is expanded; every secondary is a bounded fallback, in order, then the omitted count
        // and the failure that stopped the unwinding.
        let big = Rc::new(ErrorObj::new(Rc::from(
            "m".repeat(MAX_PRINT_WORK - 17).as_str(),
        )));
        let secondaries = (0..4096)
            .map(|i| {
                if i % 2 == 0 {
                    Secondary::CleanupError(Rc::clone(&big))
                } else {
                    Secondary::Panic(VmError::IntOverflow { func: 0, pc: i })
                }
            })
            .collect();
        let r = report(secondaries, Some(Rc::clone(&big)), 7);
        let mut out = Vec::new();
        render(&r, &mut out).unwrap();
        let text = String::from_utf8(out).unwrap();
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.len(), 1 + 1 + 4096 + 1 + 1);
        assert!(
            lines[0].starts_with("error: ") && lines[0].contains("division by zero"),
            "{}",
            lines[0]
        );
        assert_eq!(
            lines[1].len(),
            "note: the error being handled when the cleanup panicked: ".len() + MAX_PRINT_WORK - 17
        );
        for (i, l) in lines[2..2 + 4096].iter().enumerate() {
            if i % 2 == 0 {
                assert!(
                    l.starts_with("note: a cleanup run while unwinding failed: mmm"),
                    "{i}"
                );
                assert!(
                    l.ends_with("… (error too large to render: weight 1, 1048559 bytes)"),
                    "{i}: {l}"
                );
            } else {
                assert!(
                    l.starts_with("note: a cleanup run while unwinding panicked: "),
                    "{i}"
                );
            }
        }
        assert_eq!(lines[4098], "note: 7 further cleanup failure(s) not shown");
        assert!(lines[4099].starts_with("error: unwinding stopped: "));
        // The documented bound: one budget of expansion, plus a bounded line per entry.
        let per_entry = "note: a cleanup run while unwinding failed: ".len() + FALLBACK_MAX + 1;
        assert!(
            text.len() <= MAX_PRINT_WORK + 4097 * per_entry + 1024,
            "{}",
            text.len()
        );
    }

    #[test]
    fn the_budget_is_spent_in_report_order() {
        // Three errors that each fit alone (600,017 units): only the first in report order — the context — expands.
        let e = |c: char| {
            Rc::new(ErrorObj::new(Rc::from(
                c.to_string().repeat(600_000).as_str(),
            )))
        };
        let r = report(
            vec![
                Secondary::CleanupError(e('b')),
                Secondary::CleanupError(e('c')),
            ],
            Some(e('a')),
            0,
        );
        let mut out = Vec::new();
        render(&r, &mut out).unwrap();
        let text = String::from_utf8(out).unwrap();
        let lines: Vec<&str> = text.lines().collect();
        assert!(lines[1].ends_with(&"a".repeat(600_000)));
        assert!(lines[2].contains("error too large to render: weight 1, 600000 bytes"));
        assert!(lines[3].contains("error too large to render: weight 1, 600000 bytes"));
        assert!(lines[2].contains(&"b".repeat(256)) && lines[3].contains(&"c".repeat(256)));
    }

    use pura_compile::FunctionSpans;
    use pura_span::Span;

    /// The source bytes an excerpt shows (its markers removed).
    fn content(excerpt: &str) -> &str {
        excerpt.trim_start_matches('…').trim_end_matches('…')
    }

    #[test]
    fn a_short_line_is_shown_whole_with_its_original_caret_line() {
        let sf = SourceFile::new("t.pr", "fn main() {\n    print(10 / zero)\n}\n");
        let lo = sf.src.find("10 / zero").unwrap() as u32;
        let span = Span::new(lo, lo + 9);
        let (excerpt, caret) = source_excerpt(&sf, span, &mut LocationCache::default());
        assert_eq!(excerpt, "    print(10 / zero)");
        // The original rendering: col − 1 spaces, then one caret per span byte.
        let col = sf.line_col(lo).col as usize;
        assert_eq!(caret, format!("{}{}", " ".repeat(col - 1), "^".repeat(9)));
    }

    #[test]
    fn a_long_line_is_shown_as_a_bounded_window_around_the_location() {
        let line = "a".repeat(100_000);
        let sf = SourceFile::new("t.pr", format!("x\n{line}\ny\n"));
        let base = 2u32;
        for (at, lead, trail) in [
            (3u32, false, true),
            (50_000, true, true),
            (99_998, true, false),
        ] {
            let lo = base + at;
            let (excerpt, caret) =
                source_excerpt(&sf, Span::new(lo, lo + 1), &mut LocationCache::default());
            assert_eq!(excerpt.starts_with('…'), lead, "at {at}");
            assert_eq!(excerpt.ends_with('…'), trail, "at {at}");
            assert_eq!(content(&excerpt).len(), 256, "at {at}");
            assert!(
                caret.len() <= 256 + 3 + 3 && caret.ends_with('^'),
                "at {at}: {}",
                caret.len()
            );
            // The caret sits under the location: the window starts 128 bytes before it unless the line is shorter.
            let indent = caret.chars().take_while(|c| *c == ' ').count();
            let window_start = if at < 128 {
                0
            } else if at > 100_000 - 128 {
                100_000 - 256
            } else {
                at - 128
            };
            assert_eq!(
                indent,
                (at - window_start) as usize + usize::from(lead),
                "at {at}"
            );
            // The location metadata stays exact.
            let mut locs = LocationCache::default();
            assert_eq!(locs.line_col(&sf, 0, lo).col, at + 1);
        }
    }

    #[test]
    fn excerpts_cut_on_character_boundaries() {
        for (ch, width) in [("é", 2usize), ("€", 3), ("😀", 4)] {
            let line = ch.repeat(60_000);
            let sf = SourceFile::new("t.pr", line.clone());
            for k in [0usize, 1, 63, 64, 1_000, 59_999] {
                let lo = (k * width) as u32;
                let (excerpt, caret) = source_excerpt(
                    &sf,
                    Span::new(lo, lo + width as u32),
                    &mut LocationCache::default(),
                );
                let c = content(&excerpt);
                // Each end is cut back to a boundary, losing at most `width - 1` bytes.
                assert!(
                    c.len() <= 256 && c.len() >= 256 - 2 * (width - 1),
                    "{ch} at {k}: {}",
                    c.len()
                );
                assert!(c.chars().all(|x| x.to_string() == ch), "{ch} at {k}");
                assert!(caret.ends_with('^'));
            }
            // An offset inside a character (a malformed span) is floored, never a panic.
            let (excerpt, _) = source_excerpt(&sf, Span::new(1, 2), &mut LocationCache::default());
            assert!(content(&excerpt).len() <= 256);
        }
    }

    #[test]
    fn a_very_long_span_draws_at_most_the_window() {
        let sf = SourceFile::new("t.pr", "b".repeat(200_000));
        let (excerpt, caret) =
            source_excerpt(&sf, Span::new(10, 190_000), &mut LocationCache::default());
        assert_eq!(content(&excerpt).len(), 256);
        assert_eq!(caret, format!("{}{}…", " ".repeat(10), "^".repeat(246)));
    }

    #[test]
    fn located_entries_sharing_one_long_line_stay_bounded() {
        // 4,096 panic secondaries, the primary and `terminated_by`, all at the end of one 1 MiB line: every entry shows
        // a bounded excerpt, the column is computed once, and the order is kept.
        let line = "z".repeat(1 << 20);
        let sf = SourceFile::new("t.pr", line);
        let lo = (1u32 << 20) - 2;
        let mut map = SourceMap::new("t.pr");
        map.push_function(FunctionSpans::new(vec![Span::new(lo, lo + 1); 8]));
        let secondaries = (0..4096)
            .map(|_| Secondary::Panic(VmError::IntOverflow { func: 0, pc: 2 }))
            .collect();
        let r = PanicReport {
            primary: VmError::DivByZero { func: 0, pc: 1 },
            context: None,
            secondaries,
            omitted: 3,
            terminated_by: Some(VmError::DivByZero { func: 0, pc: 4 }),
        };
        let mut locs = LocationCache::default();
        let mut out = Vec::new();
        render_report(&r, &map, &sf, &mut locs, &mut out).unwrap();
        assert_eq!(locs.seen.len(), 1, "one distinct location, computed once");
        let text = String::from_utf8(out).unwrap();
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.len(), 4 * (1 + 4096 + 1) + 1);
        assert!(lines[0].starts_with("error: ") && lines[0].contains("division by zero"));
        assert_eq!(lines[1], format!("  --> t.pr:1:{}", lo + 1));
        assert!(lines[4].starts_with("note: a cleanup run while unwinding panicked: "));
        assert_eq!(
            lines[4 * 4097],
            "note: 3 further cleanup failure(s) not shown"
        );
        assert!(lines[4 * 4097 + 1].starts_with("error: unwinding stopped: "));
        for l in &lines {
            assert!(l.len() <= 600, "{}", l.len());
        }
        // The documented bound: (S + 2) located entries of at most 2 KiB plus the file name, and the fixed lines.
        assert!(
            text.len() <= (4096 + 2) * (2048 + 4) + 1024,
            "{}",
            text.len()
        );
    }

    #[test]
    fn each_source_line_is_bounded_once_per_report_whatever_its_trailing_carriage_returns() {
        // A line followed by a long run of carriage returns (the lexer reads them as whitespace) and a second short
        // line. 66 located entries at seven distinct offsets on the first line and one on the second: the first line's
        // trailing run is stripped once, not once per entry, and every excerpt is exact.
        let run = 1 << 16;
        let src = format!("print(1 / z){}\nok(2)\n", "\r".repeat(run));
        let second = (12 + run + 1) as u32;
        let sf = SourceFile::new("t.pr", src);
        let mut spans: Vec<Span> = (0..7).map(|k| Span::new(k, k + 1)).collect();
        spans.push(Span::new(second, second + 2));
        let mut map = SourceMap::new("t.pr");
        map.push_function(FunctionSpans::new(spans));
        let secondaries = (0..64)
            .map(|i| Secondary::Panic(VmError::IntOverflow { func: 0, pc: i % 8 }))
            .collect();
        let r = PanicReport {
            primary: VmError::DivByZero { func: 0, pc: 6 },
            context: None,
            secondaries,
            omitted: 0,
            terminated_by: Some(VmError::DivByZero { func: 0, pc: 7 }),
        };
        let mut locs = LocationCache::default();
        let mut out = Vec::new();
        render_report(&r, &map, &sf, &mut locs, &mut out).unwrap();
        assert_eq!(
            locs.line_scans, 2,
            "one bounds computation per distinct line"
        );
        assert_eq!(locs.lines.len(), 2);
        assert_eq!(
            locs.seen.len(),
            8,
            "one column computation per distinct offset"
        );
        let text = String::from_utf8(out).unwrap();
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.len(), 4 * 66);
        assert_eq!(lines[1], "  --> t.pr:1:7");
        assert_eq!(lines[2], "   | print(1 / z)");
        assert_eq!(lines[3], "   |       ^");
        assert_eq!(lines[4 * 65 + 1], "  --> t.pr:2:1");
        assert_eq!(lines[4 * 65 + 2], "   | ok(2)");
        assert_eq!(lines[4 * 65 + 3], "   | ^^");
        // Each entry's excerpt is the one an uncached computation gives.
        for (k, lo) in [(0u32, 0u32), (6, 6), (7, second)] {
            let span = Span::new(lo, lo + if k == 7 { 2 } else { 1 });
            let (ls, le) = sf.line_bounds(lo);
            assert_eq!(
                &sf.src[ls..le],
                if k == 7 { "ok(2)" } else { "print(1 / z)" }
            );
            let fresh = source_excerpt(&sf, span, &mut LocationCache::default());
            assert_eq!(source_excerpt(&sf, span, &mut locs), fresh);
        }
        assert_eq!(
            locs.line_scans, 2,
            "the shared cache still holds both lines"
        );
    }

    #[test]
    fn a_located_report_stops_at_the_first_failed_write_at_every_position() {
        let sf = SourceFile::new("t.pr", "q".repeat(5_000));
        let mut map = SourceMap::new("t.pr");
        map.push_function(FunctionSpans::new(vec![Span::new(4_000, 4_010); 4]));
        let r = PanicReport {
            primary: VmError::DivByZero { func: 0, pc: 1 },
            context: Some(std::rc::Rc::new(ErrorObj::new(std::rc::Rc::from("ctx")))),
            secondaries: vec![Secondary::Panic(VmError::IntOverflow { func: 0, pc: 2 }); 3],
            omitted: 1,
            terminated_by: Some(VmError::DivByZero { func: 0, pc: 3 }),
        };
        let mut full = Vec::new();
        render_report(&r, &map, &sf, &mut LocationCache::default(), &mut full).unwrap();
        for n in 0..full.len() {
            let mut w = FailAfter {
                left: n,
                calls: 0,
                failed_calls: 0,
            };
            assert!(render_report(&r, &map, &sf, &mut LocationCache::default(), &mut w).is_err());
            assert_eq!(w.failed_calls, 1, "at byte {n}");
        }
    }

    /// A writer that accepts `n` bytes, then fails every write; it counts the write calls.
    struct FailAfter {
        left: usize,
        calls: usize,
        failed_calls: usize,
    }
    impl Write for FailAfter {
        fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
            self.calls += 1;
            if self.left == 0 {
                self.failed_calls += 1;
                return Err(std::io::Error::other("closed"));
            }
            let n = buf.len().min(self.left);
            self.left -= n;
            Ok(n)
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }

    #[test]
    fn rendering_stops_at_the_first_failed_write() {
        let small = Rc::new(ErrorObj::new(Rc::from("s")));
        let r = report(vec![Secondary::CleanupError(small); 4096], None, 0);
        let mut w = FailAfter {
            left: 100,
            calls: 0,
            failed_calls: 0,
        };
        assert!(render(&r, &mut w).is_err());
        // A line is written in several pieces; the first failing piece ends the report: exactly one failed call, after
        // the 100 accepted bytes (which hold only the first lines of the 4,098).
        assert_eq!(
            w.failed_calls, 1,
            "no write is attempted after the first failure"
        );
        assert_eq!(w.left, 0);
    }
}

#[cfg(test)]
mod loadable_tests {
    use super::*;

    #[test]
    fn encoded_bytecode_over_a_load_limit_is_reported_not_returned() {
        // A real program, compiled by the encoded-bytecode producer (which checks it against the default limits), then
        // checked against limits it exceeds by one (input length, function count, aggregate string bytes, one string's
        // length): each excess is reported; exactly at each limit, it loads.
        let dir = std::env::temp_dir().join(format!("pura-loadable-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("dir");
        let file = dir.join("main.pr");
        std::fs::write(
            &file,
            "fn f() {}\nfn g() {}\nfn main() {\n    print(\"hello\")\n}\n",
        )
        .expect("write");
        let bytes = compile_path_to_bytecode(
            &RunArgs {
                path: file,
                ..RunArgs::default()
            },
            RunOptions::default(),
        )
        .expect("compiles and loads");
        let _ = std::fs::remove_dir_all(&dir);
        let module = pura_bytecode::decode(&bytes).expect("decode");
        let names: u64 = module.functions.iter().map(|f| f.name.len() as u64).sum();
        let longest = module
            .functions
            .iter()
            .map(|f| f.name.len())
            .max()
            .unwrap_or(0) as u32;
        let longest_code = module
            .functions
            .iter()
            .map(|f| f.code.len())
            .max()
            .unwrap_or(0) as u32;
        let d = pura_bytecode::DecodeLimits::default;
        let over: [(&str, pura_bytecode::DecodeLimits); 5] = [
            (
                "input",
                pura_bytecode::DecodeLimits {
                    max_input_len: bytes.len() - 1,
                    ..d()
                },
            ),
            (
                "functions",
                pura_bytecode::DecodeLimits {
                    max_functions: module.functions.len() as u32 - 1,
                    ..d()
                },
            ),
            (
                "one string",
                pura_bytecode::DecodeLimits {
                    max_string_len: longest - 1,
                    ..d()
                },
            ),
            (
                "code length of one function",
                pura_bytecode::DecodeLimits {
                    max_code_len: longest_code - 1,
                    ..d()
                },
            ),
            (
                "aggregate strings",
                pura_bytecode::DecodeLimits {
                    max_total_string_bytes: names - 1,
                    ..d()
                },
            ),
        ];
        for (why, limits) in over {
            let e = ensure_loadable(&bytes, limits).expect_err(why);
            assert!(e.contains("would not load"), "{why}: {e}");
        }
        for limits in [
            pura_bytecode::DecodeLimits {
                max_input_len: bytes.len(),
                ..d()
            },
            pura_bytecode::DecodeLimits {
                max_functions: module.functions.len() as u32,
                ..d()
            },
            pura_bytecode::DecodeLimits {
                max_code_len: longest_code,
                ..d()
            },
        ] {
            assert_eq!(ensure_loadable(&bytes, limits), Ok(()));
        }
    }
}

#[cfg(test)]
mod resource_policy_tests {
    use super::*;

    /// The command line's run limits are finite by default and equal the documented constants; the library defaults
    /// stay permissive (an embedder chooses its own policy).
    #[test]
    fn default_run_limits_are_the_finite_cli_policy() {
        let l = run_limits(&RunOptions::default());
        assert_eq!(l.max_heap_bytes, 384 << 20);
        assert_eq!(l.max_objects, 1 << 22);
        assert_eq!(l.max_call_depth, 1024);
        assert_eq!(l.max_prepare_work, 1 << 24);
        assert_eq!(l.max_decoded_bytes, 64 << 20);
        assert!(l.validate().is_ok());
        let r = RunOptions::default().resources.resolution_limits();
        assert_eq!(r.max_total_source_bytes, 4 << 20);
        assert_eq!(r.max_file_bytes, 4 << 20);
        assert!(r.validate().is_ok());
        assert_eq!(
            ResolutionLimits {
                max_total_source_bytes: ResolutionLimits::DEFAULT.max_total_source_bytes,
                max_file_bytes: ResolutionLimits::DEFAULT.max_file_bytes,
                ..r
            },
            ResolutionLimits::DEFAULT
        );
        let lib = Limits::default();
        assert_eq!((lib.max_heap_bytes, lib.max_objects), (u64::MAX, u32::MAX));
        // Every other limit is the library's own default.
        let rest = Limits {
            max_heap_bytes: lib.max_heap_bytes,
            max_objects: lib.max_objects,
            max_call_depth: lib.max_call_depth,
            max_prepare_work: lib.max_prepare_work,
            max_decoded_bytes: lib.max_decoded_bytes,
            ..l
        };
        assert_eq!(rest, lib);
    }

    /// The options' policy reaches the VM: a tiny heap limit refuses a program the default accepts.
    #[test]
    fn the_resource_policy_of_the_options_is_applied() {
        let src = "fn main() {\n    let xs: List<Int> = [1, 2, 3, 4, 5, 6, 7, 8]\n    print(xs.len())\n}\n";
        let (mut out, mut err) = (Vec::new(), Vec::new());
        assert_eq!(run_source("m.pr", src, &mut out, &mut err), exit::SUCCESS);
        let tiny = RunOptions {
            resources: ResourcePolicy {
                max_heap_bytes: 8,
                ..ResourcePolicy::DEFAULT
            },
            ..RunOptions::default()
        };
        let (mut out, mut err) = (Vec::new(), Vec::new());
        assert_eq!(
            run_source_with("m.pr", src, &mut out, &mut err, tiny),
            exit::RUNTIME_ERROR
        );
        let err = String::from_utf8(err).unwrap();
        assert!(
            err.contains("object payload bytes exceeded the limit of 8"),
            "{err}"
        );
        assert!(err.contains("`--max-heap-bytes`"), "{err}");
        assert!(out.is_empty());
    }
}
