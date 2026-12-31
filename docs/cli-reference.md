# CLI reference — `pura`

> EXPERIMENTAL. The command line may change between Alpha batches.

## `pura run`

```
pura run <file.pr> [--package-root DIR] [--root ALIAS=DIR]... [--max-steps N] [LIMIT FLAGS]
```

Compiles the program whose **entry file** is `<file.pr>` — together with every module it imports — to verified
bytecode and runs it. There is no separate compile step. Program output goes to standard output; diagnostics
(errors and warnings) go to standard error.

| Option | Meaning |
|---|---|
| `<file.pr>` | the entry file. Its name is not restricted (`Teste.pr`, `hello-world.pr`); it must contain `fn main()` |
| `--package-root DIR` | the application package root, against which absolute imports (`geo.shapes`) resolve. Default: the entry file's directory. The entry file must be inside it |
| `--root ALIAS=DIR` | adds a library package rooted at `DIR`, imported from the application as `@ALIAS.path`. `ALIAS` is lowercase (`[a-z][a-z0-9_]*`, at most 64 bytes) and not `std`; may be repeated with different aliases |
| `--max-steps N` | runs the program under a **finite step budget** of `N` execution steps (decimal, `0` to `4611686018427387904` = 2^62); see *Execution policy* below. At most once. Without it there is no limit on the number of instructions |
| `--max-heap-bytes SIZE` | object payload bytes the program may hold at once (default 384 MiB); `unlimited` removes the limit. See *Resource limits* below |
| `--max-objects N` | live objects (default 4,194,304 = 2^22); `unlimited` removes the limit |
| `--max-call-depth N` | active calls (default 1,024; `0` to 4,194,304) |
| `--max-prepare-work N` | work done on the program before its first instruction (default 16,777,216 = 2^24 units); `unlimited` removes the limit |
| `--max-decoded-bytes SIZE` | per-run decoded program data (default 64 MiB); `unlimited` removes the limit |
| `--max-source-bytes SIZE` | bytes of all source files of the program together, which also bounds one file (default 4 MiB; `1` to 256 MiB) |

Options may appear before or after the entry file. Paths are taken as given (they need not be valid UTF-8); an alias
must be valid UTF-8.

Examples:

```sh
pura run hello.pr                                   # single file; root = the file's directory
pura run app/main.pr --package-root .               # root = the current directory
pura run app/main.pr --root mathlib=vendor/mathlib  # `import @mathlib.stats` reads vendor/mathlib/stats.pr
```

See [language reference §16](language-reference.md#16-modules-and-imports-alpha-a4--experimental) for module paths
and imports.

## Execution policy

By default a program runs in **ordinary** execution: there is no cumulative limit on the number of instructions it
executes, so a long-running program (or a program that never ends, such as an event loop) runs until it finishes or
is stopped. Every other limit stays in force: frame size and active registers, call depth, the work of one comparison
or type resolution, cleanup entries, error and report sizes, resources and the formatting work of one printed value.

`--max-steps N` selects **finite** execution: every dispatched instruction counts one step, and some operations
count more (calls count their arguments and type arguments, closures their captures, comparisons one step per 64
units of work, runtime type resolution its work, unwinding the cleanups it runs or discards, aggregating errors the
errors copied, and printing an error its size). The count is checked before the work it pays for. When the
next step would exceed `N`, the program stops with exit status 1 and

```
error[R0001] (runtime): instruction budget of N exhausted
```

`--max-steps 0` stops before the first instruction. A value that is not a decimal number from 0 to 2^62, or a
repeated `--max-steps`, is a usage error (exit status 64). A step budget bounds instructions and comparison work, not
wall-clock time or memory. The number of steps a program takes is a property of the bytecode the compiler generates for it:
a compiler that generates fewer instructions (for example by writing a result directly where a copy was needed, or by
inlining a small function instead of calling it) makes the same program take fewer steps.

## Resource limits

Every program runs under **finite, fixed** resource limits, so a runaway program (one that keeps growing a collection,
recursing or allocating) stops with a controlled error instead of exhausting the machine's memory. The defaults are the
same on every machine: they do not depend on how much memory it has. Each can be changed with its flag; `unlimited`
(where accepted) removes the limit deliberately, and with it the protection.

| Limit | Default | Error when exceeded (exit status 1) |
|---|---|---|
| object payload bytes (`--max-heap-bytes`) | 384 MiB | `object payload bytes exceeded the limit of N` |
| live objects (`--max-objects`) | 2^22 | `live objects exceeded the limit of N` |
| active calls (`--max-call-depth`) | 1,024 | `call depth exceeded the limit of N` |
| preparation work (`--max-prepare-work`) | 2^24 units | `program preparation exceeded the limit of N work units` |
| decoded program data (`--max-decoded-bytes`) | 64 MiB | `decoded program data exceeded the limit of N bytes` |
| source of the whole program (`--max-source-bytes`) | 4 MiB | `module:M0008` (exit status 2, or 66 when the entry file itself is too large) |

After a limit error, a `help:` line names the flag that sets the limit. `SIZE` is a decimal number of bytes, optionally
followed by `KiB`, `MiB` or `GiB` (powers of 1,024): `--max-heap-bytes 2GiB`. A malformed or out-of-range value, or a
flag given twice, is a usage error (exit status 64).

These are **logical** limits, not a bound on the memory the process uses. Object payload bytes are counted by
allocated capacity, but the memory of each object's bookkeeping, of the allocator, of the interpreter itself and of
compilation is outside them. With the defaults, programs measured on a 64-bit Linux machine stayed below about 620 MiB of
resident memory at the point of refusal (the largest when a program fills the object limit with small objects and the
byte limit at once); compilation of a program at the source limit needs, by the measured ratios below, up to about
430 MiB. The source limit exists for
that reason: compilation needs memory roughly proportional to the source (about 40 to 110 bytes per source byte,
depending on its shape) before any other limit applies. The library behind the command line keeps its own defaults,
which refuse no program on memory grounds; a program embedding the VM chooses its own limits.

## Warnings

Warnings never prevent a program from running. At most 50 warnings (half of the compilation's diagnostic budget of
100) are shown; any others are counted and reported as `note: N more warnings not shown`. Errors use the rest of
the budget, so warnings never hide them; when a compilation has more errors than fit, the last line shown is
`error[E0098] (semantic): diagnostic budget of 100 exhausted; compilation is incomplete`, and the program does not
run.

## Exit status

| Status | Meaning |
|---|---|
| `0` | success |
| `1` | runtime failure: a panic, a resource-limit termination in the VM, or an exhausted `--max-steps` budget (`R0001`) |
| `2` | compile failure: lexical, syntax, module resolution (`module:M…`), semantic, constant evaluation, lowering or verification |
| `64` | usage error (wrong arguments, malformed `--root`, invalid or repeated `--max-steps` or limit flag) |
| `66` | input error: the entry file or a root could not be read (see below) |
| `74` | program output could not be written (flush failure) |

## Entry-file and root errors (exit status 66)

These are reported as ``error: cannot read `<file>`: <reason>`` (or ``error: `<file>` is not valid UTF-8``):

- the entry file does not exist (the operating system's message, for example `No such file or directory (os error 2)`),
  or a library root given with `--root` does not exist;
- the entry file is not valid UTF-8;
- the entry file is a symbolic link (`the file is a symbolic link; sources are never read through a symbolic link`);
  if the link's target is a regular source file, run the target by its own path;
- the entry is not a regular file: a directory (`source file rejected: directory`), a FIFO, a socket, a device,
  `/dev/stdin`, `/dev/fd/N` or a process substitution `<(…)` (rejected, never read or waited on);
- the spelling requires a directory (`main.pr/`, `main.pr/.`, `.`, `..`: "the entry path must name a file; this spelling
  requires a directory") or is empty ("the entry path is empty");
- the entry path names a directory (`source file rejected: directory`) or another non-regular file;
- the entry file is larger than 16 MiB (`the file exceeds the source size limit (module:M0008)`);
- the entry file is not inside the `--package-root` directory, or its path beneath the root is not made of plain names
  (no `..`, no symbolic link);
- no safe source access is available on this system (`no safe source access on this system: …`), see below.

Errors in **imported** modules (missing file, symbolic link, oversize, invalid UTF-8) are compile failures (exit status
2) reported with a `module:M…` code at the import.

## How source files are read

Every source file, the entry file included, is read through the Linux **source provider**: each package root is
opened once as given, and every file beneath it is resolved by the kernel without following symbolic links, without
leaving the root and without crossing a mount point; only regular files are read, and never more than the size limit.
There is no other way `pura run` reads a source file, and no fallback to unconfined reads. This is path confinement,
not a sandbox. Details: [internals/source-provider.md](internals/source-provider.md).

## Platform requirements

Loading source files requires:

- Linux 5.6 or later, with `openat2` usable by the process (a container or seccomp policy may block it);
- procfs mounted at `/proc`;
- an x86-64 or 64-bit ARM build.

Platform status, by evidence:

| Target | Evidence |
|---|---|
| Linux x86-64, glibc | built and tested: the full test suite, including the source provider |
| Linux x86-64, musl | built (static executable) and tested: the full test suite passes natively |
| Linux 64-bit ARM, glibc | compiles (all crates and tests type-check; libraries build); not linked or run, so **unverified** |
| Linux 64-bit ARM, musl | builds and links a static executable; not run, so **unverified** |
| anything else | not supported for loading source files; not build-verified |

On any other system (for example macOS or Windows, or other Linux architectures) `pura run` refuses to load source
files (exit status 66). A kernel or container that lacks `openat2` or a usable procfs is
refused the same way. The language, the compiler, the module resolver, the bytecode and the virtual machine libraries do
not depend on the source provider and are portable by design; only the command line's file loading needs a platform
source provider. Their builds have been verified for the Linux targets above only.
