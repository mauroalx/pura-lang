# CLI reference — `pura`

> EXPERIMENTAL. The command line may change between Alpha batches.

## `pura run`

```
pura run <file.pr> [--package-root DIR] [--root ALIAS=DIR]...
```

Compiles the program whose **entry file** is `<file.pr>` — together with every module it imports — to verified
bytecode and runs it. There is no separate compile step. Program output goes to standard output; diagnostics
(errors and warnings) go to standard error.

| Option | Meaning |
|---|---|
| `<file.pr>` | the entry file. Its name is not restricted (`Teste.pr`, `hello-world.pr`); it must contain `fn main()` |
| `--package-root DIR` | the application package root, against which absolute imports (`geo.shapes`) resolve. Default: the entry file's directory. The entry file must be inside it |
| `--root ALIAS=DIR` | adds a library package rooted at `DIR`, imported from the application as `@ALIAS.path`. `ALIAS` is lowercase (`[a-z][a-z0-9_]*`, at most 64 bytes) and not `std`; may be repeated with different aliases |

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

## Exit status

| Status | Meaning |
|---|---|
| `0` | success |
| `1` | runtime failure (a panic or a resource-limit termination in the VM) |
| `2` | compile failure: lexical, syntax, module resolution (`module:M…`), semantic, constant evaluation, lowering or verification |
| `64` | usage error (wrong arguments, malformed `--root`) |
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
