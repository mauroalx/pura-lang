# Linux source provider

The module resolver (`crates/pura-modules`) never touches a filesystem. It reads sources through two traits it owns,
`PackageSource` and `EntrySource`, and always passes an explicit byte bound. `crates/pura-source-linux` implements
those traits on Linux. This page describes what the provider guarantees, what it does not, and how its single
external dependency is contained.

## Guarantees

| Property | Mechanism |
|---|---|
| Stable root authority | A package root is opened once, as an `O_PATH` directory descriptor. The pathname is trusted at that moment, because the user chose it. Every later lookup is relative to the descriptor, so renaming or replacing the root pathname afterwards has no effect. |
| Entry path bound to the root | `pura run --package-root DIR` acquires the root first. The entry's path beneath it is then taken from the entry as spelled, never canonicalized: either the text after the root's own spelling, or, when the root is reached under another name (for example a symbolic link to the root itself), the text after the shortest ancestor that is the root's directory (same device and inode as the root descriptor). A symbolic link or `..` beneath the root therefore stays in the path the provider resolves, and is refused; it is never resolved away. An entry not beneath the root is refused. |
| Confined resolution | `openat2` with `RESOLVE_BENEATH \| RESOLVE_NO_SYMLINKS \| RESOLVE_NO_MAGICLINKS \| RESOLVE_NO_XDEV`. The kernel resolves the whole path atomically: no component may be a symbolic link, a magic link, an escape above the root, or a mount crossing (bind mounts included). Concurrent substitution of any component is rejected at resolution time. No user-space check-then-use gap exists. |
| Inspection before any I/O open | The first descriptor is opened with `O_PATH \| O_NOFOLLOW`. `O_PATH` does not open the file, so a FIFO cannot block and no device is opened. `fstat` must report a regular file. Under this flag combination a trailing symbolic link yields a descriptor *to the link*, not `ELOOP`, so the type check is what rejects it. |
| Identity-preserving read access | The validated descriptor is reopened for reading through the process's own descriptor directory, `/proc/self/fd/<n>`. That reaches the already validated file object instead of resolving the source path again. See [procfs reopening](#procfs-reopening). |
| Bounded reads | At most `max_bytes + 1` bytes are read. More than `max_bytes` is "too large". A file growing during the read cannot exceed the bound. The buffer is not sized from the file size reported at inspection; it grows by doubling, clamped to `max_bytes + 1`, and every reservation is fallible, so a failed allocation fails closed instead of aborting. The returned buffer is not shrunk (shrinking reallocates, and a failed reallocation would abort): the capacity Rust requests for it is at most min(`max_bytes` + 1, 2 × length). The block the allocator actually provides may be larger, depending on the allocator, and a reallocation briefly holds the old block and the new one (the old one is at most half the new one), plus a fixed 8 KiB read chunk. |
| Bounded retries | Only `EAGAIN` and `EINTR` are retried. One acquisition (resolve, inspect, reopen, verify and read together) gets at most 2 retries in total, so one step runs at most 3 times. One provider instance gets at most 64 retries over its lifetime. Exhausted retries fail closed. |
| Fail closed | Without `openat2` (Linux before 5.6, or a seccomp policy that blocks it) or without a verified procfs, acquiring the provider fails. Nothing ever falls back to unconfined path access. |

### procfs reopening

Turning an `O_PATH` descriptor into a readable one needs procfs. The provider establishes trust in it once, when it is
acquired:

1. `/proc` is opened with `O_PATH | O_NOFOLLOW`. It must be a procfs filesystem (`fstatfs` magic `PROC_SUPER_MAGIC`)
   and the procfs root directory (inode 1).
2. `self/fd` is opened beneath it with `RESOLVE_BENEATH | RESOLVE_NO_MAGICLINKS | RESOLVE_NO_XDEV`, so it stays in the
   same procfs mount. It must also be on procfs.
3. A probe through that directory must reach an object only this process holds: an anonymous memory file created for
   the probe (`memfd_create`, close-on-exec, never passed on), whose inode exists in no other descriptor table. The
   same device and inode under the probe's number proves the table is this process's own. A shared object (such as
   the `/proc` directory) would not prove it, because another process may hold that object under the same number,
   for example in another PID namespace's procfs.

For each source, the name looked up in that directory is the decimal number of the validated descriptor. It is a
single component built from an integer and never from source text. The validated descriptor stays open until the
reopened one has been checked, so its number cannot be reused meanwhile. This lookup is the provider's one
intentional magic-link traversal; source paths themselves can never traverse magic links.

**Why the read reaches the validated file.** Under the supported threat model, an unprivileged attacker who can modify
the source tree cannot replace the verified procfs mount or this process's descriptor table. The magic link
`<n>` therefore names the open file object of the validated, regular, held descriptor. The reopened descriptor is then
checked again: it must be a regular file with the same device and inode. That check is defense in depth. It is not
what prevents device access: `O_PATH` inspection plus the anchored procfs lookup do that.

## Non-guarantees

- **Not a sandbox.** This is path-resolution confinement only.
- **No immutable content, no snapshot.** Modules are read at different moments, so a compilation is not an atomic
  snapshot of the project.
- **Hard links are permitted.** A hard link inside the root is an ordinary regular file there. Nothing is claimed about
  which other paths reach the same data, and module identity stays logical: two logical paths are two modules.
- **Out of scope:** privileged attackers (who can change mounts, procfs or the kernel), FUSE filesystems that misreport
  types, and case-insensitive filesystems.

## Failure mapping

Each failure is reported only as specifically as its `errno` allows.

| Condition | Resolver diagnostic | Reason text |
|---|---|---|
| `ENOENT` | `M0001` module not found | — |
| `ELOOP` (a symbolic link inside the path) | `M0005` | "symbolic link in path" |
| trailing symbolic link (an `O_PATH` descriptor to the link) | `M0005` | "symbolic link" |
| `EXDEV` (an escape **or** a mount crossing; the errno does not say which) | `M0005` | "path leaves the root or crosses a mount" |
| `ENOTDIR` | `M0005` | "a path component is not a directory" |
| `EACCES` | `M0005` | "permission denied" |
| `EPERM` (several possible causes) | `M0005` | "operation not permitted" |
| a directory, FIFO, socket, device or unknown type | `M0005` | "directory", "fifo", "socket", "device", "unknown file type" |
| reopened object differs from the validated one | `M0005` | "file identity changed during access" |
| retries exhausted | `M0005` | "retries exhausted" |
| `ENOSYS` during resolution | `M0014` facility unavailable | — |
| larger than the bound | `M0008` | source bytes |
| invalid UTF-8 (checked by the resolver) | `M0006` | — |

At acquisition, failures of the capability probe distinguish:
- `ENOSYS`: not implemented by the kernel;
- `EPERM`: not permitted, for example by a seccomp policy;
- `EINVAL` or `E2BIG`: the required flags are not accepted;
- an inaccessible procfs.

All of them fail closed.

## Platforms

| Target | Status |
|---|---|
| Linux x86-64 (glibc) | implemented, built and **tested** (full test suite) |
| Linux x86-64 (musl) | implemented, built (static) and **tested** (full test suite, run natively) |
| Linux 64-bit ARM (glibc) | implemented; compiles and type-checks with its tests; not linked or run: **unverified** |
| Linux 64-bit ARM (musl) | implemented; builds and links a static executable; not run: **unverified** |
| any other target (other Linux architectures, macOS, Windows, …) | intended to build with acquisition reporting the provider unavailable; **not build-verified** |

A kernel version alone proves nothing. The provider checks the facilities themselves at runtime, including inside
containers and under seccomp. Unsupported platforms never affect the platform-independent compiler.

## The external dependency

- **What:**
  - `rustix` `=1.1.6`, `default-features = false`, features `fs` and `std`;
  - only in this crate, and only for the targets above;
  - its compiled set there is `rustix`, `bitflags` and `linux-raw-sys`, using the raw-syscall backend, which needs no C
    library binding.
- **Lockfile:** `Cargo.lock` also records `libc`, `errno`, `windows-sys` and `windows-link`. These are other targets'
  optional dependencies; they are never compiled for the supported targets.
- **API used:**
  - `fs::openat2` (with `OFlags` and `ResolveFlags`), `fs::open`, `fs::openat`, `fs::fstat`, `fs::fstatfs`;
  - `fs::FileType::from_raw_mode`, `fs::PROC_SUPER_MAGIC`, `fs::Mode`;
  - `io::Errno`;
  - in tests only, `fs::mknodat` to create a FIFO.
- **Containment:** no type, flag or raw descriptor of the library appears in any public interface. The provider's
  public API uses the resolver's own `PackageSource`/`EntrySource` traits and standard-library types. The dependency
  can be replaced without any change to language semantics.
- **Enforcement:** the single policy file `scripts/dependency-policy.json` is enforced by `scripts/check-deps.py`
  (through `scripts/check-deps.sh`, run in CI and by `scripts/validate.sh`). It fails closed when the dependency graph
  cannot be read, and it fails on:
  - any registry package outside the exact allowlist (name, version, checksum);
  - any crate other than this one depending on `rustix`;
  - any registry dependency of a core crate, for any target;
  - any change in the provider's active set per target.
- **Replacement path:** a minimal internal implementation would need, per architecture, the raw `openat2`, `openat`,
  `fstat` and `fstatfs` system calls, the `open_how` structure, flag constants and `stat`/`statfs` layouts. Without a
  dependency that requires `unsafe` (inline assembly or FFI). The project forbids `unsafe`, so the dependency is the
  narrower choice.
