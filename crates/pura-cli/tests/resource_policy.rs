//! The command line's resource policy: finite default limits on object payload bytes, live objects, call depth,
//! preparation work and decoded program data; one flag per limit (`unlimited` where accepted); a usage error for a
//! malformed, out-of-range or repeated value; and, at every limit, refusal one unit below what the program needs and
//! success exactly at it, with a note naming the flag.
use std::path::PathBuf;
use std::process::{Command, Output};

fn entry(tag: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("pura-resources-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("main.pr");
    std::fs::write(&file, src).unwrap();
    file
}

fn pura(args: &[&str], file: &PathBuf) -> Output {
    Command::new(env!("CARGO_BIN_EXE_pura"))
        .arg("run")
        .arg(file)
        .args(args)
        .output()
        .unwrap()
}

const LIST: &str = "fn main() {\n    let xs: List<Int> = []\n    var i = 0\n    while i < 5000 {\n        xs.push(i)\n        i = i + 1\n    }\n    print(xs.len())\n}\n";
const RECORDS: &str = "record P { x: Int }\nfn main() {\n    let xs: List<P> = []\n    var i = 0\n    while i < 300 {\n        xs.push(P { x: i })\n        i = i + 1\n    }\n    print(xs.len())\n}\n";
const DEPTH: &str = "fn f(n: Int) -> Int {\n    if n == 0 { return 0 }\n    return 1 + f(n - 1)\n}\nfn main() {\n    print(f(200))\n}\n";

/// The smallest value of `flag` with which the program prints `expected`; asserts that one less is refused with
/// exit status 1, the limit's message naming that value, and the note naming the flag, with no program output.
fn boundary(tag: &str, src: &str, flag: &str, expected: &str, message: &str, hi: u64) -> u64 {
    let file = entry(tag, src);
    let pass = |v: u64| {
        let o = pura(&[flag, &v.to_string()], &file);
        o.status.success() && String::from_utf8_lossy(&o.stdout) == expected
    };
    assert!(pass(hi), "{flag} {hi} must be enough");
    let (mut lo, mut hi) = (0u64, hi);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if pass(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    assert!(lo > 0, "{flag}: the program needs a positive amount");
    assert!(pass(lo));
    let below = pura(&[flag, &(lo - 1).to_string()], &file);
    assert_eq!(below.status.code(), Some(1), "{flag} {}", lo - 1);
    assert!(
        below.stdout.is_empty()
            || !String::from_utf8_lossy(&below.stdout).contains(expected.trim())
    );
    let err = String::from_utf8_lossy(&below.stderr);
    assert!(err.contains(&format!("{message}{}", lo - 1)), "{err}");
    assert!(err.contains(&format!("`{flag}`")), "{err}");
    lo
}

#[test]
fn heap_bytes_limit_refuses_one_byte_below_the_need() {
    boundary(
        "heap",
        LIST,
        "--max-heap-bytes",
        "5000\n",
        "object payload bytes exceeded the limit of ",
        1 << 24,
    );
}

#[test]
fn object_limit_refuses_one_object_below_the_need() {
    boundary(
        "objects",
        RECORDS,
        "--max-objects",
        "300\n",
        "live objects exceeded the limit of ",
        1 << 20,
    );
}

#[test]
fn call_depth_limit_refuses_one_call_below_the_need() {
    let need = boundary(
        "depth",
        DEPTH,
        "--max-call-depth",
        "200\n",
        "call depth exceeded the limit of ",
        1 << 12,
    );
    // `f(200)` is 201 nested calls of `f` below `main`.
    assert_eq!(need, 202);
}

#[test]
fn prepare_work_limit_refuses_one_unit_below_the_need() {
    boundary(
        "prepare",
        LIST,
        "--max-prepare-work",
        "5000\n",
        "program preparation exceeded the limit of ",
        1 << 20,
    );
}

#[test]
fn decoded_bytes_limit_refuses_one_byte_below_the_need() {
    boundary(
        "decoded",
        LIST,
        "--max-decoded-bytes",
        "5000\n",
        "decoded program data exceeded the limit of ",
        1 << 24,
    );
}

#[test]
fn unlimited_and_size_suffixes_are_accepted() {
    let file = entry("forms", LIST);
    for args in [
        &["--max-heap-bytes", "unlimited"][..],
        &["--max-heap-bytes", "1MiB"],
        &[
            "--max-heap-bytes",
            "1GiB",
            "--max-objects",
            "unlimited",
            "--max-prepare-work",
            "unlimited",
        ],
        &["--max-decoded-bytes", "64KiB", "--max-call-depth", "4"],
    ] {
        let o = pura(args, &file);
        assert!(
            o.status.success(),
            "{args:?}: {}",
            String::from_utf8_lossy(&o.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&o.stdout), "5000\n");
    }
    // A suffix multiplies exactly: 4 KiB is refused where 1 MiB is enough.
    let o = pura(&["--max-heap-bytes", "4KiB"], &file);
    assert_eq!(o.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&o.stderr).contains("the limit of 4096"));
}

#[test]
fn malformed_out_of_range_or_repeated_limit_values_are_usage_errors() {
    let file = entry("usage", LIST);
    for args in [
        &["--max-heap-bytes"][..],
        &["--max-heap-bytes", ""],
        &["--max-heap-bytes", "-1"],
        &["--max-heap-bytes", "1 MiB"],
        &["--max-heap-bytes", "1mib"],
        &["--max-heap-bytes", "MiB"],
        &["--max-heap-bytes", "18446744073709551616"],
        &["--max-heap-bytes", "17179869184GiB"],
        &["--max-objects", "4294967296"],
        &["--max-objects", "1KiB"],
        &["--max-call-depth", "unlimited"],
        &["--max-call-depth", "4194305"],
        &["--max-prepare-work", "1MiB"],
        &["--max-heap-bytes", "1", "--max-heap-bytes", "1"],
        &["--max-call-depth", "10", "--max-call-depth", "10"],
    ] {
        let o = pura(args, &file);
        assert_eq!(o.status.code(), Some(64), "{args:?}");
        assert!(o.stdout.is_empty(), "{args:?}");
        assert!(
            String::from_utf8_lossy(&o.stderr).contains("--max-heap-bytes SIZE|unlimited"),
            "{args:?}"
        );
    }
    // The largest supported call depth is accepted.
    let o = pura(&["--max-call-depth", "4194304"], &file);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
}

#[test]
fn zero_limits_refuse_before_any_output() {
    let file = entry("zero", LIST);
    for (flag, message) in [
        (
            "--max-heap-bytes",
            "object payload bytes exceeded the limit of 0",
        ),
        (
            "--max-prepare-work",
            "program preparation exceeded the limit of 0",
        ),
        (
            "--max-decoded-bytes",
            "decoded program data exceeded the limit of 0",
        ),
        ("--max-call-depth", "call depth exceeded the limit of 0"),
    ] {
        let o = pura(&[flag, "0"], &file);
        assert_eq!(o.status.code(), Some(1), "{flag}");
        assert!(o.stdout.is_empty(), "{flag}");
        assert!(
            String::from_utf8_lossy(&o.stderr).contains(message),
            "{flag}: {}",
            String::from_utf8_lossy(&o.stderr)
        );
    }
}

#[test]
fn source_bytes_limit_refuses_one_byte_below_the_program() {
    let file = entry("source", LIST);
    let need = LIST.len() as u64;
    let o = pura(&["--max-source-bytes", &need.to_string()], &file);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    assert_eq!(String::from_utf8_lossy(&o.stdout), "5000\n");
    let o = pura(&["--max-source-bytes", &(need - 1).to_string()], &file);
    assert_eq!(o.status.code(), Some(66));
    assert!(o.stdout.is_empty());
    let err = String::from_utf8_lossy(&o.stderr);
    assert!(
        err.contains("exceeds the source size limit (module:M0008)"),
        "{err}"
    );
    // The limit counts every module of the program together, not each file separately.
    let dir = std::env::temp_dir().join(format!("pura-resources-sources-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("lib")).unwrap();
    let module = "pub fn one() -> Int {\n    return 1\n}\n";
    std::fs::write(dir.join("lib/m.pr"), module).unwrap();
    let main = "import lib.m as m\nfn main() {\n    print(m.one())\n}\n";
    std::fs::write(dir.join("main.pr"), main).unwrap();
    let total = (module.len() + main.len()) as u64;
    let main_file = dir.join("main.pr");
    let o = pura(&["--max-source-bytes", &total.to_string()], &main_file);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let o = pura(
        &["--max-source-bytes", &(total - 1).to_string()],
        &main_file,
    );
    assert!(!o.status.success());
    assert!(o.stdout.is_empty());
    for bad in ["0", "unlimited", "268435457", "257MiB"] {
        let o = pura(&["--max-source-bytes", bad], &file);
        assert_eq!(o.status.code(), Some(64), "{bad}");
    }
    let o = pura(&["--max-source-bytes", "256MiB"], &file);
    assert!(o.status.success());
}
