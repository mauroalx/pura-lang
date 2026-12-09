//! Programs over wide declarations: a field read or written, a record built from initializers in any order, and a
//! variant constructed and matched all reach the member named in the source, whatever its position.

use pura_cli::{run_source_with, RunOptions};

fn run(src: &str) -> (i32, String, String) {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_source_with("m.pr", src, &mut out, &mut err, RunOptions::default());
    (
        code,
        String::from_utf8(out).unwrap(),
        String::from_utf8(err).unwrap(),
    )
}

#[test]
fn fields_and_variants_of_wide_declarations_are_reached_by_name() {
    let n = 2000;
    let fields: Vec<String> = (0..n).map(|i| format!("f{i}: Int")).collect();
    // Initializers in reverse declaration order, each field holding ten times its position.
    let inits: Vec<String> = (0..n).rev().map(|i| format!("f{i}: {}", i * 10)).collect();
    let variants: Vec<String> = (0..n).map(|i| format!("V{i}(Int)")).collect();
    let src = format!(
        "record R {{ {} }}\nenum E {{ {} }}\n\
         fn tag(e: E) -> Int {{\n    return match e {{\n        V0(x) => x,\n        V1999(x) => x + 1,\n        _ => 7,\n    }}\n}}\n\
         fn main() {{\n    var r = R {{ {} }}\n    r.f1234 = 5\n\
             print(r.f0)\n    print(r.f1)\n    print(r.f999)\n    print(r.f1234)\n    print(r.f1999)\n\
             print(tag(E::V0(40)))\n    print(tag(E::V1999(40)))\n    print(tag(E::V1000(40)))\n}}\n",
        fields.join(", "),
        variants.join(", "),
        inits.join(", ")
    );
    let (code, out, err) = run(&src);
    assert_eq!((code, err.as_str()), (0, ""));
    assert_eq!(out, "0\n10\n9990\n5\n19990\n40\n41\n7\n");
}
