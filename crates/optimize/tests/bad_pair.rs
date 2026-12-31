//! The tool must not accept a proof step that HOL Light refuses.
#![cfg(feature = "verify")]

use std::process::Command;

#[test]
fn a_bad_second_pair_of_inst_is_refused() {
    // x |- x with x := p, and once more x := y where y has another type
    let t = "HOLTrace 1 noclaims\nb0bool\naA\nd0 x\nd0 p\nd1 y\nU0\nS0 0 1 0 2\n/1 T\n";
    let d = std::env::temp_dir().join(format!("holtrace-pair-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    let (a, b) = (d.join("a.50"), d.join("b.50"));
    std::fs::write(&a, t).unwrap();
    let tool = |args: &[&std::ffi::OsStr]| Command::new(env!("CARGO_BIN_EXE_holtrace-opt")).args(args).output().unwrap();
    let v = tool(&["compare".as_ref(), a.as_ref(), a.as_ref()]);
    let s = tool(&[a.as_ref(), "-o".as_ref(), b.as_ref()]);
    std::fs::remove_dir_all(&d).ok();
    println!("{}{}", String::from_utf8_lossy(&v.stderr), String::from_utf8_lossy(&s.stderr));
    assert!(!v.status.success(), "the verified kernel refuses it");
    assert!(!s.status.success(), "the tool accepts it");
}
