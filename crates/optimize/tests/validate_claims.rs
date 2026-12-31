//! `compare` must compare the traces as they are. With claims, theorems are
//! numbered by the claims, and an inference without a claim has no number.
#![cfg(feature = "verify")]

use std::process::Command;

/// Defines c = (\x. x) and proves `FIRST: |- (x = x) = (x = x)` and
/// `SECOND: |- c = c`. The theorem of the definition is not used, so pruning
/// drops its claim.
const CLAIMS: &str =
    "HOLTrace 1\nb0bool\nb2 0 0 fun\nb2 1 0 fun\nb2 1 2 fun\nd1 c\nd0 x\nf1 1 1\nc3 =\ne2 3 0\ne0 4 2\nb2 0 1 fun\nc4 =\ne1 6 1\ne0 7 1\n\
    R1\nt8\nC5 c\nc1 c\ne2 3 9\ne0 A 2\ntB\nR9\ne0 A 9\ntC\n/2 SECOND\nZ0 0\ne1 6 8\ne0 D 8\ntE\n/3 FIRST\n";
/// The same lines, but FIRST is `|- (c = (\x. x)) = (c = (\x. x))`.
const OTHER: &str = "HOLTrace 1 noclaims\nb0bool\nb2!!fun\nb2!@fun\nb2@!fun\nd#c\nd$x\nf#!!\nc!=\ne@!$\ne$!#\nb2$#fun\nc!=\ne$!^\ne%!&\n\
    R*\nC$c\nc$c\ne#&!\nR@\ne%!@\n/!SECOND\nZ@@\ne$^$\ne%!%\n/!FIRST\n";

fn accepts(old: &str, new: &str) -> bool {
    let d = std::env::temp_dir().join(format!("holtrace-claims-{}-{}", std::process::id(), old.len() * 1000 + new.len()));
    std::fs::create_dir_all(&d).unwrap();
    let (a, b) = (d.join("a.50"), d.join("b.50"));
    std::fs::write(&a, old).unwrap();
    std::fs::write(&b, new).unwrap();
    let r = Command::new(env!("CARGO_BIN_EXE_holtrace-opt")).args(["compare".as_ref(), a.as_os_str(), b.as_os_str()]).output().unwrap();
    std::fs::remove_dir_all(&d).ok();
    r.status.success()
}

#[test]
fn a_trace_equals_itself() {
    assert!(accepts(CLAIMS, CLAIMS));
    assert!(accepts(OTHER, OTHER));
}
#[test]
fn another_theorem_under_the_same_name_is_refused() {
    assert!(!accepts(CLAIMS, OTHER));
    assert!(!accepts(OTHER, CLAIMS));
}
