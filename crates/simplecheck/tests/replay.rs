use simplecheck::check;

#[test]
fn compact_goal_supplies_an_operand() {
    // TRANS after ASSUME needs a reflexivity step whose term is determined
    // by the first premise. Ordinary replay reads that term reference.
    let compact = b"HOLTrace-c 8\nb0 bool\nd0 x\nd0 y\nb2 0 0 fun\nb2 0 1 fun\nc2 =\n:@@%2%0%1\n=vu%3r\n/0 result\n";
    let ordinary = b"HOLTrace 1 noclaims\nb0 bool\nd0 x\nd0 y\nb2 0 0 fun\nb2 0 1 fun\nc2 =\ne1 2 0\ne0 3 1\nU4\nR1\nV0 1\n/2 result\n";
    let statement = |file: &[u8]| {
        let checked = check(file).unwrap();
        let (thm, name) = &checked.named[0];
        (name.clone(), checked.proof.show_thm(*thm, 100))
    };
    assert_eq!(statement(compact), statement(ordinary));
}

#[test]
fn claim_checks_spelling_of_hypotheses() {
    // The two claims have the same HOL assumptions, with different names
    // for the bound variable. Only the first matches the recorded inference.
    let input =
        "HOLTrace 1\nb0bool\nd0 p\nd0 q\nb2 0 0 fun\nf1 0 0\nf1 1 1\nb2 1 0 fun\nb2 1 2 fun\nc3 =\ne2 4 2\ne2 4 3\ne0 5 2\ne0 5 3\nU7\n";
    assert!(check(format!("{input}t7 7\n/0 result\n").as_bytes()).is_ok());
    assert!(check(format!("{input}t8 7\n/0 result\n").as_bytes()).is_err());
}

#[test]
fn macro_calls_require_an_acyclic_table() {
    let input = "HOLTrace-c 8\nb0 bool\nd0 x\n!r%0\n";
    assert!(check(format!("{input}=!0\n/0 result\n").as_bytes()).is_ok());
    assert!(check(format!("{input}!!1\n=!0\n/0 result\n").as_bytes()).is_err());
}

#[test]
fn inst_renames_a_binder_that_would_capture_the_replacement() {
    // Replacing y by x in (\x. y) gives (\x'. x). The claimed equality
    // of (\x. x) with itself has the wrong free variables.
    let input = "HOLTrace 1
b0bool
d0 x
d0 y
d0 x'
b2 0 0 fun
b2 1 0 fun
b2 1 2 fun
c3 =
f1 0 1
f1 2 0
f1 0 0
e2 3 4
e0 7 4
R4
t8
S0 1 0
e2 3 5
e0 9 5
e2 3 6
e0 B 6
";
    assert!(check(format!("{input}tA\n/1 result\n").as_bytes()).is_ok());
    assert!(check(format!("{input}tC\n/1 result\n").as_bytes()).is_err());
}
