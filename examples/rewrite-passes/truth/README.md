# Proving conjunctions with smaller substitutions using `truth`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

Run the recorded proof through `truth` from the repository root.
[Pass description](https://hol-light-family.github.io/holtrace-opt/rewrites.html#truth)

```sh
examples/rewrite-passes/run.sh truth
```

## Recorded proof

```ocaml
(* CONJ instantiates a theorem with both statements. They are long, and no
   other step writes them. *)
let CHAIN = funpow 8 (AP_TERM `f:A->A`);;

let BOTH = CONJ (CHAIN (ASSUME `a:A = b`)) (CHAIN (ASSUME `b:A = c`));;
```

The recording has 94 inferences. The first ones prove a general theorem, `[p] |-
q = (p /\ q)`. At the end, an `INST` writes both statements in full, for `p` and
`q`.

## Shortened proof

The new proof has 100 inferences, and the file gets smaller. The pass derives `T
= p` and `T = q` for the two statements, and builds the conjunction from `|- T
/\ T` by congruence. No `INST` contains the statements any more.
