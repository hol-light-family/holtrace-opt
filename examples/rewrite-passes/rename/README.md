# Reusing variable names with `rename`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

Run the recorded proof through `rename` from the repository root.
[Pass description](https://hol-light-family.github.io/holtrace-opt/rewrites.html#rename)

```sh
examples/rewrite-passes/run.sh rename
```

## Recorded proof

```ocaml
(* Two theorems with the same content and other variables. *)
let ADD_0_COMM = prove
 (`x + y + 0 = y + x`,
  REWRITE_TAC[ADD_CLAUSES] THEN MATCH_ACCEPT_TAC ADD_SYM);;

let RENAMED = prove
 (`a * b + c + 0 = c + a * b`,
  MATCH_ACCEPT_TAC ADD_0_COMM);;
```

The recording has 8,665 inferences, with the facts of HOL Light's library that
the proofs use.

## Shortened proof

The pass renames the variables of theorems, so that later steps can use them
without `INST`. The result has 8,258 inferences.
