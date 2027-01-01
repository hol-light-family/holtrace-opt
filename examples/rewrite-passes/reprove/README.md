# Replacing arithmetic derivations with `reprove`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

Run the recorded proof through `reprove` from the repository root.
[Pass description](https://hol-light-family.github.io/holtrace-opt/rewrites.html#reprove)

```sh
examples/rewrite-passes/run.sh reprove
```

## Recorded proof

`ARITH_RULE` proves that two sums are equal:

```ocaml
(* A decision procedure proves that two sums are equal. *)
let SUMS = ARITH_RULE
  `a + b + c + d + e + f + g + h = h + g + f + e + d + c + b + a`;;
```

The recording has 88,679 inferences. Most of them prove facts of HOL Light's
library that the decision procedure uses.

## Shortened proof

The pass recognises the statement as an equation between sums, and proves it
with a few laws about addition. The result has 78,876 inferences. Most of them
are left because an output keeps all definitions of its input, with the proofs
that they need. `holtrace-opt prune` drops the definitions that the new proof
does not use.
