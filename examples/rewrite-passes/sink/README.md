# Moving proofs to the steps that use them with `sink`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

Run the recorded proof through `sink` from the repository root.
[Pass description](https://hol-light-family.github.io/holtrace-opt/rewrites.html#sink)

```sh
examples/rewrite-passes/run.sh sink
```

## Recorded proof

```ocaml
(* A fact is assumed, used, and discharged at the very end. *)
let LATE_CUT =
  let a = ASSUME `(\z:A. z) x = x` in
  let b = AP_TERM `f:A->A` a in
  let c = AP_TERM `g:A->A` b in
  PROVE_HYP (BETA_CONV `(\z:A. z) x`) c;;
```

The script assumes a fact, applies `f` and `g` to it, and discharges the
assumption at the end. The last two inferences are this discharge, `PROVE_HYP`:

```text
   0  REFL                         |- f = f
   1  REFL                         |- g = g
   2  ASSUME                       (\z. z) x = x |- (\z. z) x = x
   3  MK_COMB 0 2                  (\z. z) x = x |- f ((\z. z) x) = f x
   4  MK_COMB 1 3                  (\z. z) x = x |- g (f ((\z. z) x)) = g (f x)
   5  BETA                         |- (\z. z) z = z
   6  INST 5 [z := x]              |- (\z. z) x = x
   7  DEDUCT_ANTISYM_RULE 6 4      |- ((\z. z) x = x) = (g (f ((\z. z) x)) = g (f x))
   8  EQ_MP 7 6                    |- g (f ((\z. z) x)) = g (f x)   LATE_CUT
```

## Shortened proof

The proof of the fact takes the place of the assumption, so nothing has to be
discharged:

```text
   0  REFL                         |- f = f
   1  REFL                         |- g = g
   2  BETA                         |- (\z. z) z = z
   3  INST 2 [z := x]              |- (\z. z) x = x
   4  MK_COMB 0 3                  |- f ((\z. z) x) = f x
   5  MK_COMB 1 4                  |- g (f ((\z. z) x)) = g (f x)   LATE_CUT
```
