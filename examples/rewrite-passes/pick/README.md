# Selecting cheaper derivations with `pick`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

Run the recorded proof through `pick` from the repository root.
[Pass description](https://hol-light-family.github.io/holtrace-opt/rewrites.html#pick)

```sh
examples/rewrite-passes/run.sh pick
```

## Recorded proof

```ocaml
(* The third equation follows from the first two, but is proved again. *)
let ab = ASSUME `a:A = b` and bc = ASSUME `b:A = c`;;

let FIRST = AP_TERM `f:A->A` ab;;
let SECOND = AP_TERM `f:A->A` bc;;
let THIRD = AP_TERM `f:A->A` (TRANS ab bc);;
```

The third equation takes two inferences, `TRANS` and `MK_COMB`:

```text
   0  REFL                         |- f = f
   1  ASSUME                       a = b |- a = b
   2  ASSUME                       b = c |- b = c
   3  MK_COMB 0 1                  a = b |- f a = f b   FIRST
   4  MK_COMB 0 2                  b = c |- f b = f c   SECOND
   5  TRANS 1 2                    a = b, b = c |- a = c
   6  MK_COMB 0 5                  a = b, b = c |- f a = f c   THIRD
```

## Shortened proof

The pass finds that one `TRANS` derives it from the first two:

```text
   0  REFL                         |- f = f
   1  ASSUME                       a = b |- a = b
   2  ASSUME                       b = c |- b = c
   3  MK_COMB 0 1                  a = b |- f a = f b   FIRST
   4  MK_COMB 0 2                  b = c |- f b = f c   SECOND
   5  TRANS 3 4                    a = b, b = c |- f a = f c   THIRD
```
