# Sharing bound-variable names with `binders`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

Run the recorded proof through `binders` from the repository root.
[Pass description](https://hol-light-family.github.io/holtrace-opt/rewrites.html#binders)

```sh
examples/rewrite-passes/run.sh binders
```

## Recorded proof

```ocaml
(* The two theorems meet in a function with the bound name x in one, and y in
   the other. *)
let left = AP_TERM `k:A->A` (SYM (BETA_CONV `(\x:A. g (f (a:A) x:A):A) b`));;
let right = AP_TERM `k:A->A`
  (TRANS (BETA_CONV `(\y:A. g (f (a:A) y:A):A) b`) (ASSUME `g (f (a:A) (b:A):A):A = h`));;

let NAMES = TRANS left right;;
```

The premises of the last `TRANS` meet in a term with the bound name `x` on one
side and `y` on the other. HOL Light treats the two as equal, but the trace
writes both, and proves the same `BETA` step twice:

```text
   0  REFL                         |- (=) = (=)
   1  BETA                         |- (\x. g (f a x)) x = g (f a x)
   2  INST 1 [x := b]              |- (\x. g (f a x)) b = g (f a b)
   3  REFL                         |- (\x. g (f a x)) b = (\x. g (f a x)) b
   4  MK_COMB 0 2                  |- (=) ((\x. g (f a x)) b) = (=) (g (f a b))
   5  MK_COMB 4 3                  |- ((\x. g (f a x)) b = (\x. g (f a x)) b) = (g (f a b) = (\x. g (f a x)) b)
   6  EQ_MP 5 3                    |- g (f a b) = (\x. g (f a x)) b
   7  REFL                         |- k = k
   8  MK_COMB 7 6                  |- k (g (f a b)) = k ((\x. g (f a x)) b)
   9  ASSUME                       g (f a b) = h |- g (f a b) = h
  10  BETA                         |- (\y. g (f a y)) y = g (f a y)
  11  INST 10 [y := b]             |- (\y. g (f a y)) b = g (f a b)
  12  TRANS 11 9                   g (f a b) = h |- (\y. g (f a y)) b = h
  13  MK_COMB 7 12                 g (f a b) = h |- k ((\y. g (f a y)) b) = k h
  14  TRANS 8 13                   g (f a b) = h |- k (g (f a b)) = k h   NAMES
```

## Shortened proof

Both sides now share the term with the name `x` and its `BETA` step:

```text
   0  REFL                         |- (=) = (=)
   1  BETA                         |- (\x. g (f a x)) x = g (f a x)
   2  INST 1 [x := b]              |- (\x. g (f a x)) b = g (f a b)
   3  REFL                         |- (\x. g (f a x)) b = (\x. g (f a x)) b
   4  MK_COMB 0 2                  |- (=) ((\x. g (f a x)) b) = (=) (g (f a b))
   5  MK_COMB 4 3                  |- ((\x. g (f a x)) b = (\x. g (f a x)) b) = (g (f a b) = (\x. g (f a x)) b)
   6  EQ_MP 5 3                    |- g (f a b) = (\x. g (f a x)) b
   7  REFL                         |- k = k
   8  MK_COMB 7 6                  |- k (g (f a b)) = k ((\x. g (f a x)) b)
   9  ASSUME                       g (f a b) = h |- g (f a b) = h
  10  TRANS 2 9                    g (f a b) = h |- (\x. g (f a x)) b = h
  11  MK_COMB 7 10                 g (f a b) = h |- k ((\x. g (f a x)) b) = k h
  12  TRANS 8 11                   g (f a b) = h |- k (g (f a b)) = k h   NAMES
```
