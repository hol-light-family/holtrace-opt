# Dropping steps without effect using `tidy`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

Run the recorded proof through `tidy` from the repository root.
[Pass description](https://hol-light-family.github.io/holtrace-opt/rewrites.html#tidy)

```sh
examples/rewrite-passes/run.sh tidy
```

## Recorded proof

```ocaml
(* ALPHA changes a bound name, and the next step works without the change. *)
let named_x = INST [`\x:A. g (f (a:A) x:A):A`,`u:A->A`] (BETA_CONV `(\z:A->A. z) u`);;
let named_y = TRANS named_x (ALPHA `\x:A. g (f (a:A) x:A):A` `\y:A. g (f (a:A) y:A):A`);;

let APPLIED = TRANS (AP_THM named_y `b:A`) (BETA_CONV `(\y:A. g (f (a:A) y:A):A) b`);;
```

`ALPHA` renames a bound variable with two `REFL` and a `TRANS`, and another
`TRANS` applies the result:

```text
   0  REFL                         |- b = b
   1  BETA                         |- (\z. z) z = z
   2  INST 1 [z := u]              |- (\z. z) u = u
   3  INST 2 [u := \x. g (f a x)]  |- (\z. z) (\x. g (f a x)) = (\x. g (f a x))
   4  REFL                         |- (\y. g (f a y)) = (\y. g (f a y))
   5  REFL                         |- (\x. g (f a x)) = (\x. g (f a x))
   6  TRANS 5 4                    |- (\x. g (f a x)) = (\y. g (f a y))
   7  TRANS 3 6                    |- (\z. z) (\x. g (f a x)) = (\y. g (f a y))
   8  BETA                         |- (\y. g (f a y)) y = g (f a y)
   9  INST 8 [y := b]              |- (\y. g (f a y)) b = g (f a b)
  10  MK_COMB 7 0                  |- (\z. z) (\x. g (f a x)) b = (\y. g (f a y)) b
  11  TRANS 10 9                   |- (\z. z) (\x. g (f a x)) b = g (f a b)   APPLIED
```

## Shortened proof

For the rules of HOL Light, bound names do not matter, so the later steps also
work without the change:

```text
   0  REFL                         |- b = b
   1  BETA                         |- (\z. z) z = z
   2  INST 1 [z := u]              |- (\z. z) u = u
   3  INST 2 [u := \x. g (f a x)]  |- (\z. z) (\x. g (f a x)) = (\x. g (f a x))
   4  BETA                         |- (\y. g (f a y)) y = g (f a y)
   5  INST 4 [y := b]              |- (\y. g (f a y)) b = g (f a b)
   6  MK_COMB 3 0                  |- (\z. z) (\x. g (f a x)) b = (\x. g (f a x)) b
   7  TRANS 6 5                    |- (\z. z) (\x. g (f a x)) b = g (f a b)   APPLIED
```
