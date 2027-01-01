# Reusing an instance of a known theorem with `share`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

Run the recorded proof through `share` from the repository root.
[Pass description](https://hol-light-family.github.io/holtrace-opt/rewrites.html#share)

```sh
examples/rewrite-passes/run.sh share
```

## Recorded proof

Here the general theorem is there, but the script proves an instance of it from
scratch:

```ocaml
(* A conversion proves a fact, and later an instance of it from scratch. *)
let FST_CONV = RATOR_CONV BETA_CONV THENC BETA_CONV;;

let GENERAL = FST_CONV `(\x y:A. x:A) p q`;;
let INSTANCE = FST_CONV `(\x y:A. x:A) (f p) (g q)`;;
```

Inferences 7 to 12 of the recording repeat 1 to 6 for other terms:

```text
   0  BETA                         |- (\x. \y. x) x = (\y. x)
   1  INST 0 [x := p]              |- (\x. \y. x) p = (\y. p)
   2  REFL                         |- q = q
   3  MK_COMB 1 2                  |- (\x. \y. x) p q = (\y. p) q
   4  BETA                         |- (\y. p) y = p
   5  INST 4 [y := q]              |- (\y. p) q = p
   6  TRANS 3 5                    |- (\x. \y. x) p q = p   GENERAL
   7  INST 0 [x := f p]            |- (\x. \y. x) (f p) = (\y. f p)
   8  REFL                         |- g q = g q
   9  MK_COMB 7 8                  |- (\x. \y. x) (f p) (g q) = (\y. f p) (g q)
  10  BETA                         |- (\y. f p) y = f p
  11  INST 10 [y := g q]           |- (\y. f p) (g q) = f p
  12  TRANS 9 11                   |- (\x. \y. x) (f p) (g q) = f p   INSTANCE
```

## Shortened proof

One `INST` takes their place:

```text
   0  BETA                         |- (\x. \y. x) x = (\y. x)
   1  INST 0 [x := p]              |- (\x. \y. x) p = (\y. p)
   2  REFL                         |- q = q
   3  MK_COMB 1 2                  |- (\x. \y. x) p q = (\y. p) q
   4  BETA                         |- (\y. p) y = p
   5  INST 4 [y := q]              |- (\y. p) q = p
   6  TRANS 3 5                    |- (\x. \y. x) p q = p   GENERAL
   7  INST 6 [p := f p, q := g q]  |- (\x. \y. x) (f p) (g q) = f p   INSTANCE
```
