# Applying functions to several arguments with `beta`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

Run the recorded proof through `beta` from the repository root.
[Pass description](https://hol-light-family.github.io/holtrace-opt/rewrites.html#beta)

```sh
examples/rewrite-passes/run.sh beta
```

## Recorded proof

```ocaml
(* A function of two variables gets its arguments one after the other. *)
let APPLY = RATOR_CONV BETA_CONV THENC BETA_CONV;;

let APPLY_1 = APPLY `(\x y:A. f y x:A) s t`;;
let APPLY_2 = APPLY `(\x y:A. f y x:A) (g s) (g t)`;;
```

Each time, two `BETA` steps with their `INST` are chained:

```text
   0  REFL                         |- t = t
   1  BETA                         |- (\x. \y. f y x) x = (\y. f y x)
   2  INST 1 [x := s]              |- (\x. \y. f y x) s = (\y. f y s)
   3  MK_COMB 2 0                  |- (\x. \y. f y x) s t = (\y. f y s) t
   4  BETA                         |- (\y. f y s) y = f y s
   5  INST 4 [y := t]              |- (\y. f y s) t = f t s
   6  TRANS 3 5                    |- (\x. \y. f y x) s t = f t s   APPLY_1
   7  BETA                         |- (\x. \y. f y x) x = (\y. f y x)
   8  INST 7 [x := g s]            |- (\x. \y. f y x) (g s) = (\y. f y (g s))
   9  REFL                         |- g t = g t
  10  MK_COMB 8 9                  |- (\x. \y. f y x) (g s) (g t) = (\y. f y (g s)) (g t)
  11  BETA                         |- (\y. f y (g s)) y = f y (g s)
  12  INST 11 [y := g t]           |- (\y. f y (g s)) (g t) = f (g t) (g s)
  13  TRANS 10 12                  |- (\x. \y. f y x) (g s) (g t) = f (g t) (g s)   APPLY_2
```

## Shortened proof

The pass proves the theorem for both variables once, and one `INST` gives each
result:

```text
   0  BETA                         |- (\x. \y. f y x) x = (\y. f y x)
   1  BETA                         |- (\y. f y x) y = f y x
   2  REFL                         |- y = y
   3  MK_COMB 0 2                  |- (\x. \y. f y x) x y = (\y. f y x) y
   4  TRANS 3 1                    |- (\x. \y. f y x) x y = f y x
   5  INST 4 [x := s, y := t]      |- (\x. \y. f y x) s t = f t s   APPLY_1
   6  BETA                         |- (\x. \y. f y x) x = (\y. f y x)
   7  BETA                         |- (\y. f y x) y = f y x
   8  MK_COMB 6 2                  |- (\x. \y. f y x) x y = (\y. f y x) y
   9  TRANS 8 7                    |- (\x. \y. f y x) x y = f y x
  10  INST 9 [x := g s, y := g t]  |- (\x. \y. f y x) (g s) (g t) = f (g t) (g s)   APPLY_2
```
