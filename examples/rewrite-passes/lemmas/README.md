# Generalising repeated derivations with `lemmas`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

Run the recorded proof through `lemmas` from the repository root.
[Pass description](https://hol-light-family.github.io/holtrace-opt/rewrites.html#lemmas)

```sh
examples/rewrite-passes/run.sh lemmas
```

## Recorded proof

The script reduces three terms of the same form:

```ocaml
(* The same steps for three terms. No result is an instance of another one. *)
let FST_CONV = RATOR_CONV BETA_CONV THENC BETA_CONV;;

let USE_1 = FST_CONV `(\x y:A. x:A) (f p) q`;;
let USE_2 = FST_CONV `(\x y:A. x:A) (g p q) q`;;
let USE_3 = FST_CONV `(\x y:A. x:A) p (h q)`;;
```

HOL Light records the same steps for each of them, 18 in total:

```text
   0  BETA                         |- (\x. \y. x) x = (\y. x)
   1  INST 0 [x := f p]            |- (\x. \y. x) (f p) = (\y. f p)
   2  REFL                         |- q = q
   3  MK_COMB 1 2                  |- (\x. \y. x) (f p) q = (\y. f p) q
   4  BETA                         |- (\y. f p) y = f p
   5  INST 4 [y := q]              |- (\y. f p) q = f p
   6  TRANS 3 5                    |- (\x. \y. x) (f p) q = f p   USE_1
   7  INST 0 [x := g p q]          |- (\x. \y. x) (g p q) = (\y. g p q)
   8  MK_COMB 7 2                  |- (\x. \y. x) (g p q) q = (\y. g p q) q
   9  BETA                         |- (\y. g p q) y = g p q
  10  INST 9 [y := q]              |- (\y. g p q) q = g p q
  11  TRANS 8 10                   |- (\x. \y. x) (g p q) q = g p q   USE_2
  12  INST 0 [x := p]              |- (\x. \y. x) p = (\y. p)
  13  REFL                         |- h q = h q
  14  MK_COMB 12 13                |- (\x. \y. x) p (h q) = (\y. p) (h q)
  15  BETA                         |- (\y. p) y = p
  16  INST 15 [y := h q]           |- (\y. p) (h q) = p
  17  TRANS 14 16                  |- (\x. \y. x) p (h q) = p   USE_3
```

## Shortened proof

None of the three results is an instance of another. The pass finds the most
general theorem behind them, which the script never proves. It is number 5 here,
and one `INST` gives each result:

```text
   0  BETA                         |- (\x. \y. x) x = (\y. x)
   1  INST 0 [x := p]              |- (\x. \y. x) p = (\y. p)
   2  REFL                         |- x0 = x0
   3  MK_COMB 1 2                  |- (\x. \y. x) p x0 = (\y. p) x0
   4  BETA                         |- (\x0. p) x0 = p
   5  TRANS 3 4                    |- (\x. \y. x) p x0 = p
   6  INST 5 [p := f p, x0 := q]   |- (\x. \y. x) (f p) q = f p   USE_1
   7  INST 5 [p := g p q, x0 := q] |- (\x. \y. x) (g p q) q = g p q   USE_2
   8  INST 5 [x0 := h q]           |- (\x. \y. x) p (h q) = p   USE_3
```
