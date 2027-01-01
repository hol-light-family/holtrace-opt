# Combining substitutions with `lift`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

Run the recorded proof through `lift` from the repository root.
[Pass description](https://hol-light-family.github.io/holtrace-opt/rewrites.html#lift)

```sh
examples/rewrite-passes/run.sh lift
```

## Recorded proof

```ocaml
(* Both premises of TRANS are instances with the same values. *)
let INSTANCES =
  let a = BETA_CONV `(\z:A. f z:A) x` and b = ASSUME `f (x:A) = g x:A` in
  TRANS (INST [`h (y:A):A`,`x:A`] a) (INST [`h (y:A):A`,`x:A`] b);;
```

The recording:

```text
   0  BETA                         |- (\z. f z) z = f z
   1  INST 0 [z := x]              |- (\z. f z) x = f x
   2  ASSUME                       f x = g x |- f x = g x
   3  INST 2 [x := h y]            f (h y) = g (h y) |- f (h y) = g (h y)
   4  INST 1 [x := h y]            |- (\z. f z) (h y) = f (h y)
   5  TRANS 4 3                    f (h y) = g (h y) |- (\z. f z) (h y) = g (h y)   INSTANCES
```

## Shortened proof

The pass applies `TRANS` first, and instantiates the result once:

```text
   0  BETA                         |- (\z. f z) z = f z
   1  ASSUME                       f z = g z |- f z = g z
   2  TRANS 0 1                    f z = g z |- (\z. f z) z = g z
   3  INST 2 [z := h y]            f (h y) = g (h y) |- (\z. f z) (h y) = g (h y)   INSTANCES
```
