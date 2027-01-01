# Removing introduction and elimination steps with `detours`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

Run the recorded proof through `detours` from the repository root.
[Pass description](https://hol-light-family.github.io/holtrace-opt/rewrites.html#detours)

```sh
examples/rewrite-passes/run.sh detours
```

## Recorded proof

The script proves an implication and applies it at once:

```ocaml
(* DISCH introduces an implication, and MP takes it apart again. *)
let DETOUR =
  let imp = DISCH `a:A = b` (TRANS (ASSUME `a:A = b`) (ASSUME `b:A = c`)) in
  MP imp (SYM (ASSUME `b:A = a`));;
```

The recording has 156 inferences, since `DISCH` and `MP` are derived rules, and
their own theorems have proofs, too.

## Shortened proof

The result has 14 inferences. The implication is gone, and lines 12 and 13 are the cut that
puts the proof of `a = b` in place of the assumption. The definitions stay,
because an output has the same definitions as its input:

```text
   0  definition                   |- T = ((\p. p) = (\p. p))
   1  definition                   |- (/\) = (\p. \q. (\f. f p q) = (\f. f T T))
   2  definition                   |- (==>) = (\p. \q. (p /\ q) = p)
   3  REFL                         |- (=) = (=)
   4  REFL                         |- b = b
   5  ASSUME                       a = b |- a = b
   6  ASSUME                       b = a |- b = a
   7  MK_COMB 3 6                  b = a |- (=) b = (=) a
   8  MK_COMB 7 4                  b = a |- (b = b) = (a = b)
   9  EQ_MP 8 4                    b = a |- a = b
  10  ASSUME                       b = c |- b = c
  11  TRANS 5 10                   a = b, b = c |- a = c
  12  DEDUCT_ANTISYM_RULE 9 11     b = a, b = c |- (a = b) = (a = c)
  13  EQ_MP 12 9                   b = a, b = c |- a = c   DETOUR
```
