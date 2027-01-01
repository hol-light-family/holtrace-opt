# Sharing derivations from different premises with `cut`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

Run the recorded proof through `cut` from the repository root.
[Pass description](https://hol-light-family.github.io/holtrace-opt/rewrites.html#cut)

```sh
examples/rewrite-passes/run.sh cut
```

## Recorded proof

```ocaml
(* The same eight steps, each time from a fact with another proof. *)
let CHAIN = funpow 8 (AP_TERM `f:A->A`);;

let CHAIN_1 = CHAIN (BETA_CONV `(\z:A. z) a`);;
let CHAIN_2 = CHAIN (TRANS (ASSUME `b:A = c`) (ASSUME `c:A = d`));;
let CHAIN_3 = CHAIN (AP_TERM `g:A->A` (ASSUME `p:A = q`));;
```

The same eight steps follow three facts, each with another proof:

```text
   0  REFL                         |- f = f
   1  REFL                         |- g = g
   2  ASSUME                       c = d |- c = d
   3  ASSUME                       b = c |- b = c
   4  BETA                         |- (\z. z) z = z
   5  INST 4 [z := a]              |- (\z. z) a = a
   6  MK_COMB 0 5                  |- f ((\z. z) a) = f a
   7  MK_COMB 0 6                  |- f (f ((\z. z) a)) = f (f a)
   8  MK_COMB 0 7                  |- f (f (f ((\z. z) a))) = f (f (f a))
   9  MK_COMB 0 8                  |- f (f (f (f ((\z. z) a)))) = f (f (f (f a)))
  10  MK_COMB 0 9                  |- f (f (f (f (f ((\z. z) a))))) = f (f (f (f (f a))))
  11  MK_COMB 0 10                 |- f (f (f (f (f (f ((\z. z) a)))))) = f (f (f (f (f (f a)))))
  12  MK_COMB 0 11                 |- f (f (f (f (f (f (f ((\z. z) a))))))) = f (f (f (f (f (f (f a))))))
  13  MK_COMB 0 12                 |- f (f (f (f (f (f (f (f ((\z. z) a)))))))) = f (f (f (f (f (f (f (f a)))))))   CHAIN_1
  14  TRANS 3 2                    c = d, b = c |- b = d
  15  MK_COMB 0 14                 c = d, b = c |- f b = f d
  16  MK_COMB 0 15                 c = d, b = c |- f (f b) = f (f d)
  17  MK_COMB 0 16                 c = d, b = c |- f (f (f b)) = f (f (f d))
  18  MK_COMB 0 17                 c = d, b = c |- f (f (f (f b))) = f (f (f (f d)))
  19  MK_COMB 0 18                 c = d, b = c |- f (f (f (f (f b)))) = f (f (f (f (f d))))
  20  MK_COMB 0 19                 c = d, b = c |- f (f (f (f (f (f b))))) = f (f (f (f (f (f d)))))
  21  MK_COMB 0 20                 c = d, b = c |- f (f (f (f (f (f (f b)))))) = f (f (f (f (f (f (f d))))))
  22  MK_COMB 0 21                 c = d, b = c |- f (f (f (f (f (f (f (f b))))))) = f (f (f (f (f (f (f (f d)))))))   CHAIN_2
  23  ASSUME                       p = q |- p = q
  24  MK_COMB 1 23                 p = q |- g p = g q
  25  MK_COMB 0 24                 p = q |- f (g p) = f (g q)
  26  MK_COMB 0 25                 p = q |- f (f (g p)) = f (f (g q))
  27  MK_COMB 0 26                 p = q |- f (f (f (g p))) = f (f (f (g q)))
  28  MK_COMB 0 27                 p = q |- f (f (f (f (g p)))) = f (f (f (f (g q))))
  29  MK_COMB 0 28                 p = q |- f (f (f (f (f (g p))))) = f (f (f (f (f (g q)))))
  30  MK_COMB 0 29                 p = q |- f (f (f (f (f (f (g p)))))) = f (f (f (f (f (f (g q))))))
  31  MK_COMB 0 30                 p = q |- f (f (f (f (f (f (f (g p))))))) = f (f (f (f (f (f (f (g q)))))))
  32  MK_COMB 0 31                 p = q |- f (f (f (f (f (f (f (f (g p)))))))) = f (f (f (f (f (f (f (f (g q))))))))   CHAIN_3
```

## Shortened proof

By itself, `cut` makes a proof longer, so [`config.toml`](config.toml) puts it
into one group with `lemmas`. The eight steps are now proved once, from an
assumption. Each use instantiates the lemma and discharges the assumption with
two inferences, `DEDUCT_ANTISYM_RULE` and `EQ_MP`:

```text
   0  BETA                         |- (\z. z) z = z
   1  INST 0 [z := a]              |- (\z. z) a = a
   2  REFL                         |- f = f
   3  ASSUME                       b = d |- b = d
   4  MK_COMB 2 3                  b = d |- f b = f d
   5  MK_COMB 2 4                  b = d |- f (f b) = f (f d)
   6  MK_COMB 2 5                  b = d |- f (f (f b)) = f (f (f d))
   7  MK_COMB 2 6                  b = d |- f (f (f (f b))) = f (f (f (f d)))
   8  MK_COMB 2 7                  b = d |- f (f (f (f (f b)))) = f (f (f (f (f d))))
   9  MK_COMB 2 8                  b = d |- f (f (f (f (f (f b))))) = f (f (f (f (f (f d)))))
  10  MK_COMB 2 9                  b = d |- f (f (f (f (f (f (f b)))))) = f (f (f (f (f (f (f d))))))
  11  INST 10 [b := (\z. z) a, d := a] (\z. z) a = a |- f (f (f (f (f (f (f ((\z. z) a))))))) = f (f (f (f (f (f (f a))))))
  12  DEDUCT_ANTISYM_RULE 1 11     |- ((\z. z) a = a) = (f (f (f (f (f (f (f ((\z. z) a))))))) = f (f (f (f (f (f (f a)))))))
  13  EQ_MP 12 1                   |- f (f (f (f (f (f (f ((\z. z) a))))))) = f (f (f (f (f (f (f a))))))
  14  MK_COMB 2 13                 |- f (f (f (f (f (f (f (f ((\z. z) a)))))))) = f (f (f (f (f (f (f (f a)))))))   CHAIN_1
  15  ASSUME                       b = c |- b = c
  16  ASSUME                       c = d |- c = d
  17  TRANS 15 16                  b = c, c = d |- b = d
  18  DEDUCT_ANTISYM_RULE 17 10    b = c, c = d |- (b = d) = (f (f (f (f (f (f (f b)))))) = f (f (f (f (f (f (f d)))))))
  19  EQ_MP 18 17                  b = c, c = d |- f (f (f (f (f (f (f b)))))) = f (f (f (f (f (f (f d))))))
  20  MK_COMB 2 19                 b = c, c = d |- f (f (f (f (f (f (f (f b))))))) = f (f (f (f (f (f (f (f d)))))))   CHAIN_2
  21  INST 4 [f := g, b := p, d := q] p = q |- g p = g q
  22  INST 10 [b := g p, d := g q] g p = g q |- f (f (f (f (f (f (f (g p))))))) = f (f (f (f (f (f (f (g q)))))))
  23  DEDUCT_ANTISYM_RULE 21 22    p = q |- (g p = g q) = (f (f (f (f (f (f (f (g p))))))) = f (f (f (f (f (f (f (g q))))))))
  24  EQ_MP 23 21                  p = q |- f (f (f (f (f (f (f (g p))))))) = f (f (f (f (f (f (f (g q)))))))
  25  MK_COMB 2 24                 p = q |- f (f (f (f (f (f (f (f (g p)))))))) = f (f (f (f (f (f (f (f (g q))))))))   CHAIN_3
```
