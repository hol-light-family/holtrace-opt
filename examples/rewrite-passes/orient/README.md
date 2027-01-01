# Orienting equations for their uses

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

Run the recorded proof through `orient` from the repository root.
[Pass description](https://hol-light-family.github.io/holtrace-opt/rewrites.html#orient)

```sh
examples/rewrite-passes/run.sh orient
```

## Recorded proof

The script turns two equations round, chains them, and turns the result back, as
rewriting from right to left does:

```ocaml
(* Two equations are turned round, chained, and the result is turned back. *)
let TURNED =
  let ba = SYM (ASSUME `a:A = b`) and cb = SYM (ASSUME `b:A = c`) in
  SYM (TRANS cb ba);;
```

Each `SYM` takes two `MK_COMB` and an `EQ_MP`, besides `REFL`:

```text
   0  REFL                         |- (=) = (=)
   1  REFL                         |- a = a
   2  REFL                         |- b = b
   3  ASSUME                       a = b |- a = b
   4  REFL                         |- c = c
   5  MK_COMB 0 3                  a = b |- (=) a = (=) b
   6  MK_COMB 5 1                  a = b |- (a = a) = (b = a)
   7  EQ_MP 6 1                    a = b |- b = a
   8  ASSUME                       b = c |- b = c
   9  MK_COMB 0 8                  b = c |- (=) b = (=) c
  10  MK_COMB 9 2                  b = c |- (b = b) = (c = b)
  11  EQ_MP 10 2                   b = c |- c = b
  12  TRANS 11 7                   a = b, b = c |- c = a
  13  MK_COMB 0 12                 a = b, b = c |- (=) c = (=) a
  14  MK_COMB 13 4                 a = b, b = c |- (c = c) = (a = c)
  15  EQ_MP 14 4                   a = b, b = c |- a = c   TURNED
```

## Shortened proof

The pass moves the last `SYM` up to the assumptions, where it meets the first
two, and they cancel:

```text
   0  ASSUME                       a = b |- a = b
   1  ASSUME                       b = c |- b = c
   2  TRANS 0 1                    a = b, b = c |- a = c   TURNED
```
