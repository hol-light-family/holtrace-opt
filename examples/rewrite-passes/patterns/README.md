# Sharing the structure of substitution terms with `patterns`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

Run the recorded proof through `patterns` from the repository root.
[Pass description](https://hol-light-family.github.io/holtrace-opt/rewrites.html#patterns)

```sh
examples/rewrite-passes/run.sh patterns
```

## Recorded proof

```ocaml
(* Four instances whose values have the same form. *)
let GENERAL = BETA_CONV `(\z:A. z) x`;;
let VALUE a = INST [subst [a,`a:A`] `p (q (r (a:A) (c:A):A) (d:A):A) (e:A):A`,`x:A`] GENERAL;;

let VALUE_1 = VALUE `a1:A`;;
let VALUE_2 = VALUE `a2:A`;;
let VALUE_3 = VALUE `a3:A`;;
let VALUE_4 = VALUE `a4:A`;;
```

The recording:

```text
   0  BETA                         |- (\z. z) z = z
   1  INST 0 [z := x]              |- (\z. z) x = x
   2  INST 1 [x := p (q (r a1 c) d) e] |- (\z. z) (p (q (r a1 c) d) e) = p (q (r a1 c) d) e   VALUE_1
   3  INST 1 [x := p (q (r a2 c) d) e] |- (\z. z) (p (q (r a2 c) d) e) = p (q (r a2 c) d) e   VALUE_2
   4  INST 1 [x := p (q (r a3 c) d) e] |- (\z. z) (p (q (r a3 c) d) e) = p (q (r a3 c) d) e   VALUE_3
   5  INST 1 [x := p (q (r a4 c) d) e] |- (\z. z) (p (q (r a4 c) d) e) = p (q (r a4 c) d) e   VALUE_4
```

## Shortened proof

The pass instantiates the common form once, with a variable for the part that
differs. The proof has one more inference, and the file gets smaller:

```text
   0  BETA                         |- (\z. z) z = z
   1  INST 0 [z := x]              |- (\z. z) x = x
   2  INST 1 [x := p (q (r x0 c) d) e] |- (\z. z) (p (q (r x0 c) d) e) = p (q (r x0 c) d) e
   3  INST 2 [x0 := a1]            |- (\z. z) (p (q (r a1 c) d) e) = p (q (r a1 c) d) e   VALUE_1
   4  INST 2 [x0 := a2]            |- (\z. z) (p (q (r a2 c) d) e) = p (q (r a2 c) d) e   VALUE_2
   5  INST 2 [x0 := a3]            |- (\z. z) (p (q (r a3 c) d) e) = p (q (r a3 c) d) e   VALUE_3
   6  INST 2 [x0 := a4]            |- (\z. z) (p (q (r a4 c) d) e) = p (q (r a4 c) d) e   VALUE_4
```
