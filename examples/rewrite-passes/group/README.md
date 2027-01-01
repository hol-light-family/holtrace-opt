# Sharing substitution pairs with `group`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

Run the recorded proof through `group` from the repository root.
[Pass description](https://hol-light-family.github.io/holtrace-opt/rewrites.html#group)

```sh
examples/rewrite-passes/run.sh group
```

## Recorded proof

```ocaml
(* Four instances of a theorem that differ in the value of a only. *)
let GENERAL = AP_TERM `f:A->A` (ASSUME `r (a:A) (s:A) (t:A) (u:A) (v:A) = (w:A)`);;
let PART a = INST [a,`a:A`; `s4:A`,`s:A`; `s5:A`,`t:A`; `s6:A`,`u:A`; `s7:A`,`v:A`; `s8:A`,`w:A`] GENERAL;;

let PART_1 = PART `a1:A`;;
let PART_2 = PART `a2:A`;;
let PART_3 = PART `a3:A`;;
let PART_4 = PART `a4:A`;;
```

The recording:

```text
   0  REFL                         |- f = f
   1  ASSUME                       r a s t u v = w |- r a s t u v = w
   2  MK_COMB 0 1                  r a s t u v = w |- f (r a s t u v) = f w
   3  INST 2 [a := a1, s := s4, t := s5, u := s6, v := s7, w := s8] r a1 s4 s5 s6 s7 = s8 |- f (r a1 s4 s5 s6 s7) = f s8   PART_1
   4  INST 2 [a := a2, s := s4, t := s5, u := s6, v := s7, w := s8] r a2 s4 s5 s6 s7 = s8 |- f (r a2 s4 s5 s6 s7) = f s8   PART_2
   5  INST 2 [a := a3, s := s4, t := s5, u := s6, v := s7, w := s8] r a3 s4 s5 s6 s7 = s8 |- f (r a3 s4 s5 s6 s7) = f s8   PART_3
   6  INST 2 [a := a4, s := s4, t := s5, u := s6, v := s7, w := s8] r a4 s4 s5 s6 s7 = s8 |- f (r a4 s4 s5 s6 s7) = f s8   PART_4
```

## Shortened proof

The pass instantiates the common variables once, and `a` for each result. The
proof has one more inference, and the file gets smaller:

```text
   0  REFL                         |- f = f
   1  ASSUME                       r a s t u v = w |- r a s t u v = w
   2  MK_COMB 0 1                  r a s t u v = w |- f (r a s t u v) = f w
   3  INST 2 [s := s4, t := s5, u := s6, v := s7, w := s8] r a s4 s5 s6 s7 = s8 |- f (r a s4 s5 s6 s7) = f s8
   4  INST 3 [a := a1]             r a1 s4 s5 s6 s7 = s8 |- f (r a1 s4 s5 s6 s7) = f s8   PART_1
   5  INST 3 [a := a2]             r a2 s4 s5 s6 s7 = s8 |- f (r a2 s4 s5 s6 s7) = f s8   PART_2
   6  INST 3 [a := a3]             r a3 s4 s5 s6 s7 = s8 |- f (r a3 s4 s5 s6 s7) = f s8   PART_3
   7  INST 3 [a := a4]             r a4 s4 s5 s6 s7 = s8 |- f (r a4 s4 s5 s6 s7) = f s8   PART_4
```
