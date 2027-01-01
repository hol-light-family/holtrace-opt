# Proving reflexivity with `trivial`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

`MK_COMB` combines equations for a function and its argument. If both
equations are reflexive, `REFL` alone proves the resulting equation.
[Pass description](https://hol-light-family.github.io/holtrace-opt/rewrites.html#trivial)

Run from the repository root.

```sh
examples/rewrite-passes/run.sh trivial
```

The recorded proof applies `MK_COMB` to two instances of `REFL`.

```ocaml
let EXAMPLE_APPLICATION =
  MK_COMB (REFL `example_app_fun:A->B`, REFL `example_app_arg:A`);;
```

```text
   0  REFL                         |- example_app_arg = example_app_arg
   1  REFL                         |- example_app_fun = example_app_fun
   2  MK_COMB 1 0                  |- example_app_fun example_app_arg = example_app_fun example_app_arg   EXAMPLE_APPLICATION
```

The shortened proof applies `REFL` to the whole application.

```text
   0  REFL                         |- example_app_fun example_app_arg = example_app_fun example_app_arg   EXAMPLE_APPLICATION
```
