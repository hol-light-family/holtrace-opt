# Shortening multiplication proofs with `numerals`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

HOL Light's `NUM_MULT_CONV` calculates a product and proves its value.
The `numerals` pass evaluates the additions in the multiplication using
blocks of binary digits and shares proofs of the arithmetic on those
blocks. [Pass description](https://hol-light-family.github.io/holtrace-opt/rewrites.html#numerals)

Run from the repository root.

```sh
examples/rewrite-passes/run.sh numerals
```

The example records a product of two natural numbers.

```ocaml
let LARGE_PRODUCT = NUM_MULT_CONV
  `123456789123456789123456789123456789123456789123456789123456789 *
    987654321987654321987654321987654321987654321987654321987654321`;;
```

The recording has 42,242 inferences. The shortened proof has 22,110 inferences.
The last line of each proof gives the same equation for `LARGE_PRODUCT`.
