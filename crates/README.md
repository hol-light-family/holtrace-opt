# Source code of holtrace-opt

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

The `optimize` crate provides the command line. The kernel and conversion
crates it uses depend on the command.

| Command | Work | Crates |
| --- | --- | --- |
| `holtrace-opt IN.50 -o OUT.50` | Rewrite a proof | `optimize`, `inspect` |
| `holtrace-opt merge`, `split` | Combine several proofs, or store their common parts once | `optimize`, `inspect` |
| `holtrace-opt prune` | Drop unnecessary components of a proof | `optimize`, `inspect` |
| `holtrace-opt compact`, `expand` | Convert between ordinary and compact bytes, with an optional shorter encoding | `optimize`, `compact`, `verify` |
| `holtrace-opt validate` | Validate a trace, and print its axioms, definitions and theorems | `optimize`, `verify` |
| `holtrace-opt compare`, and the option `--verify` | Check that a new trace proves the same theorems as the original | `optimize`, `verify` |

- `inspect` records each inference's rule, premises and statement for the
  rewriting passes. [Inspection kernel](inspect/README.md)
- `verify` replays both formats directly and compares ordinary traces. The
  CLI expands compact inputs for comparison. [Verified checker](verify/README.md)
- `optimize` implements the rewrite passes and commands. [Optimizer](optimize/README.md)
- `compact` proposes compact encodings from an inspection graph and exposes
  the checked converters. [HOLTrace-c converter](compact/README.md)
- `fastcheck` is a separate program, `holtrace-fastcheck`, which checks both
  formats with AArch64 assembly. It is an unverified, LLM-generated prototype.
  [Assembly checkers](fastcheck/README.md)
- `simplecheck` provides `holtrace-simplecheck`, an unverified Rust
  reference checker for both formats with its own HOL kernel.
  [Simple checkers and replay code comparison](simplecheck/README.md)

## Verification

`crates/spec` contains the `holtrace-spec` crate. It formalises sequent
derivability in HOL, the format and meaning of HOLTrace 1 with and without
claims, the tentative compact format HOLTrace-c, and conversions between
the formats. [Abstract specifications](spec/README.md)

Verus connects parts of the Rust implementation to those specifications.
The proofs cover ordinary validation and comparison, direct HOLTrace-c
validation, and the checked lossless converters exposed by `compact`.
Release CI runs Verus on `holtrace-spec`, `verify`, and `compact`. [Checker contracts](verify/README.md) · [Conversion contracts](compact/README.md)

Verification of `inspect` and `optimize` is still incomplete. A trusted HOL
Light checker can replay the ordinary output and check its declarations
and named sequents independently. [Proof coverage and assumptions](https://hol-light-family.github.io/holtrace-opt/correctness.html) · [Independent checkers](https://hol-light-family.github.io/holtrace-opt/correctness.html#second)
