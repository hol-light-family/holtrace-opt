# optimize: the program holtrace-opt

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

This crate contains the command-line program and its library. For installation
and use, see the [main README](../../README.md) and the
[guide](https://hol-light-family.github.io/holtrace-opt/guide.html).

When shortening an ordinary trace, the program runs these steps.

1. Prune to the selected theorems (all named theorems by default), then replay
   the retained lines in the [`inspect` kernel](../inspect/README.md).
2. Run the *passes*. They propose new derivations of the same theorems and
   drop inferences that those derivations no longer need.
3. Write the new trace, replay it, and compare its axioms, definitions and
   named theorems with the pruned input. With `--no-check`, replay the result
   before writing and skip the optimizer's comparison of the output file.

Shortening may rename bound variables in a theorem's hypotheses. This is
alpha-renaming. For example, `λx. x` and `λy. y` denote the same HOL term
when `x` and `y` have the same type. [HOL terms](../spec/src/hol.rs)

The verified kernel checks the shortened trace against the original input
when `--verify` is set or a hypothesis of a selected theorem contains a
lambda abstraction. It compares the selected theorems up to alpha-renaming.
Run `holtrace-opt compare --alpha OLD NEW` to compare two traces this way.
[Verified shortening checks](https://hol-light-family.github.io/holtrace-opt/correctness.html#checks)

| Path | Content |
| --- | --- |
| `src/main.rs`, `src/usage.rs` | Command line |
| `src/passes` | The passes. `tidy.rs` is the smallest one |
| `src/analysis` | Facts about a proof that several passes use, such as dominators |
| `src/pipeline.rs`, `src/config.rs`, `presets` | Execution and configuration of the passes |
| `src/slices.rs` | Slices of a large proof, for `--preset large` |
| `src/rebuild.rs`, `src/outline.rs` | Copying a proof with a hook for each inference, and removal of unused ones |
| `src/trace` | Reader, writer, pruning, order of lines, check of the finished file |
| `src/theory.rs` | Comparison of axioms, definitions and theorems |
| `src/merge.rs`, `src/split.rs`, `src/families.rs` | The commands `merge` and `split` |
| `src/convert.rs` | Candidate encoding and the inspection-kernel replay for the crate [`compact`](../compact/README.md) |
| `examples/show.rs` | A viewer that prints one line for each inference |

[Rewrites](https://hol-light-family.github.io/holtrace-opt/rewrites.html) explains the passes, and
[Adding a pass](https://hol-light-family.github.io/holtrace-opt/rewrites.html#add) the steps for a new one.

The feature `verify`, which is on by default, adds `validate`, `compare` and `--verify`
and uses the verified byte converters for `compact` and `expand`. [Verified kernel and conversion contracts](../verify/README.md)

The pass `reprove` contains `laws.50`, recorded proofs of laws about numbers,
sums and machine words. After a change of `src/passes/reprove/laws.ml`, run
`record-laws.sh` in the same directory, and commit both files.
