# holtrace-fastcheck: checkers for AArch64 in assembly

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

`holtrace-fastcheck` replays a HOL Light proof recorded in a HOLTrace file, and
accepts the file if every inference is valid. It contains two checkers that are
written in AArch64 assembly for speed: one for HOLTrace 1, with or without
claims, and one for HOLTrace-c. They are tested, but not verified.
`holtrace-opt validate` accepts the same formats, runs on other processors, and
has a kernel verified with Verus. [Verified checker](../verify/README.md)

[Design and speed of the checkers](../../docs/fastcheck.html)

## Check a file

The program needs Linux on AArch64, a processor with the CRC32 instructions, and
a C compiler for the build. All Armv8.1 processors have these instructions.

In the root of the repository, run:

```sh
cargo build --release --locked -p holtrace-fastcheck
target/release/holtrace-fastcheck crates/fastcheck/tests/v1/rules.50
```

The first line of the file selects the checker: `HOLTrace 1`,
`HOLTrace 1 noclaims` or `HOLTrace-c` with its version. For a valid file, the
output is the names of its theorems and the counts:

```text
theorem n0
...
valid: 17 theorems, 21 inferences, 0 axioms, 0 definitions, 0 types
```

With `--print` before the file name, the program also writes all axioms,
definitions and named theorems as terms. A valid file shows only that the named
theorems follow from its axioms and definitions. Compare all three with the
intended ones.

| Exit status | Meaning |
| --- | --- |
| 0 | Every line is valid |
| 1 | Refused. Standard error has `refused: line N: <reason>` |
| 2 | Wrong command line, or unsupported system or processor |
| 3 | The output could not be written |

On other systems, the package builds a program that only prints an error.

## Source files

| Path | Content |
| --- | --- |
| [`aarch64/`](aarch64/README.md) | The two checkers, their interface and limits |
| `src/main.rs` | Command line and output |
| `src/aarch64.rs` | Selection of the checker, memory, and the calls into the assembly |
| `build.rs` | Runs the C compiler in `CC`, or `cc`, on the assembly |
| `tests/` | Valid and damaged files in all three formats |

The tests compare the verdict, the counts and the refused line with the crate
`verify`. They also call the checkers directly, with a work area full of old
data, small output buffers and wrong arguments:

```sh
cargo test --release --locked -p holtrace-fastcheck
```
