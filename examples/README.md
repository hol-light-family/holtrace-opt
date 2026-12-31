# Examples for holtrace-opt

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

- Shorten a small trace and read the progress output. [Prime trace](prime/README.md)
- Run a rewrite pass and inspect the recorded proof before and after it.
  [Rewrite passes](rewrite-passes/README.md)
- Shorten and convert a published trace, then measure its size.
  [Large proofs](big-math/README.md)

## Running and cleaning an example

Run `make` in an example directory, or use `make -C examples/big-math/jordan`
from the repository root. Use `make clean` in the same directory to remove
generated traces, statistics and partial files. Cleanup keeps the cached
download and the checked-in inputs and results available for the next run.

For a large proof, `make measure` also reruns the measurements and updates
`results.md`.
