# holtrace-opt

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.
Expect that things break (in which case, please report them!), and always check reduced proof traces against
independent kernels, such as the [checkers of HOLTrace](https://holtrace.cr.yp.to/verify.html),
[verified-holtrace](https://github.com/JUrban/verified-holtrace) or
[HolLean](https://github.com/hol-light-family/HolLean).

`holtrace-opt` reduces the size of recorded HOL Light proofs. It prunes a trace
to the selected theorems, then searches for shorter proofs with the same named
statements, axioms and definitions as the pruned trace. It also converts
HOLTrace 1 files to HOLTrace-c, an experimental format for direct replay.
[HOLTrace](https://holtrace.cr.yp.to/) · [HOLTrace-c](crates/compact/holtrace-c.md)

The program can also validate, compare, merge and split traces.

## Installation

Installation requires Linux or macOS, Git, and Rust 1.89 or later.
[Rust installation](https://www.rust-lang.org/tools/install)

```sh
git clone https://github.com/hol-light-family/holtrace-opt
cd holtrace-opt
cargo install --path crates/optimize --locked
```

Cargo puts the program into its directory for binaries, usually
`~/.cargo/bin`. `holtrace-opt --version` confirms that the shell finds it.

## Shortening a first trace

[`examples/prime`](examples/prime/README.md) downloads a small trace of the HOLTrace
package, shortens it, and converts it to HOLTrace-c:

```sh
HOLTRACE_OPT=holtrace-opt examples/prime/run.sh
```

To shorten another trace:

```sh
holtrace-opt INPUT.50 -o OUTPUT.50 --verify
```

The examples show individual rewrite passes and shortening runs on large
proofs. [Recording a HOL Light trace](https://hol-light-family.github.io/holtrace-opt/guide.html#record) · [Rewrite and shortening examples](examples/README.md)

## Verification

`holtrace-spec` formalises sequent derivability in HOL and the format and
meaning of HOLTrace 1 and HOLTrace-c. Verus checks ordinary validation and
comparison, direct compact validation, and lossless conversion against these
specifications. [Verus](https://github.com/verus-lang/verus) · [Crate verification](crates/README.md)

The rewriting passes and the kernel that they use, in the crates `optimize`
and `inspect`, are not verified. Use `--claims` to write a trace that the
HOLTrace checkers can replay independently.
[Independent checkers](https://hol-light-family.github.io/holtrace-opt/correctness.html#second)

## Results for large proofs

| Theorem | Input SHA-256 | Pruned inferences | Shortened inferences | Pruned size | Shortened size | Compact size | Pruned + zstd | Shortened + zstd | Compact + zstd |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Jordan curve theorem | [`15e06b6c308e…`](examples/big-math/jordan/results.md) | 3,116,989 | 714,986 | 31.0 MB | 8.4 MB | 2.5 MB | 8.0 MB | 3.0 MB | 1.3 MB |
| Fundamental theorem of algebra | [`a7017473e947…`](examples/big-math/fta/results.md) | 9,806,520 | 2,158,541 | 107.2 MB | 29.9 MB | 8.7 MB | 25.0 MB | 10.0 MB | 4.2 MB |
| abc conjecture | [`f8746b260a9b…`](examples/big-math/abc/results.md) | 22,916,590 | 8,471,246 | 312.7 MB | 139.5 MB | 29.8 MB | 73.5 MB | 40.6 MB | 14.4 MB |
| Fermat's last theorem | [`fc940cb3f117…`](examples/big-math/fermat/results.md) | 31,743,086 | 11,925,642 | 421.3 MB | 187.4 MB | 40.5 MB | 101.0 MB | 55.9 MB | 19.7 MB |
| Fermat's last theorem, shortened before by Josef Urban | [`0855db88317c…`](examples/big-math/fermat-certificate/results.md) | 52,629,114 | 25,469,700 | 698.4 MB | 392.0 MB | 99.5 MB | 200.6 MB | 140.0 MB | 49.6 MB |
| Blowup for the forced Navier–Stokes equations | [`0b33eb3e2fc9…`](examples/big-math/navier-stokes/results.md) | 51,778,008 | 6,976,201 | 540.1 MB | 114.8 MB | 27.0 MB | 101.6 MB | 34.9 MB | 13.0 MB |
| Poincaré conjecture | [`2589e858cc15…`](examples/big-math/poincare/results.md) | 167,794,071 | 30,465,644 | 1726.2 MB | 467.6 MB | 94.6 MB | 364.1 MB | 141.6 MB | 45.1 MB |

The ordinary sizes exclude claims. The compact files come from separate runs
of the `compact` preset followed by conversion. The final three columns give
sizes after `zstd -19 --long=27`. Each hash identifies the published input.
[Inputs and measurement commands](examples/big-math/README.md)

## Documentation

Open `docs/index.html` to read the manual from a checkout.
[Online manual](https://hol-light-family.github.io/holtrace-opt/)

- [Recording, shortening and converting traces](https://hol-light-family.github.io/holtrace-opt/guide.html)
- [Proof rewrite passes](https://hol-light-family.github.io/holtrace-opt/rewrites.html)
- [Validation guarantees and trusted code](https://hol-light-family.github.io/holtrace-opt/correctness.html)
- [Command and configuration reference](https://hol-light-family.github.io/holtrace-opt/reference.html)
- [HOLTrace-c format reference](crates/compact/holtrace-c.md)
- [Comparison of HOLTrace 1 and HOLTrace-c](https://hol-light-family.github.io/holtrace-opt/holtrace-c-vs-1.html)
- [Crate structure and verification](crates/README.md)

## TODO

- Specify and verify the `optimize` and `inspect` crates. Independent replay
  of the ordinary output with a trusted HOL Light checker makes these proofs
  optional for soundness.
- Add `SOUNDNESS.md` explaining the tool's soundness guarantees and assumptions.
- Review, discuss and refine the HOLTrace-c format.

## Related Work

- [HOLTrace](https://holtrace.cr.yp.to/) by Daniel J. Bernstein defines the
  format of the traces and provides tools to record, prune, check and print
  them. The command `prune` follows its `holtrace-prune`.
- [HOL Light](https://github.com/jrh13/hol-light) by John Harrison and
  others is the prover behind the traces. The kernels of `holtrace-opt`
  implement its rules, and follow its `fusion.ml` where names and orders
  matter.
- [Fermat's Last Theorem in Thirty Seconds](https://hexagonmath.org/2612.04538)
  by Josef Urban is, to our knowledge, the first semantic simplification of a
  trace in the HOLTrace format: beyond pruning, it shares derivations, learns lemmas and
  replaces expensive proofs. Its repository
  [verified-holtrace](https://github.com/JUrban/verified-holtrace) has the
  scripts, and a checker whose machine code is proved correct.
- [hol2dk](https://github.com/Deducteam/hol2dk) records HOL Light proofs in a
  format of its own and translates them to other provers. It already
  simplified proofs by rewrite rules and removed unused steps in 2024.
- [mlkem-native](https://github.com/pq-code-package/mlkem-native) contains
  the pruner whose method and output `prune` reproduces.
- [HolLean](https://github.com/hol-light-family/HolLean) replays traces in
  Lean. The outputs of `holtrace-opt` were also tested with it.
