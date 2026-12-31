# Shortening traces of large mathematical proofs

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

The script `run.sh` in this directory downloads the published trace of a large
proof, shortens it with `holtrace-opt`, and converts it to the experimental format
[HOLTrace-c](../../crates/compact/holtrace-c.md). Most of the traces come from
[HOLTrace](https://holtrace.cr.yp.to/).

| Name | Theorem | Source | Download |
| --- | --- | --- | --- |
| `jordan` | Jordan curve theorem | HOL Light library | 19 MB |
| `fta` | Fundamental theorem of algebra | HOL Light library | 53 MB |
| `abc` | abc conjecture | [ATG](https://github.com/hol-light-family/ATG/tree/main/ABC) | 142 MB |
| `fermat` | Fermat's last theorem | [ATG](https://github.com/hol-light-family/ATG) | 198 MB |
| `fermat-certificate` | Fermat's last theorem, another proof, [shortened before](https://hexagonmath.org/2612.04538) by Josef Urban | [verified-holtrace](https://github.com/JUrban/verified-holtrace) | 548 MB |
| `navier-stokes` | Blowup in finite time for the forced Navier–Stokes equations | [Navier_Stokes](https://github.com/hol-light-family/Navier_Stokes) | 273 MB |
| `poincare` | Poincaré conjecture | [poincare](https://github.com/hol-light-family/poincare) | 971 MB |

## Running an example

The script needs curl, [zstd](https://github.com/facebook/zstd), `sha256sum` or
`shasum`, and Rust, with which it builds `holtrace-opt`. In the root directory
of the repository:

```sh
examples/big-math/run.sh jordan
```

It writes these files to `examples/big-math/jordan/`. Git ignores them.

| Step | Output | Content |
| --- | --- | --- |
| `download` | `original.50.zst` | The trace, after a comparison with its SHA-256 checksum |
| `prune` | `pruned.50` | Only the inferences that the main theorems need, without claims |
| `shorten` | `short.50` | `pruned.50` after the passes of `holtrace-opt` |
| `compact` | `short.5c` | `pruned.50` after the preset `compact`, in the format HOLTrace-c |
| `measure` | `results.md` | Inference counts and sizes. Run this step explicitly to refresh the table |

To run only some steps, name them: `run.sh jordan download prune`. The script
skips a step whose output exists. The steps `shorten` and `compact` check their
output with [`--verify`](../../docs/correctness.html).

## Results

The directory of each proof has a `results.md` with the hash of the published trace,
for example [`jordan/results.md`](jordan/results.md). To compare a run with it:

```sh
examples/big-math/run.sh jordan
examples/big-math/run.sh jordan measure
git diff examples/big-math
```

The output can differ across `holtrace-opt` versions or when the available
memory changes which passes run. The largest examples can take hours and
need tens of gigabytes of memory. Set `THREADS` to change the default of
eight worker threads for the rewriting steps.

## Adding a proof

Make a directory with a file `settings.sh`, as in
[`jordan`](jordan/settings.sh). It sets the address and checksum of a trace
compressed with zstd, the names of the theorems to keep, and the options for the
step `shorten`.
