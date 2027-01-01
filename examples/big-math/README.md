# Shortening traces of large mathematical proofs

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

The script `run.sh` in this directory downloads the published trace of a large
proof, shortens it with `holtrace-opt`, and converts it to the experimental format
[HOLTrace-c](../../crates/compact/holtrace-c.md). Most of the traces come from
[HOLTrace](https://holtrace.cr.yp.to/).

| Name | Theorem | Source | Download |
| --- | --- | --- | --- |
| [`jordan`](jordan/) | Jordan curve theorem | HOL Light library | 19 MB |
| [`fta`](fta/) | Fundamental theorem of algebra | HOL Light library | 53 MB |
| [`abc`](abc/) | abc conjecture | [ATG](https://github.com/hol-light-family/ATG/tree/main/ABC) | 142 MB |
| [`fermat`](fermat/) | Fermat's last theorem | [ATG](https://github.com/hol-light-family/ATG) | 198 MB |
| [`fermat-certificate`](fermat-certificate/) | Fermat's last theorem, another proof, [shortened before](https://hexagonmath.org/2612.04538) by Josef Urban | [verified-holtrace](https://github.com/JUrban/verified-holtrace) | 548 MB |
| [`navier-stokes`](navier-stokes/) | Blowup in finite time for the forced Navier–Stokes equations | [Navier_Stokes](https://github.com/hol-light-family/Navier_Stokes) | 273 MB |
| [`poincare`](poincare/) | Poincaré conjecture | [poincare](https://github.com/hol-light-family/poincare) | 971 MB |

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
output with [`--verify`](https://hol-light-family.github.io/holtrace-opt/correctness.html).

## Results

The SHA-256 hashes identify the published `.50.zst` inputs.

| Theorem                                   | Input SHA-256                                                      | Shortened inferences | Shortened size | Compact size | Shortened + zstd | Compact + zstd |
| ----------------------------------------- | ------------------------------------------------------------------ | -------------------: | -------------: | -----------: | ---------------: | -------------: |
| [Jordan](jordan/results.md)               | `15e06b6c308e78bfa448e7515d747e7df58b6f9fba59782b95b737aed0b0095c` |              714,986 |         8.4 MB |       2.5 MB |           3.0 MB |         1.3 MB |
| [FTA](fta/results.md)                     | `a7017473e947997a9929e4f66409d203d2875f535a07462e37f4917732707766` |            2,158,541 |        29.9 MB |       8.7 MB |          10.0 MB |         4.2 MB |
| [abc](abc/results.md)                     | `f8746b260a9b736d7c036ba63efd6bdc3e4475946498c6862a8fd576e49d237b` |            8,471,246 |       139.5 MB |      29.8 MB |          40.6 MB |        14.4 MB |
| [Fermat (ATG)](fermat/results.md)         | `fc940cb3f1173d49dcce1bce9ee1fd04263262ae34189318dbc93c9e57aa2df1` |           11,925,642 |       187.4 MB |      40.5 MB |          55.9 MB |        19.7 MB |
| [Wiles](fermat-certificate/results.md)    | `0855db88317c7b866f121e678625fe30aeecb068cf89a2a91ca0bc1a4fbd576b` |           25,412,791 |       390.3 MB |      99.5 MB |         139.5 MB |        49.6 MB |
| [Navier–Stokes](navier-stokes/results.md) | `0b33eb3e2fc98ca3d70483232b4fc3bb7712a82d7aa646374d07f823584009a5` |            6,976,201 |       114.8 MB |      27.0 MB |          34.9 MB |        13.0 MB |
| [Poincaré](poincare/results.md)           | `2589e858cc15cd885b20ae11e7cdc29a2c7ec8afe5c927b321ffc6b5d2455d8b` |           30,465,644 |       467.6 MB |      94.6 MB |         141.6 MB |        45.1 MB |

Run these commands from the repository root to compare a new run with the
recorded measurements.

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
