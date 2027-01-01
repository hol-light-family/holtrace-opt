# Shortening a HOL Light trace with holtrace-opt

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

The example shortens an ordinary trace and converts it to HOLTrace-c.
The input contains the proof of `ONE_OR_PRIME` and the HOL Light library
theorems it uses. [HOLTrace sample traces](https://holtrace.cr.yp.to/)

Run the script from the repository root with `curl`, `gunzip` and either
`sha256sum` or `shasum` installed. The script builds `holtrace-opt` with Cargo
unless `HOLTRACE_OPT` names an existing executable.

```sh
examples/prime/run.sh
```

The sections below explain the steps, with commands to run by hand in this
directory. They need `holtrace-opt` [on the `PATH`](../../README.md#installation).
Git ignores the files that the script and the commands make.

## Shortening the trace

```sh
curl -O https://holtrace.cr.yp.to/prime.50.gz
gunzip -f prime.50.gz
holtrace-opt prime.50 -o short.50 --verify
```

The program reports the proof size after each pass. A successful comparison
prints `verified`, followed by the final inference count and size.
For this input, `holtrace-opt` 0.1.0 produced the following result, with the
elapsed time abbreviated.

```text
verified
written         42615 inferences  -53.21%     1304396 bytes     ... s
```

The verified comparison checks that `short.50` proves the same named
sequents from the permitted axioms and definitions of `prime.50`.
[Verified comparison](https://hol-light-family.github.io/holtrace-opt/correctness.html#verify)

The sizes in the last line and in the lines above it measure different
things. Like its input, `short.50` states each theorem after its inference, in
lines that are called claims. The last line gives the size of this file,
here 1.3 MB, compared with 2.4 MB for `prime.50`. The other lines leave the claims
out, and there the proof shrinks from 0.94 to 0.49 MB. The guide describes
[both forms of a trace](https://hol-light-family.github.io/holtrace-opt/guide.html#claims).

## Converting the trace to HOLTrace-c

[HOLTrace-c](../../crates/compact/holtrace-c.md) is an experimental, more compact format.
The preset `compact` prepares a proof for it:

```sh
holtrace-opt prime.50 -o for-compact.50 --preset compact --verify
holtrace-opt compact for-compact.50 -o short.5c --verify
```

`short.5c` should take about 130 kB. HOLTrace-c files never have claims, so compare
this with the 0.49 MB above.
