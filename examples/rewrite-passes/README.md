# Examples of the passes of holtrace-opt

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

`holtrace-opt` shortens a proof in *passes*, and each pass looks for one kind of
simplification opportunity. Every directory here has a short HOL Light proof for one
of the [passes](https://hol-light-family.github.io/holtrace-opt/rewrites.html), with its recorded trace.

| Pass | Simplification opportunity | Inferences before | Inferences after | Bytes before | Bytes after |
| --- | --- | --- | --- | --- | --- |
| [`reprove`](reprove/README.md) | The steps of a decision procedure for a sum | 88,679 | 78,876 | 899,405 | 794,497 |
| [`detours`](detours/README.md) | `DISCH` followed by `MP` | 156 | 14 | 1,211 | 391 |
| [`beta`](beta/README.md) | Arguments of a function applied one after the other | 14 | 11 | 294 | 264 |
| [`sink`](sink/README.md) | A fact that is assumed, and discharged at the end | 9 | 6 | 143 | 90 |
| [`orient`](orient/README.md) | Equations turned round and back | 16 | 3 | 149 | 101 |
| [`share`](share/README.md) | A new proof for an instance of a known theorem | 13 | 8 | 222 | 195 |
| [`lemmas`](lemmas/README.md) | The same steps for three terms | 18 | 9 | 292 | 245 |
| [`cut`](cut/README.md) | The same steps from three different facts | 33 | 26 | 292 | 287 |
| [`truth`](truth/README.md) | Conjunctions of long statements | 94 | 100 | 922 | 780 |
| [`lift`](lift/README.md) | Two instances with the same values | 6 | 4 | 159 | 140 |
| [`pick`](pick/README.md) | A statement with a cheaper derivation from known ones | 7 | 6 | 144 | 140 |
| [`numerals`](numerals/README.md) | Multiplication of two numerals | 42,242 | 22,110 | 516,672 | 267,496 |
| [`trivial`](trivial/README.md) | Reflexivity proved by `MK_COMB` | 3 | 1 | 102 | 100 |
| [`binders`](binders/README.md) | A term with two different bound names | 15 | 13 | 232 | 200 |
| [`group`](group/README.md) | Four substitutions with common pairs | 7 | 8 | 308 | 281 |
| [`patterns`](patterns/README.md) | Substitutions with values of the same form | 6 | 7 | 289 | 209 |
| [`rename`](rename/README.md) | Names of variables that need `INST` | 8,665 | 8,258 | 77,211 | 70,637 |
| [`tidy`](tidy/README.md) | Steps without effect | 12 | 8 | 185 | 171 |

The `reprove`, `numerals` and `rename` traces include the HOL Light library
facts used in their proofs. The recorded traces omit claims.
[Traces without claims](https://hol-light-family.github.io/holtrace-opt/guide.html#claims)

## Running an example

The script needs Rust, with which it builds `holtrace-opt` and a viewer. In the
root directory of the repository:

```sh
examples/rewrite-passes/run.sh lemmas
```

It shortens the trace and prints both versions, with one line for each inference:
its number, the rule with the numbers of its premises, and the theorem. Names on the
right are those of the named theorems. Of a long proof, it prints only the last
lines.

| File in `NAME/` | Content |
| --- | --- |
| `proof.ml` | The HOL Light script |
| `original.50` | Its recorded trace |
| `settings.sh` | The named theorems, and the options of `holtrace-opt` |
| `short.50` | Output of `run.sh`; git ignores it |

## Recording an example again

After a change of `proof.ml`, record its trace again. This needs a HOL Light with the
recorder of HOLTrace; the guide describes the
[installation](https://hol-light-family.github.io/holtrace-opt/guide.html#record).

```sh
HOL_LIGHT=PATH/TO/hol-light examples/rewrite-passes/record.sh lemmas
```

The recorder uses the versions listed in the script. [Version pins](record.sh)
