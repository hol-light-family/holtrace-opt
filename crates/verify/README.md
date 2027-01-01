# verify: a HOL Light kernel proved correct with Verus

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

This crate implements the kernel used by validation, comparison and lossless
conversion.

- `holtrace-opt validate TRACE` checks one trace, and prints the axioms,
  definitions and theorems.
- `holtrace-opt compare OLD NEW` checks two traces, and that the new one proves
  the same named theorems as the old one without further axioms. The option
  `--verify` does this for the input and the output of `holtrace-opt`.

Verus checks the kernel and comparison against the HOL and trace
specifications. The checker replays both HOLTrace 1 dialects and checks
explicit claims. For HOLTrace-c, `validate` feeds compact records directly
to the same kernel. The CLI expands compact inputs for `compare`.
[Proof coverage](https://hol-light-family.github.io/holtrace-opt/correctness.html#verify) · [Inspection kernel used for rewriting](../inspect/README.md)

The [specification crate](../spec/README.md) defines HOL and the two
trace formats. Its [claims](../spec/src/trace/claims.rs) give the statements
of validation and comparison. A theorem in an accepted file follows from
the reported axioms and definitions. Compared theorems must have the same
statements and agree on the definitions of the symbols they mention. Output
axioms must occur in the input.

## Contracts and implementations

The [executable contracts](src/spec.rs) relate input bytes, requested theorem names
and the returned axioms, definitions and named sequents. `file_result` selects the
ordinary or compact contract by the file header. For ordinary files,
`compare_bytes` checks the selected sequents, the ordered subsequence of
output axioms, and the definitions reached from the output axioms and
selected sequents. An empty selection compares all names in both files.
`compare_both_bytes` checks this relation in each direction. The
[comparison contracts](src/spec/comparison.rs) distinguish semantic
refusal from a capacity limit. `compare_reader` returns the corresponding
result for buffered input, including read errors. The `compare` wrapper
formats its diagnostics. Both assume each reader supplies a fixed finite
file.

| Operation | Implementation | Supporting proofs |
| --- | --- | --- |
| Format selection and ordinary validation | [Dispatch](src/io/dispatch.rs), [ordinary record loop](src/io/validate.rs) | [Record boundaries](src/proof/validation.rs) |
| Direct HOLTrace-c validation | [Compact record loop](src/io/compact.rs), [proof expression evaluator](src/compact/expression.rs) | [Evaluation of file prefixes](src/proof/compact_file.rs), [typing](src/proof/compact_typing.rs) |
| HOL replay and comparison | [Kernel](src/kernel/mod.rs), [single trace](src/claims/validate.rs), [comparison](src/io/compare.rs) | [Table interpretation](src/proof/link.rs), [agreement of theories](src/proof/comparison.rs) |

Each successful inference in `src/kernel/rules.rs` returns a theorem provable in
the current HOL theory. The replay tables carry a proof-only sequence of legal
declarations. Adding an axiom or definition extends this sequence and preserves
the theorems already recorded. Both checks use the declarations from their
actual runs. Bound-variable names and hypothesis order remain visible when
comparing the statements denoted by decoded trace lines.

For an ordinary byte slice, `validate_bytes` succeeds exactly when the abstract checker
accepts the bytes and requested names, unless a kernel or decoder capacity
is reached. On success the concrete tables contain the same axioms,
definitions and named sequents as the final abstract state. The recorded
declarations justify these claims. `validate_reader` takes a buffered input,
selects the ordinary or compact checker, and returns its structured result.
`validate` uses that result for the command-line diagnostic.

For HOLTrace-c, `validate_compact_bytes` checks the original bytes directly.
A successful run agrees with the unique abstract evaluation on the signature,
axioms, definitions, theorem table and named sequents. A semantic refusal
excludes every abstract evaluation that contains the requested names.
A capacity error reports the table and observed row count, or the
memoization generation. Verus checks the reported count against the
corresponding bound. With no names requested, this function accepts
a compact file without named theorems. The command `validate` refuses it.
[Compact validation contract](src/spec.rs) · [Compact file semantics](../spec/src/compact/file.rs)

`File::start` recognizes exactly the two HOLTrace 1 headers. For each
record, `File::read` agrees with abstract decoding and replay unless it reports
a capacity limit. `File::finish` succeeds exactly when the concatenated bytes
satisfy the abstract acceptance predicate for the requested names.
The returned tables represent the replay in the [ordinary specification](../spec/src/v1/mod.rs), include every
requested theorem name and justify the HOL claims in the theory of the run.
With claims, a theorem reference counts claim lines. Without claims, it
counts inferences. The specification uses unbounded positions in both modes.

The `merge --verify` axiom check requires each output axiom to occur in
one input with all the definitions on which that axiom depends. Checking
these definitions follows the constants and type constructors in their
terms and types. A type definition contributes both defining equations.
The byte-slice contract distinguishes a missing axiom or definition from
a read or capacity error. [Abstract axiom comparison](../spec/src/trace/axioms.rs) · [Executable comparison](src/io/axioms.rs)

## Lossless conversion

`compact_bytes` accepts a candidate from the optimizing writer only if
both files replay with the same type operators, constants, HOL declarations
and named sequents. Axioms, constant definitions and type definitions each
keep their input order. Every named sequent keeps its bound-variable names
and hypothesis order. If the candidate fails that check or the optimizer
cannot produce one, the canonical writer encodes each ordinary record.
It accepts either ordinary header and also handles files with no named
theorem. A valid input can exceed a kernel capacity or the compact 32-bit
count for a list of operands. [Conversion contracts](src/spec/conversion.rs) · [Candidate comparison](src/io/conversion.rs) · [Canonical writer](src/io/canonical.rs) · [Abstract relation](../spec/src/conversion/lossless.rs)

`expand_compact_bytes` runs the direct compact checker and records its
primitive kernel steps. The ordinary output replays to the same signature,
declarations and named sequents. Its header selects explicit claims or
`noclaims`. An empty constructor name inside a type definition can
be legal in a compact file, while an ordinary syntax row for its explicit
claim requires a nonempty name. The definition can still be expanded with
`--no-claims`. The writer cannot refuse a name when the abstract
`can_spell_expansion` condition holds. It checks the saved types and terms,
and, for claimed output, each intermediate theorem. [Expansion entry point](src/io/compact.rs) · [Ordinary writer](src/compact/expand/emit.rs) · [Abstract expansion](../spec/src/conversion/file.rs)

HOL Light takes the parameters of a new type from its defining predicate,
in bytewise order. [The named-syntax proof](../spec/src/trace/refine.rs) proves that HOL and trace replay
agree on this list.

## Reading the printed result

`Valid::report` specifies the text for the accepted state and requested
names. It includes axioms, constant definitions, type definitions,
selected sequents and counts. A successful `Valid::write` sends exactly
its UTF-8 encoding to the writer. A constant that could be read as a
variable is marked with `const`: `(const x:A)` stands for a constant, and
`(x:A)` for a free variable. A name that could be read as other text is in
quotes. A type definition displays its representation equation. When rendering a term crosses 1 MiB of UTF-8 text, the printer
skips further subterms and marks the result `... (too long)`. [Report text](../spec/src/presentation/report.rs) · [Public method](src/io/print.rs) · [Output contract](src/spec/report.rs)

## Proof assumptions

- The definitions of [HOL](../spec/src/hol.rs), of the [abstract claims](../spec/src/trace/claims.rs)
  and of their [concrete interpretation](src/claims/tables.rs).
- The buffered contract assumes each reader supplies a fixed finite file
  and that successful reads consume bytes through the next LF or EOF.
  Comparing several readers assumes their positions are independent. Verus checks the UTF-8 encoding of requested names,
  dispatch, and both replay loops. Rust formats diagnostic messages.
  For `compare`, the verified [record reader](src/io/read.rs) and
  [name selection](src/io/compare.rs) connect both byte streams to the
  comparison. An empty request selects every theorem name in both files.
- The report uses the standard library to write UTF-8 to the caller’s output.
  [Output contract](src/io/print/report.rs)
- For `merge --verify`, the iterator supplies the modeled sequence of
  independent input readers. Byte-slice comparison takes the files directly. [Iterator and I/O contracts](src/io/axioms.rs)
- For `compare`, [decoded replay](../spec/src/trace/mod.rs) and the named
  syntax and rule results that determine the statements of a trace.
- The pinned Verus toolchain, its standard library, Z3 and the Rust compiler.
  The executable proofs use 64-bit `usize`. The abstract HOL and trace
  semantics use unbounded mathematical positions.

## Checking the proofs

To check the specifications and proofs, run this command in `crates/verify`
with the Verus and Rust versions pinned in CI.
[CI toolchain](../../.github/workflows/ci.yml)

```sh
cargo verus verify --locked
```

The workspace dependency `vstd` belongs to the pinned Verus release.
The rustfmt configuration skips this crate's Verus syntax.
