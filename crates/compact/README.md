# compact: the experimental trace format HOLTrace-c

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

HOLTrace-c records HOL proofs as declarations and proof expressions. The
`compact` crate reads the format and proposes shorter encodings. In the
default build, `holtrace-opt compact` preserves every axiom, definition and
named theorem. Giving theorem names selects their dependencies. To keep
all named theorems while dropping unused declarations, run:

```sh
holtrace-opt prune input.50 -o pruned.50
holtrace-opt compact pruned.50 -o pruned.5c
```

**NOTE:** HOLTrace-c is unstable. The format can change with any new version of
`holtrace-opt`, and other versions may not read existing files. Keep the
original traces.

The format reference describes the syntax and replay of HOLTrace-c files.
The Verus specification relates the file bytes to the final replay tables.
[Format reference](holtrace-c.md) · [HTML reference](https://hol-light-family.github.io/holtrace-opt/holtrace-c.html) · [Verus file semantics](../spec/src/compact/file.rs) · [Comparison with HOLTrace 1](https://hol-light-family.github.io/holtrace-opt/holtrace-c-vs-1.html)

The reference tests check the sample file and the proof expressions
paired with expected sequents. They compare the generated HTML with the
copy in the manual. Set `UPDATE_DOCS=1` when running the tests to
regenerate the page. [Reference tests](tests/spec.rs)

## Contracts and implementations

The file contracts relate original bytes to the checker’s final state and
to the bytes returned by both converters. The reader and writer contracts
cover individual records, macro expansion and document assembly.
[Validation](../verify/src/spec.rs) · [Conversion](../verify/src/spec/conversion.rs) · [Reader](../verify/src/compact_wire/contract.rs) · [Writer](src/spec/writer.rs)

| Operation | Implementation | Supporting proofs |
| --- | --- | --- |
| Direct compact validation | [Record loop](../verify/src/io/compact.rs), [checked expression evaluator](../verify/src/compact/expression.rs) | [File evaluation](../verify/src/proof/compact_file.rs) |
| Lossless compaction | [Candidate check](../verify/src/io/conversion.rs), [canonical writer](../verify/src/io/canonical.rs) | [Reference encoding](../spec/src/conversion/encode.rs) |
| Expansion to either ordinary dialect | [Ordinary writer](../verify/src/compact/expand/emit.rs) | [Abstract expansion](../spec/src/conversion/file.rs) |
| Decoding compact records | [Reader](../verify/src/compact_wire/reader.rs) | [Record boundaries](../verify/src/compact_wire/reader_proof.rs), [base-32 numbers](../verify/src/compact_wire/number_proof.rs) |
| Checking macro compression and assembling bytes | [Macro checker](src/translate/check_compression.rs), [document writer](src/translate/document.rs) | [Decoding emitted expressions](src/proof/writer.rs) |

| Module | Content |
| --- | --- |
| `format`, `reader` | Symbols and streaming decoding re-exported from [`verify::compact_wire`](../verify/src/compact_wire/mod.rs) |
| `replay`, `eval` | Inspection replay of compact records and proof expressions into an `inspect::Proof` |
| `goal` | Known parts of a statement whose proof is still to be read |
| `rules`, `lemma`, `net` | Derived rules, theorems as rules, and the search for a rule by its goal |
| `order` | HOL Light's order of hypotheses |
| `rename` | Renaming of variables, so that equal steps look the same |
| `translate` | Candidate writer with expression selection and macro compression |

With the pinned toolchain from [CI](../../.github/workflows/ci.yml),
`cargo verus verify --locked -p verify` checks the whole-file decoder
against the compact byte grammar, including headers, record boundaries,
names, numbers and expression tokens. At end of input the decoded commands
are exactly those of the supplied bytes.
`cargo verus verify --locked -p compact --features verify` checks
expression byte emission, macro calls, table references and recent-theorem
recall. The macro compressor checks its proposed dictionary against the
original symbols and their operand counts. If the check fails, it emits the
original expressions.

The default `compact` API re-exports the checked file operations from
`verify`. `compact_bytes` checks the proposed bytes against the ordinary
input. If the proposal fails, the canonical encoder writes the ordinary
proof using explicit compact references. `expand_compact_bytes` records
the kernel steps of direct compact replay and writes the selected ordinary
dialect. Both operations preserve the signature and the ordered lists of
axioms, constant definitions and type definitions. Each theorem name
keeps its exact sequent, including bound-variable names and hypothesis
order. Names may be listed in a different order. Expanding a converted
file with named theorems passes ordinary comparison in both directions.
[Abstract conversion relation](../spec/src/conversion/lossless.rs) · [Round-trip comparison](../spec/src/conversion/comparison.rs) · [Executable conversion](../verify/src/io/conversion.rs) · [Expansion](../verify/src/io/compact.rs)

`translate::candidate` proposes bytes from an inspection graph.
`replay::inspect_proof` builds this graph in the `inspect` kernel.
`validate_compact_bytes` checks the original compact file with the
`verify` kernel. [Compact validation](../verify/src/io/compact.rs)
