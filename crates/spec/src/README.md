# HOL and HOLTrace specification modules

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

HOLTrace 1 and HOLTrace-c record declarations and inferences from HOL
Light. The Verus definitions specify replay for both formats. The
soundness proofs establish that each named sequent in a successful replay
is derivable in higher-order logic (HOL) from the file’s declarations.
[Specification overview](../README.md)

## HOL derivability

`proves` defines derivability of a sequent `Γ ⊢ p` from a theory’s axioms
by the ten primitive inference rules. `legal` requires each declaration
to be allowed in the theory built by the preceding declarations.
`theory_of` gives the available type operators, constants and axioms.
[HOL definitions](hol.rs)

## File syntax and replay

`step` applies one decoded instruction to the replay tables. `replay`
starts with the built-in HOL symbols and applies the instructions in
order. Both formats use these steps for primitive inference.
[Decoded instructions](trace/mod.rs) · [Replay tables](trace/state.rs) · [Primitive rules](trace/rules.rs)

### HOLTrace 1

`decode` reads the records of either dialect, with or without claims,
and resolves references to absolute indices. `accepts_bytes` requires
successful replay, at least one named theorem and every requested name.
[HOLTrace 1 syntax and acceptance](v1/mod.rs)

### HOLTrace-c

`parses` reads the bytes as commands and leaves proof expressions as
sequences of symbols. `evaluate` processes the commands in order and
uses `dispatch` to interpret each proof symbol under its current goal.
[Compact syntax](compact/wire.rs) · [File evaluation](compact/file.rs) · [Proof expression evaluation](compact/eval.rs)

`validates` relates the bytes to the final replay tables. `accepts_bytes`
also requires every requested theorem name. [Compact validation](compact/file.rs)

## Soundness and completeness

`st_claims` reads the axioms, definitions and named sequents from the
replay tables. `justifies` requires legal declarations and derivability
of each named sequent from those declarations.
[Interpretation in HOL](trace/claims.rs)

- `v1_bytes_sound` proves that the named sequents of an accepted
  HOLTrace 1 file follow from its listed declarations. [Ordinary soundness](v1/soundness.rs)
- `compact_file_has_v1_proof` gives ordinary instructions that replay
  with the same declarations and named sequents as a valid HOLTrace-c
  file. Each named sequent is derivable from those declarations.
  [Compact soundness](conversion/file.rs)
- `v1_complete` applies to either HOLTrace 1 dialect when the legal
  declarations, sequent and theorem name fit its spelling rules. The
  sequent is derivable from those declarations exactly when an accepted
  file lists them and names the sequent. [Ordinary completeness](v1/completeness.rs)

The decoded soundness proof establishes derivability after each
instruction. The decoded completeness proof constructs a trace from a
HOL derivation. Its construction renames auxiliary variables when
writing the proof requires spellable names.
[Replay soundness](trace/soundness.rs) · [Decoded completeness](trace/completeness.rs) · [Derivation construction](trace/derivations.rs) · [Spellable derivations](trace/derivations/wire.rs)

## Conversion between formats

`converts` relates replayable files with the same declared symbols,
axioms, definitions and exact named sequents. The named sequents
retain their bound-variable names and hypothesis order.
[Lossless byte conversion](conversion/lossless.rs)

For compaction, `encode` maps ordinary instructions to compact records.
For a replayable ordinary file, `v1_has_full_compact_proof` shows that
the explicit compact encoding preserves declarations and named sequents.
The compact writer produces valid bytes when the encoding meets
`writable_file`.
[Record encoding](compact/mod.rs) · [Encoding proof](conversion/encode.rs) · [Compact writer](compact/write.rs) · [Compact decoding round trip](conversion/wire.rs)

For expansion, `expand_file` extracts ordinary instructions from
a successful compact evaluation. `expand_file_preserves` proves that replay of those
instructions preserves declarations and named sequents.
[Expansion and preservation](conversion/file.rs)

The ordinary writers serialize writable instructions with or without
inference claims. The spelling modules define the shared encodings for
numbers and names and the spelling conditions for ordinary traces.
[Writer without claims](v1/write.rs) · [Writer with claims](v1/write/claimed.rs) · [Shared spelling](spelling.rs) · [Ordinary spelling](v1/spelling.rs)

## Comparison and validation reports

`compares` relates two ordinary files that agree on the selected named
sequents and their required definitions. The input must supply the
output’s axioms, and the definitions used by those axioms must also
agree. [Ordinary comparison](trace/comparison.rs)

`round_trip_compares` proves that a lossless round trip through
HOLTrace-c passes ordinary comparison in both directions. The source
must have at least one named theorem. [Round-trip comparison](conversion/comparison.rs)

`wire_report` renders the axioms, definitions, named sequents and counts
from the replay tables. [Validation report specification](presentation/report.rs)
