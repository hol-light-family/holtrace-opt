# Source files of the HOL and HOLTrace specification

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

`holtrace-spec` defines the theorems of higher-order logic (HOL) and the valid
files of the two HOLTrace formats, and proves how they relate. This page lists
the files with the main definitions and theorems.

## Definitions

A format has a *syntax*, the bytes of a file, and a *semantics*, the theorems
that the file proves.

| Subject | File | Main definitions |
| --- | --- | --- |
| HOL | [hol.rs](hol.rs) | `proves`, `theory_of`, `legal` |
| HOLTrace 1, syntax | [v1/mod.rs](v1/mod.rs) | `instruction`, `decode` |
| HOLTrace 1, semantics | [trace/mod.rs](trace/mod.rs), [trace/rules.rs](trace/rules.rs) | `step`, `replay` |
| HOLTrace 1, valid files | [v1/mod.rs](v1/mod.rs) | `accepts_bytes` |
| HOLTrace-c, syntax | [compact/wire.rs](compact/wire.rs) | `parses` |
| HOLTrace-c, semantics | [compact/file.rs](compact/file.rs), [compact/eval.rs](compact/eval.rs) | `evaluate`, `dispatch` |
| HOLTrace-c, valid files | [compact/file.rs](compact/file.rs) | `accepts_bytes` |
| Meaning of a replayed trace in HOL | [trace/claims.rs](trace/claims.rs) | `justifies`, `st_claims` |
| Comparison of two HOLTrace 1 files | [trace/comparison.rs](trace/comparison.rs) | `compares` |
| Conversion between the formats | [conversion/lossless.rs](conversion/lossless.rs) | `converts` |
| Report of `holtrace-opt validate` | [presentation/report.rs](presentation/report.rs) | `wire_report` |

Both formats end in the same semantics: evaluation of a HOLTrace-c file gives
primitive records, and these use `step` from `trace/mod.rs`.

## Theorems

| Statement | File | Theorem |
| --- | --- | --- |
| A sequent is derivable in HOL if and only if a valid HOLTrace 1 file proves it | [v1/completeness.rs](v1/completeness.rs) | `v1_complete` |
| Valid HOLTrace 1 files prove only theorems of HOL | [v1/soundness.rs](v1/soundness.rs) | `v1_bytes_sound` |
| Valid HOLTrace-c files prove only theorems of HOL, and HOLTrace 1 lines prove the same | [conversion/file.rs](conversion/file.rs) | `compact_file_has_v1_proof` |
| A HOLTrace-c file proves the same as a given HOLTrace 1 file, if its names and numbers fit | [conversion/encode.rs](conversion/encode.rs) | `v1_has_full_compact_proof` |
| The bytes of a HOLTrace-c file determine its result | [compact/fuel.rs](compact/fuel.rs) | `unique` |

The first theorem fixes the axioms and definitions and requires names that a file
can contain. Most of its proof is about decoded lines and is in `trace/`:
[soundness.rs](trace/soundness.rs) for one direction, and
[completeness.rs](trace/completeness.rs) and
[derivations.rs](trace/derivations.rs) for the other.

## File names

Some names occur in several directories. They have the same role in each:

| Name | Role |
| --- | --- |
| `mod.rs` | The main definitions of the directory |
| `write.rs` | The bytes for given lines |
| `wire.rs` | Bytes of a file: the HOLTrace-c syntax in `compact/`, the proof that writing and reading agree in `conversion/`, and derivations with printable names in `trace/derivations/` |
| `file.rs` | Whole HOLTrace-c files: their evaluation in `compact/`, and their conversion to HOLTrace 1 in `conversion/` |
| `spelling.rs` | Names and numbers that a file can contain |
| `soundness.rs` | What is accepted is derivable: for lines in `trace/`, and for bytes in `v1/` |
| `completeness.rs` | What is derivable is accepted, in the same two steps |
| `comparison.rs` | Comparison of two files in `trace/`, and its result for converted files in `conversion/` |
| `*_facts.rs` | Lemmas about one file with definitions |

A directory next to a file of the same name, such as `presentation/` and
`presentation.rs`, contains the parts of that file.
