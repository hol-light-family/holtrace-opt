# Specifications of HOL and HOLTrace

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

This crate specifies higher-order logic (HOL) and the HOLTrace file formats
and their semantics in the specification language of Verus. It relates the
sequents established by trace replay to derivability in HOL. Executable
implementations can be verified against these abstract definitions.
[Source definitions and proofs](src/README.md)

## Sequents and inference in HOL Light

The HOL development mirrors Harrison’s treatment of sequents `Γ ⊢ p`,
whose assumptions in `Γ` and conclusion `p` are terms of boolean type. [Harrison, *HOL Light: an overview*, §2](https://www.cl.cam.ac.uk/~jrh13/papers/hollight.pdf)

`hol.rs` defines types, terms and declarations for axioms, constant
definitions and type definitions. For each theory, `proves` is the least
relation on sequents containing its axioms as `⊢ p` and closed under the
ten primitive rules of inference. [HOL specification](src/hol.rs)

## HOLTrace

A trace records declarations and inferences and can name a derived sequent.
The file specifications define decoding and replay for HOLTrace 1, with and
without claims, and for HOLTrace-c. Ordinary acceptance requires at least
one named theorem. Compact replay and the conversion relations also cover
files with no named theorem. [HOLTrace 1](src/v1/mod.rs) · [HOLTrace-c](src/compact/file.rs)

For either HOLTrace 1 dialect, a sequent is derivable from fixed legal
declarations if and only if an accepted file lists those declarations and
names the sequent. The declarations, sequent and requested name must satisfy
the format’s spelling rules. [Ordinary soundness and completeness](src/v1/completeness.rs)

## Conversions between the formats

Every valid HOLTrace-c file expands to ordinary instructions with the same
axioms, definitions and named sequents. Writing those instructions as bytes
requires them to fit the chosen ordinary dialect. [Abstract expansion](src/conversion/file.rs)

Compaction preserves the declarations and exact named sequents, including
bound-variable names and hypothesis order. Writing compact bytes requires
the names and numbers to fit their fields.
[Abstract encoding](src/conversion/encode.rs) · [Lossless conversion](src/conversion/lossless.rs)
