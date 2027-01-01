# inspect: a HOL Light kernel with access to the whole proof

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

This crate implements a HOL Light kernel that lets the simplification passes of
`holtrace-opt` inspect proofs. It has the same types, terms, ten primitive
inference rules, axioms and definitions as HOL Light.

`fusion.ml` returns a theorem and forgets the inferences behind it. This kernel
keeps them all: for each theorem, a pass can look up the rule, the premises and
the statement. It can then derive the same theorem in fewer steps, with the same
inference rules.

A `Proof` is a list of inferences, and a theorem is a position in this list. Each
rule is a method of `Proof`. It checks its premises, appends the inference, and
returns the new theorem.

## Dropping an unused lemma

HOL Light proofs often prove a lemma `p`, assume it in the proof of `q`, and then
remove the assumption. This takes two inferences after the proofs of `p` and `q`:

```text
1  ..                      |- p          the lemma
2  ..                    p |- q          the proof that may assume it
3  DEDUCT_ANTISYM 1 2      |- p = q
4  EQ_MP 3 1               |- q
```

Sometimes the proof of `q` never used the lemma, so line 2 already says `|- q`.
Then the proof can use line 2 directly. Lines 3 and 4 can go, and so can the
proof of `p`, unless something else needs it. The passes check for this when they copy an `EQ_MP`. This is the
code from [`rebuild.rs`](../optimize/src/rebuild.rs), without its statistics; `eq` is
line 3, `th` is line 1, and `self.p` is the `Proof`:

```rust
if self.p.rule(eq) == Rule::Deduct {
    let (b, a) = (self.p.arg(eq, 1), self.p.sequent(th).1);
    if !self.p.hyps_contain(self.p.hyps_id(b), a) {
        return Ok(b);
    }
}
self.infer(Rule::EqMp, &[eq, th])
```

The code asks the kernel for three facts: the rule that proved line 3, its second
premise, which is line 2, and the hypotheses of line 2. If `p` is not among them,
line 2 takes the place of line 4. Otherwise, `infer` runs `EQ_MP` in the kernel
and appends the result to the new proof.

With `fusion.ml`, only the last fact is available. A theorem there has hypotheses
and a conclusion, but no link to the rule and premises that proved it.

[Rewrites](https://hol-light-family.github.io/holtrace-opt/rewrites.html) describes the larger simplifications.

## Modules

| Module | Content |
| --- | --- |
| `terms` | Names, types, terms and sets of hypotheses |
| `proof` | Inferences and the rules |
| `sets` | Sets of variables |
| `extract`, `join` | Copying parts of a proof without running their inferences again |
| `piece` | Checking a proof in pieces, on several threads |

The [`verify`](../verify/README.md) crate has its own kernel, which is proved
correct. The [integration tests](tests/kernel.rs) for this crate cover term
operations, refused inferences and definitions.
