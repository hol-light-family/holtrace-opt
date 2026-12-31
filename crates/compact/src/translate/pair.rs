#![allow(unexpected_cfgs)]
#[cfg(all(feature = "verify", verus_keep_ghost_body))]
use holtrace_spec::compact::compression as spec;
#[cfg(feature = "verify")]
use vstd::prelude::*;

/// The parent symbol and the child symbol fused at its operand `at`.
#[cfg_attr(feature = "verify", verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct Pair {
    pub a: u32,
    pub at: u32,
    pub b: u32,
}

#[cfg_attr(feature = "verify", verus_verify)]
pub(super) enum Tree {
    Node(u32),
    Call(u32, Vec<Tree>),
    Argument,
}

#[cfg_attr(feature = "verify", verus_spec(r =>
    requires at < operands.len()
    ensures r@ == spec::splice(operands@, at as int, inner@)
))]
pub(super) fn fuse(mut operands: Vec<u32>, at: usize, mut inner: Vec<u32>) -> Vec<u32> {
    let mut after = operands.split_off(at + 1);
    operands.pop();
    operands.append(&mut inner);
    operands.append(&mut after);
    operands
}

#[cfg_attr(feature = "verify", verus_spec(r =>
    requires pair.at as int + arity as int <= operands.len()
    ensures ({
        let at = pair.at as int;
        let end = at + arity;
        r@.len() == operands@.len() - arity + 1
            && (r@[at] matches Tree::Call(label,children)
            && label == pair.b && children@ == operands@.subrange(at,end))
            && r@.take(at)==operands@.take(at) && r@.skip(at+1)==operands@.skip(end)
    })
))]
pub(super) fn unfuse(pair: Pair, mut operands: Vec<Tree>, arity: usize) -> Vec<Tree> {
    let at = pair.at as usize;
    let mut after = operands.split_off(at + arity);
    let inner = operands.split_off(at);
    operands.push(Tree::Call(pair.b, inner));
    operands.append(&mut after);
    operands
}

use crate::format::Symbol;

#[cfg(feature = "verify")]
verus! {
pub(super) open spec fn pattern(xs:Seq<Symbol>) -> spec::Pattern {
    xs.map_values(|x:Symbol|
        if x.op as u8 == b'?' {spec::Token::Operand} else {spec::Token::Emit(x.view())})
}
}

#[cfg_attr(feature = "verify", verus_spec(ensures
    pattern(final(body)@) == spec::explicit(pattern(old(body)@))
))]
pub(super) fn omit_last_arguments(body: &mut Vec<Symbol>) {
    while !body.is_empty() {
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        invariant([verus_proof_expr!(spec::explicit(pattern(body@)) == spec::explicit(pattern(old(body)@)))]);
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        decreases((body.len(),));

        if body[body.len() - 1].op.letter() != b'?' {
            #[cfg(feature = "verify")]
            proof! { assert(!(pattern(body@).last() is Operand)); }
            return;
        }
        #[cfg(feature = "verify")]
        proof! {
            assert(pattern(body@.drop_last())==pattern(body@).drop_last());
        }
        body.pop();
    }
    #[cfg(feature = "verify")]
    proof! { assert(pattern(body@).len()==0); }
}
