//! Evaluation of term and type expressions, and the numbers of hypotheses.
use super::machine::*;
use super::wire::*;
use crate::trace::syntax::*;
use vstd::prelude::*;

verus! {

pub open spec fn bit_length(n: nat) -> nat
    decreases n
{
    if n == 0 { 0 } else { 1 + bit_length(n/2) }
}

/// The low bit gives the outermost digit constructor.
pub open spec fn numeral(s: State, n: nat, bits: nat, t: Tm) -> Out<Tm>
    decreases bits
{
    match s.digits {
        Some((zero,one,_)) => if bits == 0 { Some((s,t)) } else {
            and_then(numeral(s,n/2,(bits-1) as nat,t), |s: State, rest: Tm|
                apply(s, if n%2==0 { zero } else { one }, rest))
        },
        None => None,
    }
}

pub open spec fn term(s: State, fuel: nat) -> Out<Tm>
    decreases fuel
{
    if fuel == 0 { None } else {
        let f = (fuel-1) as nat;
        and_then(read(s,fuel), |s: State, x: Symbol| match x.op {
            b'%' => get(s,s.terms,x.number as int),
            b'~' => get(s,s.terms,s.terms.len()-x.number),
            b'$' => get(s,s.scope,s.scope.len()-1-x.number),
            b'@' => and_then(term(s,f), |s: State, a: Tm|
                and_then(term(s,f), |s: State, b: Tm| apply(s,a,b))),
            b'\\' => and_then(term(s,f), |s: State, v: Tm| and_then(term(s,f), |s: State, b: Tm|
                match v { Tm::Var(n,y) => Some((s,abs(n,y,b))), _ => None })),
            b'*' => and_then(term(s,f), |s: State, t: Tm| Some((State { terms: s.terms.push(t), ..s }, t))),
            b'X' => match s.digits {
                Some((_,_,z)) => numeral(s,x.number,bit_length(x.number),z), None => None,
            },
            b'Y' => and_then(term(s,f), |s: State, t: Tm| numeral(s,x.number,30,t)),
            b'?' => argument(s, |s: State| term(s,f)),
            _ => None,
        })
    }
}

pub open spec fn ty(s: State, fuel: nat) -> Out<Ty>
    decreases fuel
{
    if fuel == 0 { None } else {
        and_then(read(s,fuel), |s: State, x: Symbol| match x.op {
            b'&' => get(s,s.types,x.number as int),
            b'?' => argument(s, |s: State| ty(s,(fuel-1) as nat)),
            _ => None,
        })
    }
}

pub open spec fn hyp_number(s: State, fuel: nat) -> Out<nat>
    decreases fuel
{
    if fuel == 0 { None } else {
        and_then(read(s,fuel), |s: State, x: Symbol| match x.op {
            b'$' => Some((s,x.number)),
            b'?' => argument(s, |s: State| hyp_number(s,(fuel-1) as nat)),
            _ => None,
        })
    }
}

pub open spec fn pairs<A>(s: State, n: nat, read: spec_fn(State)->Out<A>) -> Out<Seq<(A,A)>>
    decreases n
{
    if n == 0 { Some((s,seq![])) } else {
        and_then(read(s), |s: State, x: A| and_then(read(s), |s: State, y: A|
            and_then(pairs(s,(n-1) as nat,read), |s: State, ps: Seq<(A,A)>| Some((s,seq![(x,y)]+ps)))))
    }
}

}
