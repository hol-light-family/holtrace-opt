//! The choice of a lemma from the rule table for a goal.
use super::*;
use vstd::prelude::*;

verus! {

/// A node of a pattern, read from left to right
pub enum Token { Var, Const(Name,Ty), Bound(nat), App, Lam }

/// The nodes of a pattern. Variables all look the same.
pub open spec fn path(p: Term) -> Seq<Token>
    decreases p
{
    match p {
        Term::Free(..) => seq![Token::Var],
        Term::Const(n,a) => seq![Token::Const(n,a)],
        Term::Bound(i) => seq![Token::Bound(i)],
        Term::App(f,x) => seq![Token::App] + path(*f) + path(*x),
        Term::Lam(_,b) => seq![Token::Lam] + path(*b),
    }
}

// A register instruction overwrites the rule at the same trie leaf, even
// when the replacement's types or repeated variables make a later lookup fail.
pub open spec fn register(es: Seq<Entry>, e: Entry) -> Seq<Entry> {
    es.filter(|p:Entry| p.side != e.side || path(nameless(p.pattern)) != path(nameless(e.pattern))).push(e)
}

/// The term t is an instance of the pattern p, with these values for its variables.
pub open spec fn fits(p: Tm, t: Tm, bound: Set<Tm>, vals: Map<Tm,Tm>) -> Option<Map<Tm,Tm>>
    decreases p
{
    match (p,t) {
        (Tm::Var(_,y),_) if !bound.contains(p) =>
            if y == type_of(t) && (!vals.contains_key(p) || vals[p] == t) { Some(vals.insert(p,t)) } else { None },
        (Tm::Comb(f,x),Tm::Comb(g,y)) => match fits(*f,*g,bound,vals) {
            Some(v) => fits(*x,*y,bound,v), None => None,
        },
        (Tm::Abs(n,a,b),Tm::Abs(m,z,c)) if n == m && a == z =>
            fits(*b,*c,bound.insert(Tm::Var(n,a)),vals),
        _ => if p == t { Some(vals) } else { None },
    }
}

// Two fitting patterns follow the same concrete token whenever neither
// branches on a variable. At their first differing branch, the concrete
// token is explored first.
pub open spec fn more_specific(p: Seq<Token>, q: Seq<Token>) -> bool
    decreases p.len()
{
    if p.len() == 0 || q.len() == 0 { false }
    else if p[0] == q[0] { more_specific(p.skip(1),q.skip(1)) }
    else { q[0] is Var && !(p[0] is Var) }
}

/// The most specific pattern that fits t
pub open spec fn select(es: Seq<Entry>, side: Side, t: Tm) -> Option<Entry>
    decreases es.len()
{
    if es.len() == 0 { None } else {
        let e = es.last();
        let previous = select(es.drop_last(),side,t);
        if e.side != side || fits(e.pattern,t,Set::empty(),Map::empty()) is None { previous }
        else {
            match previous {
                Some(p) if more_specific(path(nameless(p.pattern)),path(nameless(e.pattern))) => previous,
                _ => Some(e),
            }
        }
    }
}

}
