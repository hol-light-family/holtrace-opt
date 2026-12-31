//! Theorems as rules: matching a lemma with a goal, the order of its premises, and
//! the steps that instantiate it and remove the premises. `find` uses the rule
//! table instead of a given lemma.
use super::derived;
use super::eval::{Run, RunFrom};
use super::goals::*;
use super::machine::*;
use super::terms;
use super::wire::*;
use super::Proof;
use crate::trace::syntax::*;
use vstd::prelude::*;

pub mod net;

verus! {

pub type Values = Map<Tm,Tm>;

pub open spec fn with_hyps(op: u8) -> bool { matches!(op,b'i'|b'k'|b'{'|b'[') }
pub open spec fn with_equation(op: u8) -> bool { matches!(op,b'{'|b'}'|b'['|b']') }
pub open spec fn terms_first(op: u8) -> bool { matches!(op,b'k'|b'l'|b'['|b']') }

pub open spec fn variables(p: Term, seen: Seq<Tm>) -> Seq<Tm>
    decreases p
{
    match p {
        Term::Free(n,y) => { let v=Tm::Var(n,y); if seen.contains(v) { seen } else { seen.push(v) } },
        Term::App(f,x) => variables(*x,variables(*f,seen)),
        Term::Lam(_,b) => variables(*b,seen),
        _ => seen,
    }
}

pub open spec fn variables_of(ts: Seq<Tm>, seen: Seq<Tm>) -> Seq<Tm>
    decreases ts.len()
{
    if ts.len() == 0 { seen } else { variables_of(ts.skip(1),variables(nameless(ts[0]),seen)) }
}

pub open spec fn known(t: Term, vs: Values) -> bool
    decreases t
{
    match t {
        Term::Free(n,y) => vs.contains_key(Tm::Var(n,y)),
        Term::App(f,x) => known(*f,vs) && known(*x,vs),
        Term::Lam(_,b) => known(*b,vs),
        _ => true,
    }
}

pub struct Subject { pub term: Tm, pub form: bool }

// Match only the paths to the first occurrence of each undetermined
// variable. A term extracted from a nameless hypothesis must be a named
// term itself before INST can accept it.
pub open spec fn capture(p: Term, t: Subject, bound: Set<Tm>, vs: Values) -> Option<Values>
    decreases p
{
    if known(p,vs) { Some(vs) } else {
        match (p,t.term) {
            (Term::Free(n,y),u) => {
                if type_of(u)==y && (!t.form || (!has_abs(u) && forall|v:Tm| bound.contains(v) ==> !vfree_in(v,u))) {
                    Some(vs.insert(Tm::Var(n,y),u))
                } else { None }
            },
            (Term::App(f,x),Tm::Comb(g,y)) =>
                match capture(*f,Subject { term:*g, ..t },bound,vs) {
                    Some(w) => capture(*x,Subject { term:*y, ..t },bound,w), None => None,
                },
            (Term::Lam(_,p),Tm::Abs(n,y,q)) => capture(*p,Subject { term:*q, ..t },bound.insert(Tm::Var(n,y)),vs),
            _ => None,
        }
    }
}

pub struct Pending { pub index: nat, pub term: Tm, pub hypothesis: bool }

pub open spec fn premises(hs: Seq<Tm>) -> Seq<Pending> {
    Seq::new(hs.len(), |i:int| Pending { index:i as nat, term:hs[i], hypothesis:true })
}

pub open spec fn strip(s: State, c: Tm, ps: Seq<Pending>, ants: nat, eq: bool)
    -> Option<(Tm,Seq<Pending>)>
    decreases ants
{
    if ants > 0 {
        match derived::split_imp(s,c) {
            Some((_,(a,b))) => strip(s,b,ps.push(Pending { index:ps.len(),term:a,hypothesis:false }),(ants-1) as nat,eq),
            None => None,
        }
    } else if eq {
        if is_eq(c) { Some((eq_r(c),ps.push(Pending { index:ps.len(),term:eq_l(c),hypothesis:false }))) } else { None }
    } else { Some((c,ps)) }
}

pub open spec fn pairs(vars: Seq<Tm>, vs: Values) -> Seq<(Tm,Tm)>
    decreases vars.len()
{
    if vars.len() == 0 { seq![] } else {
        let v=vars[0];
        let tail=pairs(vars.skip(1),vs);
        if vs.contains_key(v) && vs[v] != v { seq![(v,vs[v])] + tail } else { tail }
    }
}

pub open spec fn replace(t: Tm, vs: Values) -> Tm {
    let ps=pairs(variables(nameless(t),seq![]),vs);
    vsubst(ps.map_values(|p:(Tm,Tm)| (p.1,p.0)),t)
}

pub open spec fn premise_goal(q: Pending, vs: Values) -> Goal {
    let t=q.term;
    if known(nameless(t),vs) {
        if q.hypothesis && has_abs(t) { Goal::Form(replace(t,vs)) } else { Goal::Whole(replace(t,vs)) }
    } else if is_eq(t) && known(nameless(eq_l(t)),vs) && (!q.hypothesis || !has_abs(eq_l(t))) {
        Goal::Left(replace(eq_l(t),vs))
    } else if is_eq(t) && known(nameless(eq_r(t)),vs) && (!q.hypothesis || !has_abs(eq_r(t))) {
        Goal::Right(replace(eq_r(t),vs))
    } else { Goal::Any }
}

pub open spec fn next_premise(ps: Seq<Pending>, vs: Values, i: nat) -> nat
    decreases ps.len()-i
{
    if i >= ps.len() { 0 }
    else if !(premise_goal(ps[i as int],vs) is Any) { i }
    else { next_premise(ps,vs,i+1) }
}

pub open spec fn explicit(s: State, vars: Seq<Tm>, vs: Values, fuel: nat) -> Out<Values>
    decreases vars.len()
{
    if vars.len() == 0 { Some((s,vs)) } else {
        let v=vars[0];
        if vs.contains_key(v) { explicit(s,vars.skip(1),vs,fuel) }
        else { and_then(terms::term(s,fuel), |s:State,t:Tm|
            if type_of(t)==type_of(v) { explicit(s,vars.skip(1),vs.insert(v,t),fuel) } else { None }) }
    }
}

pub open spec fn premise(s: State, g: Goal, hyp: bool, from: RunFrom, fuel: nat) -> Out<(Subject,Option<nat>)>
    decreases fuel
{
    if fuel == 0 { None } else {
        and_then(read(s,fuel), |s:State,x:Symbol| if x.op == b'?' {
            argument(s,|s:State| premise(s,g,hyp,from,(fuel-1) as nat))
        } else if x.op == b'u' && hyp {
            match g {
                Goal::Form(t) | Goal::Whole(t) => Some((s,(Subject { term:t, form:g is Form },None))),
                _ => and_then(terms::term(s,fuel),|s:State,t:Tm| Some((s,(Subject { term:t, form:false },None)))),
            }
        } else { and_then(from(s,x,g),|s:State,h:nat| Some((s,(Subject { term:concl(s,h), form:false },Some(h))))) })
    }
}

pub open spec fn read_premises(s: State, ps: Seq<Pending>, vs: Values, done: Map<nat,Option<nat>>,
    from: RunFrom, fuel: nat) -> Out<(Values, Map<nat,Option<nat>>)>
    decreases ps.len()
{
    if ps.len() == 0 { Some((s,(vs,done))) } else {
        let i=next_premise(ps,vs,0);
        if i >= ps.len() { None } else {
            let p=ps[i as int];
            and_then(premise(s,premise_goal(p,vs),p.hypothesis,from,fuel), |s:State,a:(Subject,Option<nat>)|
                match capture(nameless(p.term),a.0,Set::empty(),vs) {
                    Some(w) => read_premises(s,ps.remove(i as int),w,done.insert(p.index,a.1),from,fuel),
                    None => None,
                })
        }
    }
}

pub open spec fn open_antecedents(s: State, h: nat, n: nat) -> Out<nat>
    decreases n
{
    if n==0 { Some((s,h)) } else {
        and_then(derived::split_imp(s,concl(s,h)), |s:State,ab:(Tm,Tm)|
            and_then(derived::assume(s,ab.0), |s:State,a:nat| and_then(derived::mp(s,h,a), |s:State,k:nat|
                open_antecedents(s,k,(n-1) as nat))))
    }
}

pub open spec fn discharge(s: State, h: nat, proofs: Map<nat,Option<nat>>, i: nat, end: nat, eq: bool) -> Out<nat>
    decreases end-i
{
    if i >= end { Some((s,h)) } else if !proofs.contains_key(i) { None } else {
        match proofs[i] {
            None => discharge(s,h,proofs,i+1,end,eq),
            Some(a) if eq && i+1==end => infer(s,Proof::EqMp(h,a)),
            Some(a) => and_then(derived::cut(s,a,h), |s:State,h:nat| discharge(s,h,proofs,i+1,end,eq)),
        }
    }
}

pub open spec fn parts(c: Tm, g: Goal) -> Option<(Tm,Tm)> {
    match g {
        Goal::Left(t) if is_eq(c) => Some((eq_l(c),t)),
        Goal::Right(t) if is_eq(c) => Some((eq_r(c),t)),
        Goal::Whole(t) => Some((c,t)),
        _ => None,
    }
}

pub open spec fn entry(s: State, op: u8, count: nat, h: nat, c: Tm, g: Goal) -> State {
    let pattern = match g {
        Goal::Whole(_) if is_eq(c) => Some((Side::Left,eq_l(c))),
        Goal::Left(_) if is_eq(c) => Some((Side::Left,eq_l(c))),
        Goal::Right(_) if is_eq(c) => Some((Side::Right,eq_r(c))),
        Goal::Whole(_) => Some((Side::Statement,c)), _ => None,
    };
    match pattern {
        Some((side,pattern)) => State { rules:net::register(s.rules,Entry { op,count,lemma:h,side,pattern }), ..s },
        None => s,
    }
}

pub open spec fn use_lemma(s: State, op: u8, count: nat, h: nat, g: Goal, enter: bool,
    from: RunFrom, fuel: nat) -> Out<nat>
{
    let th=kernel(s).ths[h as int];
    let hs=if with_hyps(op) { th.hyps } else { seq![] };
    let eq=with_equation(op);
    let offset=hs.len() + (if eq { 1nat } else { 0nat });
    if count < offset || h >= kernel(s).ths.len() { None } else {
        let ants=(count-offset) as nat;
        match strip(s,th.c,premises(hs),ants,eq) {
            Some((c,ps)) => {
                let s=if enter { entry(s,op,count,h,c,g) } else { s };
                let vs=match parts(c,g) {
                    Some((p,t)) => capture(nameless(p),Subject { term:t,form:false },Set::empty(),Map::empty()),
                    None => Some(Map::empty()),
                };
                let vars=variables_of(th.hyps,variables(nameless(th.c),seq![]));
                match vs {
                    None => None, Some(vs) => {
                        let before=if terms_first(op) { explicit(s,vars,vs,fuel) } else { Some((s,vs)) };
                        and_then(before, |s:State,vs:Values|
                            and_then(read_premises(s,ps,vs,Map::empty(),from,fuel), |s:State,p:(Values,Map<nat,Option<nat>>)|
                                and_then(explicit(s,vars,p.0,fuel), |s:State,vs:Values|
                                    and_then(open_antecedents(s,h,ants), |s:State,h:nat|
                                        and_then(derived::inst(s,h,pairs(vars,vs)), |s:State,h:nat|
                                            discharge(s,h,p.1,0,count,eq))))))
                    }
                }
            },
            None => None,
        }
    }
}

pub open spec fn read_lemma(s: State, from: RunFrom, fuel: nat) -> Out<nat>
    decreases fuel
{
    if fuel==0 { None } else {
        and_then(read(s,fuel), |s:State,x:Symbol| if x.op == b'?' {
            argument(s,|s:State| read_lemma(s,from,(fuel-1) as nat))
        } else { from(s,x,Goal::Any) })
    }
}

pub open spec fn family(s: State, op: u8, count: nat, g: Goal, enter: bool,
    run: Run, from: RunFrom, fuel: nat) -> Out<nat>
{
    and_then(read_lemma(s,from,fuel), |s:State,h:nat| use_lemma(s,op,count,h,g,enter,from,fuel))
}

pub open spec fn find(s: State, g: Goal, run: Run, from: RunFrom, fuel: nat) -> Out<nat> {
    match key(exact(g)) {
        Some((side,t,_)) => match net::select(s.rules,side,t) {
            Some(e) => use_lemma(s,e.op,e.count,e.lemma,g,false,from,fuel),
            None => None,
        },
        None => None,
    }
}
}
