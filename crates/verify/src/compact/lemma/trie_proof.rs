//! Relate trie selection to the abstract list of registered rules.
use super::path::{self,Token};
use holtrace_spec::compact::{goals::Side, lemma::net, machine::Entry};
use holtrace_spec::hol::{self,Term};
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;
verus! {
/// A free pattern variable consumes one complete target subtree.
pub(crate) open spec fn compatible(pattern: Term, target: Term) -> bool
    decreases pattern
{
    match pattern {
        Term::Free(..) => true,
        Term::App(f,x) => target matches Term::App(g,y) && compatible(*f,*g) && compatible(*x,*y),
        Term::Lam(_,b) => target matches Term::Lam(_,c) && compatible(*b,*c),
        _ => pattern == target,
    }
}

proof fn reflexive(t: Term)
    ensures compatible(t,t)
    decreases t
{
    match t {
        Term::App(f,x) => { reflexive(*f); reflexive(*x); }
        Term::Lam(_,b) => { reflexive(*b); }
        _ => {}
    }
}

pub(crate) open spec fn variables(env: Seq<Tm>) -> bool {
    forall|i:int| 0<=i<env.len() ==> (#[trigger] env[i]) is Var
}

proof fn free_slot(env: Seq<Tm>, v: Tm, d: nat)
    requires v is Var, variables(env), !env.contains(v)
    ensures path::under(env,nameless(v),d) == nameless(v)
    decreases env.len()
{
    if env.len()>0 {
        let smaller=env.drop_last();
        let last=env.last();
        assert(last==env[env.len()-1]);
        assert(last!=v);
        assert(variables(smaller)) by {
            assert forall|i:int| 0<=i<smaller.len() implies (#[trigger] smaller[i]) is Var by {
                assert(smaller[i]==env[i]);
            }
        }
        if smaller.contains(v) {
            let i=choose|i:int| 0<=i<smaller.len() && smaller[i]==v;
            assert(env[i]==v);
            assert(false);
        }
        assert(hol::bind(nameless(v),d,last->Var_0,last->Var_1)==nameless(v));
        free_slot(smaller,v,d+1);
    }
}

/// Structural lookup retains every pattern that passes the named matcher.
pub(crate) proof fn fitting_path(p: Tm, t: Tm, env: Seq<Tm>, values: Map<Tm,Tm>)
    requires variables(env), net::fits(p,t,env.to_set(),values) is Some
    ensures compatible(path::under(env,nameless(p),0),path::under(env,nameless(t),0))
    decreases p
{
    env.to_set_ensures();
    if p is Var && !env.to_set().contains(p) {
        free_slot(env,p,0);
        return;
    }
    match (p,t) {
        (Tm::Comb(f,x),Tm::Comb(g,y)) => {
            let next=net::fits(*f,*g,env.to_set(),values);
            assert(next is Some);
            fitting_path(*f,*g,env,values);
            fitting_path(*x,*y,env,next->Some_0);
            path::under_comb(env,nameless(*f),nameless(*x),0);
            path::under_comb(env,nameless(*g),nameless(*y),0);
        }
        (Tm::Abs(n,a,b),Tm::Abs(m,z,c)) if n==m && a==z => {
            let var=Tm::Var(n,a);
            let extended=env.push(var);
            assert(variables(extended)) by {
                assert forall|i:int| 0<=i<extended.len() implies (#[trigger] extended[i]) is Var by {
                    if i<env.len() { assert(extended[i]==env[i]); }
                }
            }
            Seq::lemma_push_to_set_commute(env,var);
            fitting_path(*b,*c,extended,values);
            assert(extended.drop_last() =~= env);
            let b0=hol::bind(nameless(*b),0,n,a);
            let c0=hol::bind(nameless(*c),0,m,z);
            path::under_lam(env,a,b0,0);
            path::under_lam(env,z,c0,0);
            assert(path::under(extended,nameless(*b),0)==path::under(env,b0,1));
            assert(path::under(extended,nameless(*c),0)==path::under(env,c0,1));
        }
        _ => {
            assert(p==t);
            reflexive(path::under(env,nameless(p),0));
        }
    }
}


pub(crate) open spec fn token(t: Term) -> net::Token {
    match t {
        Term::Free(..) => net::Token::Var,
        Term::Bound(i) => net::Token::Bound(i),
        Term::Const(n,a) => net::Token::Const(n,a),
        Term::App(..) => net::Token::App,
        Term::Lam(..) => net::Token::Lam,
    }
}

pub(crate) open spec fn pending_after(t: Term, rest: Seq<Term>, consumed: net::Token) -> Seq<Term> {
    if consumed is Var {
        rest
    } else {
        match t {
            Term::App(f,x) => seq![*f,*x] + rest,
            Term::Lam(_,b) => seq![*b] + rest,
            _ => rest,
        }
    }
}

pub(crate) open spec fn matches_path(pattern: Seq<net::Token>, pending: Seq<Term>) -> bool
    decreases pattern.len()
{
    if pattern.len()==0 {
        pending.len()==0
    } else if pending.len()==0 {
        false
    } else {
        let next=pattern[0];
        let term=pending[0];
        (next is Var || next==token(term))
            && matches_path(pattern.skip(1),pending_after(term,pending.skip(1),next))
    }
}

proof fn consumes(p: Term, t: Term, suffix: Seq<net::Token>, rest: Seq<Term>)
    requires compatible(p,t)
    ensures
        matches_path(net::path(p) + suffix, seq![t] + rest) == matches_path(suffix,rest)
    decreases p
{
    assert((seq![t]+rest).skip(1) =~= rest);
    match (p,t) {
        (Term::App(f,x),Term::App(g,y)) => {
            let tail=net::path(*x)+suffix;
            assert(net::path(p)+suffix =~= seq![net::Token::App] + (net::path(*f)+tail));
            assert(((net::path(p)+suffix).skip(1)) =~= net::path(*f)+tail);
            assert(seq![*g,*y]+rest =~= seq![*g]+(seq![*y]+rest));
            consumes(*f,*g,tail,seq![*y]+rest);
            consumes(*x,*y,suffix,rest);
        }
        (Term::Lam(_,b),Term::Lam(_,c)) => {
            assert(net::path(p)+suffix =~= seq![net::Token::Lam]+(net::path(*b)+suffix));
            assert((net::path(p)+suffix).skip(1) =~= net::path(*b)+suffix);
            consumes(*b,*c,suffix,rest);
        }
        _ => {
            assert(!(p is App || p is Lam));
            assert(p is Free || p==t);
            assert(net::path(p) =~= seq![token(p)]);
            assert((net::path(p)+suffix).skip(1) =~= suffix);
        }
    }
}

pub(crate) proof fn fitting_pattern_is_a_matching_path(p: Tm, t: Tm)
    requires net::fits(p,t,Set::empty(),Map::empty()) is Some
    ensures matches_path(net::path(nameless(p)),seq![nameless(t)])
{
    let env=Seq::<Tm>::empty();
    assert(env.to_set() =~= Set::<Tm>::empty());
    fitting_path(p,t,env,Map::empty());
    consumes(nameless(p),nameless(t),Seq::empty(),Seq::empty());
    assert(net::path(nameless(p))+Seq::empty() =~= net::path(nameless(p)));
    assert(seq![nameless(t)]+Seq::empty() =~= seq![nameless(t)]);
}

/// Distinct paths compatible with the same pending terms have a strict
/// order. Choosing a concrete token before a wildcard gives that order.
pub(crate) proof fn matching_path_order(p: Seq<net::Token>, q: Seq<net::Token>, pending: Seq<Term>)
    requires p!=q, matches_path(p,pending), matches_path(q,pending)
    ensures net::more_specific(p,q) != net::more_specific(q,p)
    decreases p.len()
{
    if p.len()==0 || q.len()==0 {
        assert(pending.len()==0);
        assert(p.len()==0 && q.len()==0);
        assert(p =~= q);
        return;
    }
    assert(pending.len()>0);
    let (x,y)=(p[0],q[0]);
    if x==y {
        assert(p =~= seq![x]+p.skip(1));
        assert(q =~= seq![y]+q.skip(1));
        matching_path_order(p.skip(1),q.skip(1),pending_after(pending[0],pending.skip(1),x));
    } else {
        assert((x is Var) != (y is Var));
    }
}


proof fn specificity_transitive(p: Seq<net::Token>, q: Seq<net::Token>, r: Seq<net::Token>)
    requires net::more_specific(p,q), net::more_specific(q,r)
    ensures net::more_specific(p,r)
    decreases p.len()
{
    if p[0]==q[0] && q[0]==r[0] {
        specificity_transitive(p.skip(1),q.skip(1),r.skip(1));
    } else if p[0]!=q[0] {
        assert(q[0] is Var);
        assert(q[0]==r[0]);
    } else {
        assert(p[0]==q[0] && !(p[0] is Var) && r[0] is Var);
    }
}

pub(crate) open spec fn pattern(e: Entry) -> Seq<net::Token> {
    net::path(nameless(e.pattern))
}

pub(crate) open spec fn applies(e: Entry, side: Side, t: Tm) -> bool {
    e.side==side && net::fits(e.pattern,t,Set::empty(),Map::empty()) is Some
}

pub(crate) proof fn select_is_most_specific(es: Seq<Entry>, side: Side, t: Tm)
    ensures match net::select(es,side,t) {
        Some(best) => {
            &&& es.contains(best)
            &&& applies(best,side,t)
            &&& forall|i: int| 0<=i<es.len() && applies(#[trigger] es[i],side,t) ==>
                pattern(es[i])==pattern(best) || net::more_specific(pattern(best),pattern(es[i]))
        }
        None => forall|i:int| 0<=i<es.len() ==> !applies(#[trigger] es[i],side,t),
    }
    decreases es.len()
{
    if es.len()>0 {
        let prefix=es.drop_last();
        let last=es.last();
        let old=net::select(prefix,side,t);
        let best=net::select(es,side,t);
        select_is_most_specific(prefix,side,t);
        assert(es =~= prefix.push(last));
        if applies(last,side,t) {
            assert(best is Some);
            if let Some(b)=old {
                fitting_pattern_is_a_matching_path(last.pattern,t);
                fitting_pattern_is_a_matching_path(b.pattern,t);
                if pattern(last)!=pattern(b) {
                    matching_path_order(pattern(last),pattern(b),seq![nameless(t)]);
                }
                let chosen=best->Some_0;
                assert forall|i:int| 0<=i<es.len() && applies(#[trigger] es[i],side,t) implies
                    pattern(es[i])==pattern(chosen) || net::more_specific(pattern(chosen),pattern(es[i])) by {
                    if i<prefix.len() {
                        assert(es[i]==prefix[i]);
                        if chosen!=b && pattern(last)!=pattern(b) && pattern(b)!=pattern(prefix[i]) {
                            specificity_transitive(pattern(last),pattern(b),pattern(prefix[i]));
                        }
                    } else {
                        assert(es[i]==last);
                    }
                }
            } else {
                assert forall|i:int| 0<=i<prefix.len() implies !applies(#[trigger] es[i],side,t) by {
                    assert(es[i]==prefix[i]);
                }
            }
        } else {
            assert forall|i:int| 0<=i<es.len() && applies(#[trigger] es[i],side,t) implies
                i<prefix.len() && es[i]==prefix[i] by {
                if i==prefix.len() { assert(es[i]==last); }
            }
        }
    }
}


pub(crate) open spec fn different_keys(a: Entry, b: Entry) -> bool {
    a.side != b.side || pattern(a) != pattern(b)
}

pub(crate) open spec fn unique_keys(entries: Seq<Entry>) -> bool {
    forall|i:int,j:int| 0<=i<j<entries.len() ==>
        different_keys(#[trigger] entries[i], #[trigger] entries[j])
}

proof fn filter_indices<T>(xs: Seq<T>, keep: spec_fn(T)->bool, i: int, j: int)
    requires 0<=i<j<xs.filter(keep).len()
    ensures exists|u:int,v:int| 0<=u<v<xs.len()
        && xs[u]==xs.filter(keep)[i] && xs[v]==xs.filter(keep)[j]
    decreases xs.len()
{
    reveal(Seq::filter);
    let smaller=xs.drop_last();
    let filtered=smaller.filter(keep);
    if j<filtered.len() {
        filter_indices(smaller,keep,i,j);
        let (u,v)=choose|u:int,v:int| 0<=u<v<smaller.len()
            && smaller[u]==filtered[i] && smaller[v]==filtered[j];
        assert(xs[u]==xs.filter(keep)[i] && xs[v]==xs.filter(keep)[j]);
    } else {
        assert(j==filtered.len());
        let a=filtered[i];
        assert(filtered.contains(a));
        smaller.lemma_filter_contains_rev(keep,a);
        let u=choose|u:int| 0<=u<smaller.len() && smaller[u]==a;
        assert(xs[u]==xs.filter(keep)[i] && xs[xs.len()-1]==xs.filter(keep)[j]);
    }
}

pub(crate) proof fn register_keeps_unique_keys(entries: Seq<Entry>, entered: Entry)
    requires unique_keys(entries)
    ensures unique_keys(net::register(entries,entered))
{
    let keep = |e:Entry| e.side != entered.side || net::path(nameless(e.pattern)) != net::path(nameless(entered.pattern));
    let others=entries.filter(keep);
    let updated=net::register(entries,entered);
    assert(updated==others.push(entered));
    assert forall|i:int,j:int| 0<=i<j<updated.len() implies
        different_keys(#[trigger] updated[i], #[trigger] updated[j]) by {
        let a=updated[i];
        let b=updated[j];
        assert(a==others[i]);
        assert(others.contains(a));
        entries.lemma_filter_contains_rev(keep,a);
        if j<others.len() {
            assert(b==others[j]);
            assert(others.contains(b));
            entries.lemma_filter_contains_rev(keep,b);
            filter_indices(entries,keep,i,j);
            let (u,v)=choose|u:int,v:int| 0<=u<v<entries.len() && entries[u]==a && entries[v]==b;
        } else {
            assert(b==entered);
        }
    }
}

pub(crate) proof fn greatest_fitting_key_is_selected(es: Seq<Entry>, side: Side, t: Tm, e: Entry)
    requires unique_keys(es), es.contains(e), applies(e,side,t),
        forall|i:int| 0<=i<es.len() && applies(#[trigger] es[i],side,t) ==>
            pattern(es[i])==pattern(e) || net::more_specific(pattern(e),pattern(es[i]))
    ensures net::select(es,side,t)==Some(e)
{
    select_is_most_specific(es,side,t);
    let i=choose|i:int| 0<=i<es.len() && es[i]==e;
    assert(applies(es[i],side,t));
    let other=net::select(es,side,t)->Some_0;
    let j=choose|j:int| 0<=j<es.len() && es[j]==other;
    assert(applies(es[j],side,t));
    if pattern(e)!=pattern(other) {
        fitting_pattern_is_a_matching_path(e.pattern,t);
        fitting_pattern_is_a_matching_path(other.pattern,t);
        matching_path_order(pattern(e),pattern(other),seq![nameless(t)]);
        assert(false);
    }
    if i<j {
        assert(different_keys(es[i],es[j]));
    } else if j<i {
        assert(different_keys(es[j],es[i]));
    }
    assert(i==j);
}


}
