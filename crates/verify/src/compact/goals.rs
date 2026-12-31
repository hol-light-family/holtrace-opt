//! Goal-directed selection on interned ordinary kernel terms. A whole
//! conclusion uses the latest theorem with the same lookup key, even when
//! an older theorem with a different right side would satisfy the goal.
use super::history::{self, History};
use crate::kernel::arena::*;
use crate::kernel::rules::*;
use holtrace_spec::compact::goals as model;
use holtrace_spec::trace::syntax::*;
use holtrace_spec::trace::{derivations,refine};
use holtrace_spec::hol::Theory;
use vstd::prelude::*;

verus! {

#[derive(Clone,Copy)]
pub enum Goal { Any, Left(u32), Right(u32), Whole(u32), Form(u32) }
#[derive(Clone,Copy)]
pub(crate) enum Side { Left, Right, Statement }

impl Goal {
    pub open spec fn valid(self,a:&Arena)->bool {
        match self {Goal::Any=>true,Goal::Left(i)|Goal::Right(i)|Goal::Whole(i)|Goal::Form(i)=>i<a.mv@.len()}
    }
    pub open spec fn value(self,a:&Arena)->model::Goal {
        match self {
            Goal::Any=>model::Goal::Any,
            Goal::Left(i)=>model::Goal::Left(a.mv@[i as int]),Goal::Right(i)=>model::Goal::Right(a.mv@[i as int]),
            Goal::Whole(i)=>model::Goal::Whole(a.mv@[i as int]),Goal::Form(i)=>model::Goal::Form(a.mv@[i as int]),
        }
    }
    pub open spec fn fine(self,a:&Arena,theory:Theory)->bool {
        match self {
            Goal::Any=>true,
            Goal::Left(t)|Goal::Right(t)|Goal::Whole(t)|Goal::Form(t)=>refine::fine(theory,a.mv@[t as int]),
        }
    }
    pub fn exact(self,a:&Arena)->(r:Goal)
        ensures r.valid(a)==(self.valid(a)||self is Form), r.value(a)==model::exact(self.value(a))
    {match self {Goal::Form(_)=>Goal::Any,_=>self}}
}

impl Side {
    pub(crate) open spec fn value(self)->model::Side {
        match self {Side::Left=>model::Side::Left,Side::Right=>model::Side::Right,Side::Statement=>model::Side::Statement}
    }
}

pub(crate) fn has_abs(a:&Arena,t:u32)->(r:bool)
    requires a.wf(),t<a.mv@.len()
    ensures r==model::has_abs(a.mv@[t as int])
    decreases t
{
    match a.node(t) {
        TmNode::Abs(..)=>true,TmNode::Comb(f,x)=>has_abs(a,f)||has_abs(a,x),_=>false,
    }
}

pub fn hypothesis(a:&Arena,t:u32)->(g:Goal)
    requires a.wf(),t<a.mv@.len()
    ensures g.valid(a),g.value(a)==model::hypothesis(a.mv@[t as int])
{ if has_abs(a,t){Goal::Form(t)}else{Goal::Whole(t)} }

fn equal(a:&Arena,l:u32,r:u32,form:bool)->(out:bool)
    requires a.wf(),l<a.mv@.len(),r<a.mv@.len()
    ensures out==if form{nameless(a.mv@[l as int])==nameless(a.mv@[r as int])}
        else{a.mv@[l as int]==a.mv@[r as int]}
{
    if form {
        let same=a.alpha_ord(l,r)==0;
        proof {
            if same {refine::aconv_same(a.mv@[l as int],a.mv@[r as int]);}
            if nameless(a.mv@[l as int])==nameless(a.mv@[r as int]) {derivations::alpha_same(a.mv@[l as int],a.mv@[r as int]);}
        }
        same
    } else {proof {a.inj(l as int,r as int);} l==r}
}

pub fn agrees(a:&Arena,g:Goal,c:u32)->(out:bool)
    requires a.wf(),g.valid(a),c<a.mv@.len()
    ensures out==model::agrees(g.value(a),a.mv@[c as int])
{
    match g {
        Goal::Any=>true,
        Goal::Left(t)=>match a.dest_eq(c){Some((l,_,_))=>equal(a,l,t,false),None=>false},
        Goal::Right(t)=>match a.dest_eq(c){Some((_,r,_))=>equal(a,r,t,false),None=>false},
        Goal::Whole(t)=>equal(a,c,t,false),Goal::Form(t)=>equal(a,c,t,true)
    }
}

pub(crate) fn key(a:&Arena,g:Goal)->(out:Option<(Side,u32,bool)>)
    requires a.wf(),g.valid(a)
    ensures match out {
        Some((s,k,form))=>k<a.mv@.len() && model::key(g.value(a))==Some((s.value(),a.mv@[k as int],form)),
        None=>model::key(g.value(a)) is None,
    }
{
    match g {
        Goal::Any=>None,
        Goal::Left(t)=>Some((Side::Left,t,false)),Goal::Right(t)=>Some((Side::Right,t,false)),
        Goal::Whole(t)|Goal::Form(t)=>{
            let form=matches!(g,Goal::Form(_));
            match a.dest_eq(t){Some((l,_,_))=>Some((Side::Left,l,form)),None=>Some((Side::Statement,t,form))}
        }
    }
}

fn matches_key(a:&Arena,c:u32,s:Side,t:u32,form:bool)->(out:bool)
    requires a.wf(),c<a.mv@.len(),t<a.mv@.len()
    ensures out==model::matches_key(a.mv@[c as int],s.value(),a.mv@[t as int],form)
{
    let candidate=match (s,a.dest_eq(c)) {
        (Side::Left,Some((l,_,_)))=>l,(Side::Right,Some((_,r,_)))=>r,
        (Side::Statement,None)=>c,_=>return false,
    };
    equal(a,candidate,t,form)
}

pub open spec fn statements(a:&Arena,ths:&Vec<XThm>)->Seq<Thm> {
    ths@.map_values(|h:XThm| h.v(a))
}
pub open spec fn valid_thms(a:&Arena,ths:&Vec<XThm>)->bool {
    forall|i:int| 0<=i<ths.len() ==> (#[trigger] ths@[i]).ok(a)
}
pub(crate) open spec fn indices(ids:&History)->Seq<nat> { ids.theorems() }

fn candidate(a:&Arena,ths:&Vec<XThm>,ids:&History,g:Goal)->(out:Option<u32>)
    requires a.wf(),g.valid(a), valid_thms(a,ths)
    ensures model::candidate(statements(a,ths),indices(ids),g.value(a))
                ==match out{Some(i)=>Some(i as nat),None=>None},out matches Some(i) ==> i<ths.len()
{
    let ghost xs=indices(ids);
    let ghost hs=statements(a,ths);
    let ghost wanted=model::candidate(hs,xs,g.value(a));
    let lookup=key(a,g);
    let mut len=ids.len();
    assert(xs.take(len as int) =~= xs);
    while len>0
        invariant len<=ids.entries().len(), a.wf(),valid_thms(a,ths),g.valid(a),xs==indices(ids),hs==statements(a,ths),
            wanted==model::candidate(hs,xs.take(len as int),g.value(a)), wanted==model::candidate(hs,xs,g.value(a)),
            match lookup {Some((s,k,form))=>k<a.mv@.len() && model::key(g.value(a))==Some((s.value(),a.mv@[k as int],form)),
                None=>model::key(g.value(a)) is None}
        decreases len
    {
        len-=1;
        let i=ids.at(len);
        assert(xs.take(len+1).drop_last() =~= xs.take(len as int));
        if (i as usize)<ths.len() {
            if let Some((s,k,form))=lookup {
                let c=ths[i as usize].c;
                assert(ths@[i as int].ok(a));
                assert(hs[i as int]==ths@[i as int].v(a));
                assert(xs.take(len+1).last()==i as nat);
                if matches_key(a,c,s,k,form) {
                    assert(model::candidate(hs,xs.take(len+1),g.value(a)) == if model::agrees(g.value(a),hs[i as int].c){Some(i as nat)}else{None});
                    return if agrees(a,g,c){Some(i)}else{None};
                }
            }
        }
    }
    None
}

fn exact_candidate(a: &Arena, ths: &Vec<XThm>, ids: &History, g: Goal, s: Side, t: u32)
    -> (out: Option<u32>)
    requires a.wf(), g.valid(a), valid_thms(a,ths), t < a.mv@.len(),
        model::key(g.value(a)) == Some((s.value(),a.mv@[t as int],false)),
        ids.represents(a,statements(a,ths),indices(ids))
    ensures model::candidate(statements(a,ths),indices(ids),g.value(a))
        == match out { Some(h) => Some(h as nat), None => None },
        out matches Some(h) ==> h < ths.len()
{
    let ghost hs = statements(a,ths);
    let key = history::code(s,t);
    proof {
        reveal(Arena::wf_tms);
        assert(history::proof::distinct(a.mv@));
        history::proof::candidate(ids.entries(),a.mv@,hs,g.value(a),s.value(),t);
    }
    let h = ids.latest(key)?;
    proof {
        let rows = ids.entries();
        let pick = |e:history::Entry| e.keys.contains(key);
        let filtered = rows.filter(pick);
        let e = filtered.last();
        assert(history::matching(rows,key).last() == e.theorem);
        assert(filtered.contains(e));
        rows.lemma_filter_contains_rev(pick,e);
        let i = choose|i:int| 0<=i<rows.len() && rows[i]==e;
        assert(e.theorem < hs.len());
    }
    assert(h < ths.len());
    let c = ths[h as usize].c;
    assert(ths@[h as int].ok(a) && hs[h as int].c == a.mv@[c as int]);
    if agrees(a,g,c) { Some(h) } else { None }
}

pub(crate) fn recall(a:&Arena,ths:&Vec<XThm>,recent:&History,numbered:&History,g:Goal)->(out:Option<u32>)
    requires a.wf(),g.valid(a),valid_thms(a,ths),
        recent.represents(a,statements(a,ths),indices(recent)),
        numbered.represents(a,statements(a,ths),indices(numbered))
    ensures model::recall(statements(a,ths),indices(recent),indices(numbered),g.value(a))
        ==match out{Some(i)=>Some(i as nat),None=>None},out matches Some(i) ==> i<ths.len()
{
    match key(a,g) {
        Some((s,t,false)) => match exact_candidate(a,ths,recent,g,s,t) {
            Some(h) => Some(h),
            None => exact_candidate(a,ths,numbered,g,s,t),
        },
        _ => match candidate(a,ths,recent,g) {
            Some(h) => Some(h),
            None => candidate(a,ths,numbered,g),
        },
    }
}

}
