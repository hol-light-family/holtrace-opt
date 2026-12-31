//! The premise list, order, and instantiation used by a theorem as a rule.
use super::*;
use super::capture::{known,variables};
use crate::compact::goals::{Goal,has_abs};
use crate::kernel::{ops, rules::Eng};
use holtrace_spec::compact::goals::Goal as G;
use holtrace_spec::compact::{derived, lemma as model, machine};
use vstd::prelude::*;

verus! {

#[derive(Clone,Copy)]
pub(crate) struct Pending {pub(crate) index:usize,pub(crate) term:u32,pub(crate) hypothesis:bool}
impl Pending {
    pub(crate) open spec fn value(self,a:&Arena)->model::Pending {
        model::Pending{index:self.index as nat,term:a.mv@[self.term as int],hypothesis:self.hypothesis}
    }
}
pub(crate) open spec fn pending(a:&Arena,ps:Seq<Pending>)->Seq<model::Pending>{ps.map_values(|p:Pending|p.value(a))}
pub(crate) open spec fn valid_pending(a:&Arena,ps:Seq<Pending>)->bool{
    forall|i:int| 0<=i<ps.len() ==> (#[trigger] ps[i]).term<a.mv@.len()
}

pub(crate) fn parts(a:&Arena,c:u32,g:Goal)->(r:Option<(u32,u32)>)
    requires a.wf(),c<a.mv@.len(),g.valid(a)
    ensures match r {
        Some((p,t))=>p<a.mv@.len()&&t<a.mv@.len()&&
            model::parts(a.mv@[c as int],g.value(a))==Some((a.mv@[p as int],a.mv@[t as int])),
        None=>model::parts(a.mv@[c as int],g.value(a)) is None,
    }
{
    match g {Goal::Whole(t)=>Some((c,t)),Goal::Left(t)=>Some((a.dest_eq(c)?.0,t)),
        Goal::Right(t)=>Some((a.dest_eq(c)?.1,t)),_=>None}
}

pub(crate) fn hypotheses(a:&Arena,hs:&Vec<u32>)->(ps:Vec<Pending>)
    requires valid_ids(a,hs@)
    ensures ps.len()==hs.len(),valid_pending(a,ps@),pending(a,ps@)==model::premises(terms(a,hs@))
{
    let mut ps=Vec::new();
    for i in 0..hs.len()
        invariant valid_ids(a,hs@),valid_pending(a,ps@),ps.len()==i,
            forall|j:int| 0<=j<i ==> #[trigger] pending(a,ps@)[j]==model::premises(terms(a,hs@))[j]
    {
        let ghost prev=pending(a,ps@);
        let p=Pending{index:i,term:hs[i],hypothesis:true};
        ps.push(p);
        assert(p.value(a)==model::premises(terms(a,hs@))[i as int]);
        assert(pending(a,ps@) =~= prev.push(p.value(a)));
    }
    assert(pending(a,ps@) =~= model::premises(terms(a,hs@)));
    ps
}

pub(crate) fn implication(a:&Arena,head:Option<u32>,t:u32)->(r:Option<(u32,u32)>)
    requires a.wf(),t<a.mv@.len(),head matches Some(i) ==> i<a.mv@.len()
    ensures forall|s:machine::State| (match (head,s.mp){(Some(id),Some(m))=>a.mv@[id as int]==m.implies,
        (None,None)=>true,_=>false}) ==> #[trigger] derived::split_imp(s,a.mv@[t as int])==
        match r {Some((l,q))=>Some((s,(a.mv@[l as int],a.mv@[q as int]))),None=>None},
        r matches Some((l,q)) ==> l<a.mv@.len()&&q<a.mv@.len() &&
            forall|th:Theory| #[trigger] holtrace_spec::trace::refine::fine(th,a.mv@[t as int]) ==>
                holtrace_spec::trace::refine::fine(th,a.mv@[l as int]) && holtrace_spec::trace::refine::fine(th,a.mv@[q as int])
{
    let head=head?;
    let (f,b)=match a.node(t){TmNode::Comb(f,b)=>(f,b),_=>return None};
    let (op,l)=match a.node(f){TmNode::Comb(op,l)=>(op,l),_=>return None};
    proof {a.inj(head as int,op as int);}
    proof {
        assert forall|th:Theory| #[trigger] holtrace_spec::trace::refine::fine(th,a.mv@[t as int]) implies
            holtrace_spec::trace::refine::fine(th,a.mv@[l as int]) && holtrace_spec::trace::refine::fine(th,a.mv@[b as int]) by {
            super::apply::application_operands_typed(th,a.mv@[t as int]);
            super::apply::application_operands_typed(th,a.mv@[f as int]);
        }
    }
    if head==op {Some((l,b))}else{None}
}

pub(crate) fn strip(a:&Arena,head:Option<u32>,c:u32,ps:&mut Vec<Pending>,ants:u32,eq:bool,Ghost(s):Ghost<machine::State>)
    ->(r:Option<u32>)
    requires a.wf(),c<a.mv@.len(),valid_pending(a,old(ps)@),match (head,s.mp){
        (Some(id),Some(m))=>id<a.mv@.len() && a.mv@[id as int]==m.implies,(None,None)=>true,_=>false}
    ensures valid_pending(a,final(ps)@),match r {
        Some(id)=>id<a.mv@.len() && model::strip(s,a.mv@[c as int],pending(a,old(ps)@),ants as nat,eq)==
            Some((a.mv@[id as int],pending(a,final(ps)@))),
        None=>model::strip(s,a.mv@[c as int],pending(a,old(ps)@),ants as nat,eq) is None,
    },r is Some ==> final(ps).len()==old(ps).len()+ants+(if eq{1nat}else{0nat})
{
    let ghost start=model::strip(s,a.mv@[c as int],pending(a,ps@),ants as nat,eq);
    let mut remaining=ants; let mut current=c;
    while remaining>0
        invariant a.wf(),current<a.mv@.len(),valid_pending(a,ps@),ps.len()+remaining==old(ps).len()+ants,
            c<a.mv@.len(),start==model::strip(s,a.mv@[c as int],pending(a,old(ps)@),ants as nat,eq),
            match (head,s.mp){
            (Some(id),Some(m))=>id<a.mv@.len() && a.mv@[id as int]==m.implies,(None,None)=>true,_=>false},
            start==model::strip(s,a.mv@[current as int],pending(a,ps@),remaining as nat,eq)
        decreases remaining
    {
        let (l,r)=match implication(a,head,current) {
            Some(k)=>k,None=>{assert(derived::split_imp(s,a.mv@[current as int]) is None);return None;}
        };
        let p=Pending{index:ps.len(),term:l,hypothesis:false};
        let ghost before=pending(a,ps@);
        ps.push(p);assert(pending(a,ps@) =~= before.push(p.value(a)));
        current=r;remaining-=1;
    }
    if eq {
        let (l,r,_)=a.dest_eq(current)?;
        let p=Pending{index:ps.len(),term:l,hypothesis:false};
        let ghost before=pending(a,ps@);
        ps.push(p);assert(pending(a,ps@) =~= before.push(p.value(a)));Some(r)
    }else{Some(current)}
}

fn reversed(a:&Arena,vs:&Values,vars:&Vec<u32>,i:usize,ps:&mut Vec<(u32,u32)>)
    requires a.wf(),vs.valid(a),super::path::variables_only(a,vars@),i<=vars.len(),
        ops::ids_ok(old(ps)@,a.mv@.len() as int),ops::vars_ok(a.mv@,old(ps)@)
    ensures ops::ids_ok(final(ps)@,a.mv@.len() as int),ops::vars_ok(a.mv@,final(ps)@),
        ops::sv(a.mv@,final(ps)@)==ops::sv(a.mv@,old(ps)@)+model::pairs(terms(a,vars@).skip(i as int),vs.view(a))
            .map_values(|p:(Tm,Tm)|(p.1,p.0))
    decreases vars.len()-i
{
    if i==vars.len(){return;}
    let v=vars[i];let ghost old=ps@;
    if let Some(x)=vs.get(a,v) {
        proof {a.inj(v as int,x as int);}
        if x!=v{ps.push((x,v));assert(ops::sv(a.mv@,ps@) =~= ops::sv(a.mv@,old).push((a.mv@[x as int],a.mv@[v as int])));}
    }
    assert(terms(a,vars@).skip(i as int).skip(1) =~= terms(a,vars@).skip(i+1));
    let ghost rest=model::pairs(terms(a,vars@).skip(i+1),vs.view(a));
    let ghost tail=|p:(Tm,Tm)|(p.1,p.0);
    let ghost t=vs.view(a)[a.mv@[v as int]];
    assert((seq![(a.mv@[v as int],t)]+rest).map_values(tail)
        =~= seq![(t,a.mv@[v as int])]+rest.map_values(tail));
    reversed(a,vs,vars,i+1,ps);
    assert(ops::sv(a.mv@,ps@) =~= ops::sv(a.mv@,old)+model::pairs(terms(a,vars@).skip(i as int),vs.view(a)).map_values(tail));
}

fn replace(e:&mut Eng,t:u32,vs:&Values)->(r:Option<u32>)
    requires old(e).wf(),t<old(e).ar.mv@.len(),vs.valid(&old(e).ar)
    ensures final(e).wf(),final(e).ar.ext(&old(e).ar),r is None ==> final(e).exhausted(),
        r matches Some(i) ==> i<final(e).ar.mv@.len() &&
            final(e).ar.mv@[i as int]==model::replace(old(e).ar.mv@[t as int],vs.view(&old(e).ar))
{
    let a=&mut e.ar;
    let mut vars=Vec::new();let mut env=Vec::new();
    assert(terms(a,vars@) =~= Seq::<Tm>::empty());assert(terms(a,env@) =~= Seq::<Tm>::empty());
    variables(a,t,&mut env,&mut vars);
    let mut ps=Vec::new();reversed(a,vs,&vars,0,&mut ps);
    assert(terms(a,vars@).skip(0) =~= terms(a,vars@));
    assert(terms(a,vars@)==model::variables(nameless(a.mv@[t as int]),seq![]));
    let stamp=e.sm.fresh()?;
    let filter=Arena::filter_of(&ps);
    a.vsubst_rec(&mut e.sm,&mut e.fm,stamp,&ps,filter,t)
}


#[derive(Clone,Copy)]
enum Mode {Any,Whole,Form,Left,Right}

impl Mode {
    spec fn goal(self,t:Tm,vs:model::Values)->holtrace_spec::compact::goals::Goal {
        match self {Self::Any=>G::Any,Self::Whole=>G::Whole(model::replace(t,vs)),
            Self::Form=>G::Form(model::replace(t,vs)),Self::Left=>G::Left(model::replace(t,vs)),
            Self::Right=>G::Right(model::replace(t,vs))}
    }
}

fn wanted(a:&Arena,p:Pending,vs:&Values)->(r:(Mode,u32))
    requires a.wf(),p.term<a.mv@.len(),vs.valid(a)
    ensures r.1<a.mv@.len() && r.0.goal(a.mv@[r.1 as int],vs.view(a))==model::premise_goal(p.value(a),vs.view(a))
{
    let mut env=Vec::new();
    if known(a,p.term,&mut env,vs) {
        if p.hypothesis && has_abs(a,p.term){return(Mode::Form,p.term);}
        return(Mode::Whole,p.term);
    }
    if let Some((l,r,_))=a.dest_eq(p.term) {
        if known(a,l,&mut env,vs) && (!p.hypothesis||!has_abs(a,l)){return(Mode::Left,l);}
        if known(a,r,&mut env,vs) && (!p.hypothesis||!has_abs(a,r)){return(Mode::Right,r);}
    }
    (Mode::Any,p.term)
}

pub(crate) fn goal(e:&mut Eng,p:Pending,vs:&Values)->(r:Option<Goal>)
    requires old(e).wf(),p.term<old(e).ar.mv@.len(),vs.valid(&old(e).ar)
    ensures final(e).wf(),final(e).ar.ext(&old(e).ar),r is None ==> final(e).exhausted(),
        r matches Some(g) ==> g.valid(&final(e).ar) &&
            g.value(&final(e).ar)==model::premise_goal(p.value(&old(e).ar),vs.view(&old(e).ar))
{
    let (m,t)=wanted(&e.ar,p,vs);
    if matches!(m,Mode::Any){return Some(Goal::Any);}
    let id=replace(e,t,vs)?;
    Some(match m {Mode::Whole=>Goal::Whole(id),Mode::Form=>Goal::Form(id),Mode::Left=>Goal::Left(id),
        Mode::Right=>Goal::Right(id),Mode::Any=>Goal::Any})
}

pub(crate) fn next(a:&Arena,ps:&Vec<Pending>,vs:&Values)->(r:usize)
    requires a.wf(),valid_pending(a,ps@),vs.valid(a)
    ensures r==model::next_premise(pending(a,ps@),vs.view(a),0)
{
    let mut i=0;
    while i<ps.len()
        invariant a.wf(),i<=ps.len(),valid_pending(a,ps@),vs.valid(a),
            model::next_premise(pending(a,ps@),vs.view(a),0)==model::next_premise(pending(a,ps@),vs.view(a),i as nat)
        decreases ps.len()-i
    {
        let (mode,_)=wanted(a,ps[i],vs);
        if !matches!(mode,Mode::Any){return i;}
        i+=1;
    }
    0
}

}
