use super::apply::*;
use super::plan::implication;
use crate::compact::{derive,kernel::*,expression::conclusion};
use holtrace_spec::compact::{derived,lemma as model,machine};
use holtrace_spec::hol::*;
use holtrace_spec::trace::refine::*;
use vstd::prelude::*;

verus! {

pub(super) fn open(k:&mut Kernel,m:Option<Mp>,h:u32,n:u32)->(r:Option<u32>)
    requires old(k).wf(),h<old(k).tab.ths.len(),
        match m {Some(m)=>m.valid(&old(k).e.ar) && old(k).state().mp==Some(m.value(&old(k).e.ar)),None=>old(k).state().mp is None}
    ensures final(k).recording() == old(k).recording(),
        r is None ==> final(k).limited() || model::open_antecedents(old(k).state(),h as nat,n as nat) is None,
        final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        r matches Some(id) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && id<final(k).tab.ths.len() &&
            final(k).state()==(machine::State{history:final(k).state().history,..old(k).state()}) &&
            model::open_antecedents(old(k).state(),h as nat,n as nat)==Some((final(k).state(),id as nat))
    decreases n
{
    hide(derived::mp);hide(machine::infer);hide(machine::kernel);
    if n==0{return Some(h);}
    let m=m?;
    let c=conclusion(k,h);
    let (a,b)=implication(&k.e.ar,Some(m.implies),c)?;
    assert(derived::split_imp(old(k).state(),machine::concl(old(k).state(),h as nat))==
        Some((old(k).state(),(k.e.ar.mv@[a as int],k.e.ar.mv@[b as int]))));
    let row=k.save_term(a)?;
    let p=k.infer(Inference::Assume(row))?;
    assert(derived::assume(old(k).state(),old(k).e.ar.mv@[a as int])==Some((k.state(),p as nat)));
    let ghost a1=k.e.ar;
    let h=mp(k,m,h,p);
    proof{k.e.ar.ext_trans(&a1,&old(k).e.ar);}
    let h=h?;
    let ghost a2=k.e.ar;
    let r=open(k,Some(m),h,n-1);
    proof{k.e.ar.ext_trans(&a2,&old(k).e.ar);}
    r
}

pub(super) type Done = Vec<Option<Option<u32>>>;

pub(super) open spec fn proofs(xs:Seq<Option<Option<u32>>>)->Map<nat,Option<nat>> {
    Map::new(Seq::new(xs.len(),|i:int|i as nat).to_set().filter(|i:nat|xs[i as int] is Some),
        |i:nat|match xs[i as int]->Some_0 {Some(h)=>Some(h as nat),None=>None})
}

proof fn domain(n:nat,i:nat)
    ensures Seq::new(n,|j:int|j as nat).to_set().contains(i) == (i<n)
{
    let xs=Seq::new(n,|j:int|j as nat);xs.to_set_ensures();
    if i<n {assert(xs[i as int]==i);}
}
pub(super) fn done(count:usize)->(r:Done) ensures r.len()==count,proofs(r@)==Map::<nat,Option<nat>>::empty() {
    let mut v=Vec::new();
    for i in 0..count invariant v.len()==i,forall|j:int|0<=j<i ==> (#[trigger] v@[j]) is None {
        v.push(None);
    }
    assert(proofs(v@) =~= Map::<nat,Option<nat>>::empty());
    v
}

pub(super) fn record(v:&mut Done,i:usize,h:Option<u32>)
    requires i<old(v).len()
    ensures final(v).len()==old(v).len(),proofs(final(v)@)==proofs(old(v)@).insert(i as nat,match h {Some(h)=>Some(h as nat),None=>None})
{
    v.set(i,Some(h));
    proof { domain(v@.len(),i as nat); }
    assert(proofs(v@) =~= proofs(old(v)@).insert(i as nat,match h{Some(h)=>Some(h as nat),None=>None}));
}

pub(super) fn discharge(k:&mut Kernel,h:u32,ps:&Done,i:usize,eq:bool)->(r:Option<u32>)
    requires old(k).wf(),h<old(k).tab.ths.len(),i<=ps.len()
    ensures final(k).recording() == old(k).recording(),
        r is None ==> final(k).limited() || model::discharge(old(k).state(),h as nat,proofs(ps@),i as nat,ps.len() as nat,eq) is None,
        final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        r matches Some(id) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && id<final(k).tab.ths.len() &&
            final(k).state()==(machine::State{history:final(k).state().history,..old(k).state()}) &&
            model::discharge(old(k).state(),h as nat,proofs(ps@),i as nat,ps.len() as nat,eq)==Some((final(k).state(),id as nat))
    decreases ps.len()-i
{
    hide(derived::cut);hide(machine::kernel);hide(machine::infer);
    if i==ps.len(){return Some(h);}
    let a=ps[i]?;
    proof { domain(ps.len() as nat,i as nat); }
    assert(proofs(ps@).contains_key(i as nat));
    assert(proofs(ps@)[i as nat]==match a{Some(h)=>Some(h as nat),None=>None});
    let h=match a {
        Some(a) if eq && i+1==ps.len()=>return k.infer(Inference::EqMp(h,a)),
        Some(a)=>derive::cut(k,a,h)?,
        None=>h,
    };
    let ghost mid=k.e.ar;
    let r=discharge(k,h,ps,i+1,eq);
    proof{k.e.ar.ext_trans(&mid,&old(k).e.ar);}
    r
}

}
