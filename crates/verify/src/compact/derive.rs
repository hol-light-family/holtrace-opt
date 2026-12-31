use super::kernel::*;
use super::expression::conclusion;
use crate::kernel::arena::*;
use holtrace_spec::compact::{derived, machine};
use holtrace_spec::hol::*;
use holtrace_spec::trace::{hol_facts::*,refine::*,sound::*,syntax::*};
use vstd::prelude::*;

verus! {

pub(crate) fn cut(k:&mut Kernel,a:u32,b:u32)->(ret:Option<u32>)
    requires old(k).wf()
    ensures final(k).recording() == old(k).recording(),
        final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        ret is None ==> final(k).limited() || derived::cut(old(k).state(),a as nat,b as nat) is None,
        ret matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && h<final(k).tab.ths.len() &&
            final(k).state()==(machine::State{history:final(k).state().history,..old(k).state()}) &&
            derived::cut(old(k).state(),a as nat,b as nat)==Some((final(k).state(),h as nat))
{
    let e=k.infer(Inference::Deduct(a,b))?;
    let ghost mid=k.e.ar;
    let r=k.infer(Inference::EqMp(e,a));
    proof {k.e.ar.ext_trans(&mid,&old(k).e.ar);}
    r
}

fn refl(k:&mut Kernel,t:u32)->(r:Option<u32>)
    requires old(k).wf(),t<old(k).e.ar.mv@.len(),fine(theory_of(old(k).tab.decls@),old(k).e.ar.mv@[t as int])
    ensures final(k).recording() == old(k).recording(),
        final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        r is None ==> final(k).limited() || derived::refl(old(k).state(),old(k).e.ar.mv@[t as int]) is None,
        r matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && h<final(k).tab.ths.len() &&
            final(k).state()==(machine::State{history:final(k).state().history,..old(k).state()}) &&
            derived::refl(old(k).state(),old(k).e.ar.mv@[t as int])==Some((final(k).state(),h as nat))
{
    let s=k.save_term(t)?;
    k.infer(Inference::Refl(s))
}

pub(crate) fn conv(k:&mut Kernel,c:u32,h:u32,d:u32)->(r:Option<u32>)
    requires old(k).wf()
    ensures final(k).recording() == old(k).recording(),
        final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        r is None && h < old(k).tab.ths.len() ==> final(k).limited() || derived::conv(old(k).state(),c as nat,h as nat,d as nat) is None,
        r matches Some(p) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && p<final(k).tab.ths.len() &&
            final(k).state()==(machine::State{history:final(k).state().history,..old(k).state()}) &&
            derived::conv(old(k).state(),c as nat,h as nat,d as nat)==Some((final(k).state(),p as nat))
{
    hide(machine::infer);hide(machine::kernel);hide(machine::records);hide(derived::refl);
    if h as usize>=k.tab.ths.len(){return None;}
    let term=conclusion(k,h);
    let (l,_,f)=k.e.ar.dest_eq(term)?;
    let eq=match k.e.ar.node(f){TmNode::Comb(op,_)=>op,_=>return None};
    let ghost th=theory_of(k.tab.decls@);
    proof{
        legal_sane(k.tab.decls@);
        eq_shape(th,k.e.ar.mv@[term as int]);
        reveal_with_fuel(nameless,3);reveal_with_fuel(typing,3);
        assert(fine(th,k.e.ar.mv@[eq as int]));
    }
    let e=refl(k,eq)?;
    let ghost a1=k.e.ar;
    let e=k.infer(Inference::MkComb(e,c));
    proof{k.e.ar.ext_trans(&a1,&old(k).e.ar);}
    let e=e?;
    let ghost a2=k.e.ar;
    let e=k.infer(Inference::MkComb(e,d));
    proof{k.e.ar.ext_trans(&a2,&old(k).e.ar);}
    let e=e?;
    let ghost a3=k.e.ar;
    let r=k.infer(Inference::EqMp(e,h));
    proof{k.e.ar.ext_trans(&a3,&old(k).e.ar);reveal(derived::conv);}
    r
}

pub(crate) fn sym(k:&mut Kernel,h:u32)->(r:Option<u32>)
    requires old(k).wf()
    ensures final(k).recording() == old(k).recording(),
        final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        r is None && h < old(k).tab.ths.len() ==> final(k).limited() || derived::sym(old(k).state(),h as nat) is None,
        r matches Some(p) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && p<final(k).tab.ths.len() &&
            final(k).state()==(machine::State{history:final(k).state().history,..old(k).state()}) &&
            derived::sym(old(k).state(),h as nat)==Some((final(k).state(),p as nat))
{
    hide(derived::conv);hide(derived::refl);
    if h as usize>=k.tab.ths.len(){return None;}
    let term=conclusion(k,h);
    let (l,_,_)=k.e.ar.dest_eq(term)?;
    proof{legal_sane(k.tab.decls@);eq_shape(theory_of(k.tab.decls@),k.e.ar.mv@[term as int]);}
    let e=refl(k,l)?;
    let ghost mid=k.e.ar;
    let r=conv(k,h,e,e);
    proof{k.e.ar.ext_trans(&mid,&old(k).e.ar);}
    r
}

}
