use super::*;
use super::{capture,plan,typing};
use crate::compact::{goals::Goal,input::Input,kernel::Kernel,expression::{self,Proofs}};
use crate::kernel::ops::*;
use holtrace_spec::compact::{lemma as model,machine};
use holtrace_spec::hol::*;
use holtrace_spec::trace::{hol_facts::*,refine::*,sound::*,syntax::*};
use vstd::prelude::*;

verus! {

fn append_vars(a:&Arena,hs:&Vec<u32>,i:usize,vars:&mut Vec<u32>)
    requires a.wf(),valid_ids(a,hs@),i<=hs.len(),path::variables_only(a,old(vars)@)
    ensures path::variables_only(a,final(vars)@),terms(a,final(vars)@)==model::variables_of(terms(a,hs@).skip(i as int),terms(a,old(vars)@))
    decreases hs.len()-i
{
    if i==hs.len(){return;}
    let mut env=Vec::new();
    assert(terms(a,env@) =~= Seq::<Tm>::empty());
    capture::variables(a,hs[i],&mut env,vars);
    assert(terms(a,hs@).skip(i as int).skip(1) =~= terms(a,hs@).skip(i+1));
    append_vars(a,hs,i+1,vars);
}

pub(super) fn variables(k:&Kernel,h:u32)->(vs:Vec<u32>)
    requires k.wf(),h<k.tab.ths.len()
    ensures path::variables_only(&k.e.ar,vs@),terms(&k.e.ar,vs@)==model::variables_of(machine::kernel(k.state()).ths[h as int].hyps,
        model::variables(nameless(machine::concl(k.state(),h as nat)),seq![]))
{
    let a=&k.e.ar;let t=&k.tab.ths[h as usize];
    let mut vars=Vec::new();let mut env=Vec::new();
    assert(terms(a,vars@) =~= Seq::<Tm>::empty());assert(terms(a,env@) =~= Seq::<Tm>::empty());
    capture::variables(a,t.c,&mut env,&mut vars);
    assert(terms(a,t.hyps@).skip(0) =~= t.v(a).hyps);
    append_vars(a,&t.hyps,0,&mut vars);vars
}

pub(super) fn pairs(a:&Arena,vars:&Vec<u32>,v:&Values,i:usize,out:&mut Vec<(u32,u32)>)
    requires a.wf(),path::variables_only(a,vars@),v.valid(a),i<=vars.len(),ids_ok(old(out)@,a.mv@.len() as int)
    ensures ids_ok(final(out)@,a.mv@.len() as int),
        sv(a.mv@,final(out)@)==sv(a.mv@,old(out)@)+model::pairs(terms(a,vars@).skip(i as int),v.view(a))
    decreases vars.len()-i
{
    if i==vars.len(){return;}
    let var=vars[i];let ghost prev=out@;
    if let Some(t)=v.get(a,var) {
        proof {a.inj(var as int,t as int);}
        if var!=t{
            out.push((var,t));
            assert(sv(a.mv@,out@) =~= sv(a.mv@,prev).push((a.mv@[var as int],a.mv@[t as int])));
        }
    }
    assert(terms(a,vars@).skip(i as int).skip(1) =~= terms(a,vars@).skip(i+1));
    pairs(a,vars,v,i+1,out);
    assert(sv(a.mv@,out@) =~= sv(a.mv@,prev)+model::pairs(terms(a,vars@).skip(i as int),v.view(a)));
}

#[verifier::spinoff_prover]
pub(super) fn explicit(k:&mut Kernel,p:&mut Proofs,c:&mut Input,vars:&Vec<u32>,i:usize,vs:&mut Values)->(out:(bool,Ghost<nat>))
    requires old(k).wf(),old(p).valid(old(k),old(c)),i<=vars.len(),path::variables_only(&old(k).e.ar,vars@),
        old(vs).valid(&old(k).e.ar),typing::typed(theory_of(old(k).tab.decls@),old(vs).view(&old(k).e.ar))
    ensures out.0 ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        !out.0 ==> final(k).limited() || forall|f:nat| out.1@<=f ==> #[trigger] model::explicit(old(k).state(),terms(&old(k).e.ar,vars@).skip(i as int),old(vs).view(&old(k).e.ar),f) is None,
        final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab==old(k).tab,
        final(p).types==old(p).types,final(p).mp==old(p).mp,final(p).rules==old(p).rules,final(p).macros.rows==old(p).macros.rows,
        final(p).tables.scope==old(p).tables.scope,
        out.0 ==> final(p).valid(final(k),final(c)) && final(vs).valid(&final(k).e.ar) &&
            typing::typed(theory_of(final(k).tab.decls@),final(vs).view(&final(k).e.ar)) &&
            forall|f:nat| out.1@<=f ==> #[trigger] model::explicit(old(k).state(),terms(&old(k).e.ar,vars@).skip(i as int),old(vs).view(&old(k).e.ar),f)
                ==Some((final(k).state(),final(vs).view(&final(k).e.ar)))
    decreases vars.len()-i
{
    hide(model::explicit);hide(machine::kernel);hide(machine::records);
    let ghost s=k.state();let ghost initial=vs.view(&k.e.ar);let ghost ts=terms(&k.e.ar,vars@);
    if i==vars.len(){
        assert(ts.skip(i as int) =~= Seq::<Tm>::empty());reveal(model::explicit);
        return (true,Ghost(0nat));
    }
    let var=vars[i];
    let ghost before=k.e.ar;
    let ghost mut cost=0nat;
    if vs.get(&k.e.ar,var).is_none(){
        let (v,Ghost(w))=expression::operands::one(k,p,c,false);
        let v=match v{Some(v)=>v,None=>{
            reveal(model::explicit);
            return(false,Ghost(w));
        }};
        proof{vs.extend(&before,&k.e.ar);cost=w;}
        let a=k.e.ar.ty_of(var);let b=k.e.ar.ty_of(v);
        if a!=b{
            proof{k.e.ar.inj_ty(a as int,b as int);}
            assert forall|f:nat| w<=f implies #[trigger] model::explicit(s,ts.skip(i as int),initial,f) is None by {
                assert(holtrace_spec::compact::terms::term(s,f)==Some((k.state(),k.e.ar.mv@[v as int])));
                reveal(model::explicit);
            }
            return(false,Ghost(w));
        }
        proof {
            legal_sane(k.tab.decls@);
            typing::insert(theory_of(k.tab.decls@),vs.view(&k.e.ar),k.e.ar.mv@[var as int],k.e.ar.mv@[v as int]);
        }
        vs.insert(&k.e.ar,var,v);
    }
    let ghost mid=*k;let ghost vals=vs.view(&k.e.ar);
    assert(terms(&k.e.ar,vars@) =~= ts);
    assert(ts.skip(i as int).skip(1) =~= ts.skip(i+1));
    let (ok,Ghost(w2))=explicit(k,p,c,vars,i+1,vs);
    proof{k.e.ar.ext_trans(&mid.e.ar,&before);}
    if ok {
        assert forall|f:nat| cost+w2<=f implies #[trigger] model::explicit(s,ts.skip(i as int),initial,f)==Some((k.state(),vs.view(&k.e.ar))) by {
            assert(model::explicit(mid.state(),ts.skip(i+1),vals,f)==Some((k.state(),vs.view(&k.e.ar))));
            reveal(model::explicit);
        }
    }
    proof{if !ok && !k.limited() {
        assert forall|f:nat|cost+w2<=f implies #[trigger] model::explicit(s,ts.skip(i as int),initial,f) is None by {
            assert(model::explicit(mid.state(),ts.skip(i+1),vals,f) is None);
            reveal(model::explicit);
        }
    }}
    (ok,Ghost(cost+w2))
}

}
