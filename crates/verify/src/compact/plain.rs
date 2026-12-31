//! Interpret numbered declarations using the verified kernel's operand rows.
use super::declaration::*;
use super::decode::{self, Plain, Ref};
use super::kernel::*;
use super::expression::Proofs;
use super::goals::*;
use super::terms::*;
use crate::proof::compact_typing::*;
use crate::kernel::replay::*;
use holtrace_spec::compact::{self, eval, file, machine::*, Record};
use holtrace_spec::conversion::encode::*;
use holtrace_spec::hol::*;
use holtrace_spec::trace::{self, completeness::*, hol_facts::*, refine::*, state::*, syntax::*};
use vstd::prelude::*;

verus! {

pub(crate) open spec fn ready(k:&Kernel,p:&Proofs) -> bool {
    k.wf() && p.tables_valid(k)
}

pub(crate) proof fn syntax_frame(k:&Kernel,o:&Kernel,p:&Proofs)
    requires ready(o,p),k.wf(),k.e==o.e,k.tab.decls==o.tab.decls,saved(o.state(),k.state())
    ensures ready(k,p)
{}

fn ty(k:&mut Kernel,p:&Proofs,i:u32) -> (r:Option<SavedType>)
    requires ready(old(k),p)
    ensures final(k).recording() == old(k).recording(),
        final(k).wf(),final(k).e==old(k).e,final(k).tab.decls==old(k).tab.decls,
        r is None ==> final(k).limited() || (i >= old(k).state().types.len()),
        r matches Some(y) ==> {
            &&& ready(final(k),p) && i < old(k).state().types.len()
            &&& saved(old(k).state(),final(k).state())
            &&& save_type(old(k).state(),old(k).state().types[i as int]) == Some((final(k).state(),y.compact@))
            &&& y.in_states(final(k).tab.st@,kernel(final(k).state()))
            &&& old(k).tab.st@.tys.is_prefix_of(final(k).tab.st@.tys)
        }
{
    let id=*p.types.get(i as usize)?;
    assert(is_type(theory_of(k.tab.decls@),k.state().types[i as int]));
    let y=k.save_type(id)?;
    proof {syntax_frame(k,old(k),p);}
    Some(y)
}

fn tm(k:&mut Kernel,p:&Proofs,i:u32) -> (r:Option<Saved>)
    requires ready(old(k),p)
    ensures final(k).recording() == old(k).recording(),
        final(k).wf(),final(k).e==old(k).e,final(k).tab.decls==old(k).tab.decls,
        r is None ==> final(k).limited() || (i >= old(k).state().terms.len()),
        r matches Some(t) ==> {
            &&& ready(final(k),p) && i < old(k).state().terms.len()
            &&& saved(old(k).state(),final(k).state())
            &&& save_term(old(k).state(),old(k).state().terms[i as int]) == Some((final(k).state(),t.compact@))
            &&& t.in_states(final(k).tab.st@,kernel(final(k).state()))
            &&& old(k).tab.st@.tys == final(k).tab.st@.tys
        }
{
    let id=*p.tables.terms.get(i as usize)?;
    assert(old(k).state().terms[i as int]==old(k).e.ar.mv@[id as int]);
    assert(fine(theory_of(k.tab.decls@),k.state().terms[i as int]));
    let t=k.save_term(id)?;
    proof {syntax_frame(k,old(k),p);}
    Some(t)
}

spec fn type_args(s:State, xs:Seq<Ref>) -> Seq<Ty> {
    xs.map_values(|r:Ref| s.types[r.id as int])
}

#[verifier::spinoff_prover]
fn parameters(k:&mut Kernel,p:&Proofs,args:&[Ref]) -> (r:Option<Vec<SavedType>>)
    requires ready(old(k),p)
    ensures final(k).recording() == old(k).recording(),
        final(k).wf(),final(k).e==old(k).e,final(k).tab.decls==old(k).tab.decls,
        r is None ==> final(k).limited() || (exists|i: int| 0 <= i < args.len() && (#[trigger] args@[i]).id >= old(k).state().types.len()),
        r matches Some(ys) ==> {
            &&& ready(final(k),p)
            &&& saved(old(k).state(),final(k).state())
            &&& forall|i:int| 0<=i<args.len() ==> (#[trigger] args@[i]).id < old(k).state().types.len()
            &&& forall|i:int| 0<=i<ys.len() ==> (#[trigger] ys@[i]).in_states(final(k).tab.st@,kernel(final(k).state()))
            &&& save_types(old(k).state(),type_args(old(k).state(),args@),0)
                == Some((final(k).state(),ys@.map_values(|y:SavedType| y.compact@)))
        }
{
    hide(ready); hide(kernel); hide(append); hide(save_type);
    let ghost start=k.state();
    let ghost ts=type_args(start,args@);
    let mut ys=Vec::new();
    let mut i=0;
    proof { assert(start.types.is_prefix_of(start.types)); assert(kernel(start).tys.is_prefix_of(kernel(start).tys));
            assert(kernel(start).tms.is_prefix_of(kernel(start).tms)); }
    while i < args.len()
        invariant k.recording()==old(k).recording(),
            ready(k,p), k.e==old(k).e, k.tab.decls==old(k).tab.decls,
            saved(start,k.state()), ts==type_args(start,args@), start==old(k).state(),
            i<=args.len(),ys.len()==i,
            forall|j:int| 0<=j<i ==> (#[trigger] args@[j]).id < start.types.len(),
            forall|j:int| 0<=j<i ==> (#[trigger] ys@[j]).in_states(k.tab.st@,kernel(k.state())),
            save_types(start,ts,0) == match save_types(k.state(),ts,i as int) {
                Some((s,rest)) => Some((s,ys@.map_values(|y:SavedType|y.compact@)+rest)), None=>None,
            }
        decreases args.len()-i
    {
        let ghost before=*k;
        let ghost prev=ys@.map_values(|y:SavedType|y.compact@);
        let y=match ty(k,p,args[i].id) {
            Some(y) => y,
            None => {
                assert(k.limited() || args@[i as int].id >= start.types.len());
                return None;
            },
        };
        ys.push(y);
        proof {
            syntax_trans(kernel(start),kernel(before.state()),kernel(k.state()));
            assert(ys@.map_values(|y:SavedType|y.compact@) =~= prev.push(y.compact@));
            assert(ts[i as int]==start.types[args@[i as int].id as int]);
            if let Some((s,rest))=save_types(k.state(),ts,i as int+1) {
                assert(prev+(seq![y.compact@]+rest) =~= prev.push(y.compact@)+rest);
            }
            assert forall|j:int| 0<=j<i+1 implies (#[trigger] ys@[j]).in_states(k.tab.st@,kernel(k.state())) by {
                if j<i {
                    let t=ys@[j]; assert(t.in_states(before.tab.st@,kernel(before.state())));
                    assert(k.tab.st@.tys[t.row as int]==before.tab.st@.tys[t.row as int]);
                    assert(kernel(k.state()).tys[t.compact@ as int]==kernel(before.state()).tys[t.compact@ as int]);
                }
            }
        }
        i+=1;
    }
    assert(k.wf()) by { reveal(ready); }
    Some(ys)
}

#[derive(Clone, Copy)]
enum Output { Type, Term, Theorem, Name }

spec fn kind(k:Output,d:Declaration)->bool {
    match k {
        Output::Type=>d is TyVar || d is TyApp,
        Output::Term=>d is Const || d is Var,
        Output::Theorem=>d is Axiom || d is Def || d is TyDef || d is TyDef2,
        Output::Name=>d is Name,
    }
}

spec fn result(s:State,r:Record,k:Output)->Option<State> {
    match k {
        Output::Type=>file::save_numbered_type(s,r),
        Output::Term=>file::save_numbered_term(s,r),
        Output::Theorem=>file::declaration(s,r),
        Output::Name=>append(s,r),
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
fn prepare(k:&mut Kernel,p:&Proofs,l:Plain) -> (r:Option<(Declaration,Output)>)
    requires ready(old(k),p)
    ensures final(k).recording() == old(k).recording(),
        final(k).e == old(k).e, r is Some ==> ready(final(k),p) && final(k).tab.decls == old(k).tab.decls,
        r is None ==> final(k).limited() ||
            forall|run:eval::Run,f:nat| #[trigger] file::line(old(k).state(),l.view(),run,f) is None,
        r matches Some((d,o)) ==> d.valid(final(k).tab.st@,kernel(final(k).state())) && kind(o,d) &&
            (crate::proof::spelling::compact_fields(l.view()) ==> printable_fields(d.target()) && holtrace_spec::v1::write::writable(d.target())),
        r matches Some((d,o)) ==> forall|run:eval::Run,f:nat| #[trigger] file::line(old(k).state(),l.view(),run,f) == result(final(k).state(),d.source(),o)
{
    hide(append); hide(kernel); hide(file::declaration);
    hide(Kernel::histories);
    hide(file::save_numbered_term); hide(file::save_numbered_type);
    hide(save_term); hide(save_type); hide(save_types);
    let ghost start=k.state();
    let prepared = match l {
        Plain::TyVar(n)=>Some((Declaration::TyVar(vstd::slice::slice_to_vec(n)),Output::Type)),
        Plain::TyApp(xs,n)=>{
            let ys=match parameters(k,p,&xs) {
                Some(ys) => ys,
                None => {
                    proof {
                        if !k.limited() {
                            let i=choose|i:int| 0<=i<xs.len() && (#[trigger] xs@[i]).id>=start.types.len();
                            let ids=xs@.map_values(|x:Ref| x.id as nat);
                            assert(ids[i]>=start.types.len());
                        }
                    }
                    return None;
                },
            };
            proof {
                let ids=xs@.map_values(|x:Ref| x.id as nat);
                assert forall|i:int| 0<=i<ids.len() implies #[trigger] ids[i]<start.types.len() by {let x=xs@[i];}
                assert(ids.map_values(|j:nat|start.types[j as int]) =~= type_args(start,xs@));
            }
            Some((Declaration::TyApp(vstd::slice::slice_to_vec(n),ys),Output::Type))
        },
        Plain::Const(i,n)=>Some((Declaration::Const(vstd::slice::slice_to_vec(n),ty(k,p,i.id)?),Output::Term)),
        Plain::Var(i,n)=>Some((Declaration::Var(vstd::slice::slice_to_vec(n),ty(k,p,i.id)?),Output::Term)),
        Plain::Axiom(i)=>Some((Declaration::Axiom(tm(k,p,i.id)?),Output::Theorem)),
        Plain::Def(i,n)=>Some((Declaration::Def(vstd::slice::slice_to_vec(n),tm(k,p,i.id)?),Output::Theorem)),
        Plain::TyDef2(i)=>Some((Declaration::TyDef2(i.id),Output::Theorem)),
        Plain::Name(h,n)=>{
            if n.is_empty() {
                proof { reveal(append); }
                return None;
            }
            proof { reveal(Kernel::histories); }
            let th=k.numbered.get(h.id as usize)?;
            assert(k.numbered.theorems()[h.id as int]==th as nat);
            Some((Declaration::Name(vstd::slice::slice_to_vec(n),th),Output::Name))
        },
        Plain::TyDef(yi,ti,hi,packed)=>{
            proof { reveal(Kernel::histories); }
            let th=k.numbered.get(hi.id as usize)?;
            assert(k.numbered.theorems()[hi.id as int]==th as nat);
            let mut names=decode::typedef_names(packed)?;
            let ghost ns=names@;
            if names.len()<3 {return None;}
            let n=names.remove(0);
            let a=names.remove(0);
            let b=names.remove(0);
            proof {if crate::proof::spelling::compact_fields(l.view()) {
                assert(holtrace_spec::spelling::printable_name(n@) && holtrace_spec::spelling::printable_name(a@) && holtrace_spec::spelling::printable_name(b@)) by {
                    assert(n@==names_of(ns)[0] && a@==names_of(ns)[1] && b@==names_of(ns)[2]);
                }
                assert forall|i:int|0<=i<names.len() implies holtrace_spec::spelling::printable_name(#[trigger] names_of(names@)[i]) by {
                    assert(names_of(ns)[3+i]==names_of(names@)[i]);
                }
            }}
            assert(names@ =~= ns.skip(3));
            assert(names_of(names@) =~= names_of(ns).skip(3));
            assert(seq![n@,a@,b@]+names_of(names@) =~= names_of(ns));
            let y=ty(k,p,yi.id)?;
            let t=tm(k,p,ti.id)?;
            proof {
                assert(y.in_states(k.tab.st@,kernel(k.state())));
            }
            Some((Declaration::TyDef(y,t,th,n,a,b,names),Output::Theorem))
        },
    };
    if let Some((d,o)) = &prepared {
        proof {
            assert forall|run:eval::Run,f:nat| #[trigger] file::line(start,l.view(),run,f)==result(k.state(),d.source(),*o) by {
                match l { Plain::TyApp(..) => {}, Plain::TyDef(..) => {}, _=>{} }
            }
        }
    }
    prepared
}

#[verifier::spinoff_prover]
proof fn keep_ready(o:&Kernel,k:&Kernel,p:&Proofs)
    requires ready(o,p), k.wf(), k.e.ar.ext(&o.e.ar),
        grows(theory_of(o.tab.decls@),theory_of(k.tab.decls@)),
        k.state()==(State{history:k.state().history,..o.state()}), o.tab.ths.len()<=k.tab.ths.len(),
    ensures ready(k,p)
{
    p.rules.extend(&o.e.ar,&k.e.ar);
    let T=theory_of(o.tab.decls@); let U=theory_of(k.tab.decls@);
    let s=k.state();
    assert(super::terms::values(&k.e.ar,p.tables.terms@) =~= super::terms::values(&o.e.ar,p.tables.terms@));
    assert(super::terms::values(&k.e.ar,p.tables.scope@) =~= super::terms::values(&o.e.ar,p.tables.scope@));
    assert forall|i:int|0<=i<s.terms.len() implies fine(U,#[trigger] s.terms[i]) by {
        typing_grows(T,U,seq![],nameless(s.terms[i]));
    }
    assert forall|i:int|0<=i<s.scope.len() implies fine(U,#[trigger] s.scope[i]) by {
        typing_grows(T,U,seq![],nameless(s.scope[i]));
    }
    assert forall|i:int|0<=i<s.types.len() implies is_type(U,#[trigger] s.types[i]) by {
        ty_ok_grows(T,U,s.types[i]);
    }
    if let Some(m)=p.mp {
        typing_grows(T,U,seq![],nameless(o.e.ar.mv@[m.p as int]));
        typing_grows(T,U,seq![],nameless(o.e.ar.mv@[m.q as int]));
        typing_grows(T,U,seq![],nameless(o.e.ar.mv@[m.implies as int]));
    }
    if let Some((z,a,b))=s.digits {
        typing_grows(T,U,seq![],nameless(z));
        typing_grows(T,U,seq![],nameless(a));
        typing_grows(T,U,seq![],nameless(b));
    }
}

#[verifier::spinoff_prover]
pub(crate) fn command(k:&mut Kernel,p:&mut Proofs,l:Plain)->(out:Result<(),&'static str>)
    requires ready(old(k),old(p)), crate::proof::spelling::compact_fields(l.view())
    ensures final(k).recording() == old(k).recording(),
        final(k).e.wf(), out is Ok ==> ready(final(k),final(p)) &&
        forall|run:eval::Run,f:nat| #[trigger] file::line(old(k).state(),l.view(),run,f)==Some(final(k).state()),
        out is Err ==> final(k).limited() ||
            forall|run:eval::Run,f:nat| #[trigger] file::line(old(k).state(),l.view(),run,f) is None
{
    hide(file::line); hide(kernel); hide(append);
    let (d,o)=prepare(k,p,l).ok_or("invalid compact declaration operand")?;
    let ghost before=*k;
    let ghost record=d.source();
    let start=k.tab.ths.len();
    if !k.declare(d) {
        proof { if !k.limited() { assert(result(before.state(),record,o) is None); } }
        return Err("the kernel refused the declaration");
    }
    proof {keep_ready(&before,k,p);}
    match o {
        Output::Name=>{},
        Output::Theorem=>{
            if start>u32::MAX as usize {return Err("the theorem table exceeds the checker capacity");}
            k.number(start as u32);
        },
        Output::Type=>{
            let y=*k.tab.tys.last().ok_or("the type table is empty")?;
            let ghost s=k.state();
            assert(k.tab.st@.tys.last()==k.e.ar.tv@[y as int]);
            assert(is_type(theory_of(k.tab.decls@),k.tab.st@.tys.last()));
            p.types.push(y);
            k.model=Ghost(State{types:s.types.push(k.e.ar.tv@[y as int]),..s});
            proof {
                assert forall|i:int|0<=i<p.types.len() implies (#[trigger] p.types@[i])<k.e.ar.tv@.len()
                    && k.e.ar.tv@[p.types@[i] as int]==k.state().types[i] by {
                    if i<old(p).types.len() {assert(p.types@[i]==old(p).types@[i]);}
                }
            }
        },
        Output::Term=>{
            let t=*k.tab.tms.last().ok_or("the term table is empty")?;
            let ghost s=k.state();
            assert(k.tab.st@.tms.last()==k.e.ar.mv@[t as int]);
            assert(fine(theory_of(k.tab.decls@),k.tab.st@.tms.last()));
            p.tables.terms.push(t);
            k.model=Ghost(State{terms:s.terms.push(k.e.ar.mv@[t as int]),..s});
            assert(super::terms::values(&k.e.ar,p.tables.terms@) =~= k.state().terms);
        },
    }
    proof {
        assert(k.state().history == append(before.state(),record)->Some_0.history);
        assert(ready(k,p)) by {reveal(kernel);}
        assert(result(before.state(),record,o)==Some(k.state()));
        assert forall|run:eval::Run,f:nat| #[trigger] file::line(old(k).state(),l.view(),run,f)==Some(k.state()) by {
            assert(file::line(old(k).state(),l.view(),run,f)==result(before.state(),record,o));
        }
    }
    Ok(())
}

}
