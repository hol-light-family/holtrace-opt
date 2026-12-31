//! From HOLTrace 1 to HOLTrace-c: evaluation of the plainest HOLTrace-c file for a
//! trace gives the same declarations and named theorems. The main result is
//! `v1_has_full_compact_proof`.
use crate::compact::{self, Record, Proof};
use crate::compact::{cursor, derived, eval, file as full, goals, machine, terms, wire};
use crate::compact::machine::*;
use crate::compact::explicit::*;
use crate::compact::wire::{Command, File, Symbol, Symbols};
use crate::trace;
use crate::trace::claims::*;
use crate::hol;
use crate::hol::Theory;
use crate::trace::rules::*;
use crate::trace::state::*;
use crate::trace::syntax::*;
use crate::trace::completeness::*;
use crate::trace::hol_facts::*;
use crate::trace::refine::*;
use crate::trace::sound::*;
use crate::trace::substitutions::*;
use vstd::prelude::*;

mod duplicates;

verus! {

// The evaluator saves unnamed copies of syntax while looking up a numbered object.
pub open spec fn saved(s:State,t:State) -> bool {
    &&& t == (State {history:t.history,..s})
    &&& syntax_only(kernel(s),kernel(t))
}

proof fn saved_trans(s:State,t:State,u:State)
    requires saved(s,t),saved(t,u)
    ensures saved(s,u)
{ syntax_trans(kernel(s),kernel(t),kernel(u)); }

pub open spec fn in_table<A>(xs:Seq<A>,ids:Seq<nat>,table:Seq<A>) -> bool {
    xs.len()==ids.len() && forall|j:int| 0<=j<xs.len() ==> #[trigger] ids[j]<table.len() && table[ids[j] as int]==xs[j]
}

pub open spec fn saved_ty(s:State,t:Ty,r:Out<nat>) -> bool {
    r matches Some((k,i)) && saved(s,k) && i<kernel(k).tys.len() && kernel(k).tys[i as int]==t
}
pub open spec fn saved_tm(s:State,t:Tm,r:Out<nat>) -> bool {
    r matches Some((k,i)) && saved(s,k) && i<kernel(k).tms.len() && kernel(k).tms[i as int]==t
}

proof fn append_ty(s:State,r:Record,t:Ty)
    requires compact::step(kernel(s),r)==Some(add_ty(kernel(s),t))
    ensures saved_ty(s,t,push_type(s,r))
{
    append_replays(s,r);
    let xs=kernel(s).tys;
    assert(xs =~= xs.push(t).take(xs.len() as int));
}

proof fn append_tm(s:State,r:Record,t:Tm)
    requires compact::step(kernel(s),r)==Some(add_tm(kernel(s),t))
    ensures saved_tm(s,t,push_term(s,r))
{
    append_replays(s,r);
    let xs=kernel(s).tms;
    assert(xs =~= xs.push(t).take(xs.len() as int));
}

pub proof fn save_type_total(s:State,t:Ty,T:Theory)
    requires signature(kernel(s),T),hol::is_type(T,t)
    ensures saved_ty(s,t,save_type(s,t))
    decreases t,1nat,0int
{
    match t {
        Ty::Var(n) => append_ty(s,Record::TyVar(n),t),
        Ty::App(n,args) => {
            save_args_total(s,t,0,T);
            let (k,ids)=type_args(s,t,0)->Some_0;
            assert(args.skip(0) =~= args);
            assert(ids.map_values(|i:nat|kernel(k).tys[i as int]) =~= args);
            append_ty(k,Record::TyApp(n,ids),t);
            saved_trans(s,k,push_type(k,Record::TyApp(n,ids))->Some_0.0);
        }
    }
}

proof fn save_args_total(s:State,t:Ty,i:int,T:Theory)
    requires signature(kernel(s),T),hol::is_type(T,t),t is App,0<=i<=t->App_1.len()
    ensures type_args(s,t,i) matches Some((k,ids)) && saved(s,k) && in_table(t->App_1.skip(i),ids,kernel(k).tys)
    decreases t,0nat,t->App_1.len()-i
{
    let args=t->App_1;
    if i<args.len() {
        save_type_total(s,args[i],T);
        let (q,id)=save_type(s,args[i])->Some_0;
        save_args_total(q,t,i+1,T);
        let (k,ids)=type_args(q,t,i+1)->Some_0;
        saved_trans(s,q,k);
        assert forall|j:int| 0<=j<args.skip(i).len() implies
            #[trigger] (seq![id]+ids)[j]<kernel(k).tys.len()
            && kernel(k).tys[(seq![id]+ids)[j] as int]==args.skip(i)[j] by {
            if j>0 { assert(ids[j-1]<kernel(k).tys.len()); assert(args.skip(i+1)[j-1]==args[i+j]); }
        }
    }
}

proof fn save_atom(s:State,t:Tm,T:Theory)
    requires signature(kernel(s),T),fine(T,t),t is Var || t is Const
    ensures saved_tm(s,t,save_term(s,t))
{
    let y=type_of(t);
    assert(hol::is_type(T,y)) by { match t { Tm::Var(_,_) => {}, Tm::Const(_,_) => {}, _=>{} } }
    save_type_total(s,y,T);
    let (q,i)=save_type(s,y)->Some_0;
    let r=match t {
        Tm::Const(n,_) => { finite_instance(T.consts[n],y); Record::Const(n,i) },
        Tm::Var(n,_) => Record::Var(n,i), _=>arbitrary(),
    };
    append_tm(q,r,t);
    saved_trans(s,q,push_term(q,r)->Some_0.0);
}

proof fn save_comb(s:State,f:Tm,x:Tm,T:Theory)
    requires signature(kernel(s),T),fine(T,comb(f,x))
    ensures saved_tm(s,comb(f,x),save_term(s,comb(f,x)))
    decreases comb(f,x),0nat
{
    hide(kernel); hide(push_term); hide(save_type); hide(compact::replay);
    type_same(T,comb(f,x)); type_same(T,f); type_same(T,x);
    assert(is_fun(type_of(f)) && dom(type_of(f))==type_of(x));
    save_term_total(s,f,T);
    let (q,i)=save_term(s,f)->Some_0;
    save_term_total(q,x,T);
    let (k,j)=save_term(q,x)->Some_0;
    saved_trans(s,q,k);
    assert(kernel(k).tms[i as int]==f && kernel(k).tms[j as int]==x);
    append_tm(k,Record::App(i,j),comb(f,x));
    saved_trans(s,k,push_term(k,Record::App(i,j))->Some_0.0);
}

proof fn save_abs(s:State,n:Name,y:Ty,b:Tm,T:Theory)
    requires signature(kernel(s),T),fine(T,abs(n,y,b))
    ensures saved_tm(s,abs(n,y,b),save_term(s,abs(n,y,b)))
    decreases abs(n,y,b),0nat
{
    hide(kernel); hide(push_term); hide(push_type); hide(save_type); hide(compact::replay);
    abs_fine(T,n,y,b);
    save_type_total(s,y,T);
    let (q,i)=save_type(s,y)->Some_0;
    append_tm(q,Record::Var(n,i),Tm::Var(n,y));
    let (k,v)=push_term(q,Record::Var(n,i))->Some_0;
    saved_trans(s,q,k);
    save_term_total(k,b,T);
    let (l,j)=save_term(k,b)->Some_0;
    saved_trans(s,k,l);
    assert(kernel(l).tms[v as int]==Tm::Var(n,y) && kernel(l).tms[j as int]==b);
    append_tm(l,Record::Abs(v,j),abs(n,y,b));
    saved_trans(s,l,push_term(l,Record::Abs(v,j))->Some_0.0);
}

pub proof fn save_term_total(s:State,t:Tm,T:Theory)
    requires signature(kernel(s),T),fine(T,t)
    ensures saved_tm(s,t,save_term(s,t))
    decreases t,1nat
{
    match t {
        Tm::Var(..) | Tm::Const(..) => save_atom(s,t,T),
        Tm::Comb(f,x) => save_comb(s,*f,*x,T),
        Tm::Abs(n,y,b) => save_abs(s,n,y,*b,T),
    }
}

pub proof fn save_types_total(s:State,xs:Seq<Ty>,i:int,T:Theory)
    requires signature(kernel(s),T),0<=i<=xs.len(),forall|j:int| 0<=j<xs.len() ==> hol::is_type(T,#[trigger] xs[j])
    ensures save_types(s,xs,i) matches Some((k,ids)) && saved(s,k) && in_table(xs.skip(i),ids,kernel(k).tys)
    decreases xs.len()-i
{
    if i<xs.len() {
        save_type_total(s,xs[i],T);
        let (q,id)=save_type(s,xs[i])->Some_0;
        save_types_total(q,xs,i+1,T);
        let (k,ids)=save_types(q,xs,i+1)->Some_0;
        saved_trans(s,q,k);
        assert forall|j:int| 0<=j<xs.skip(i).len() implies
            #[trigger] (seq![id]+ids)[j]<kernel(k).tys.len()
            && kernel(k).tys[(seq![id]+ids)[j] as int]==xs.skip(i)[j] by {
            if j>0 { assert(ids[j-1]<kernel(k).tys.len()); assert(xs.skip(i+1)[j-1]==xs[i+j]); }
        }
    }
}

/// File-level indices still select the original numbered objects. Saving an
/// explicit operand can add syntax rows to the compact primitive history.
pub open spec fn matches_state(s:State,source:St) -> bool {
    &&& s.types==source.tys && s.terms==source.tms
    &&& s.thms==Seq::new(source.ths.len(),|i:int|i as nat)
    &&& kernel(s)==(St {tys:kernel(s).tys,tms:kernel(s).tms,..source})
}

proof fn read_one(s:State,x:Symbol,rest:Symbols,fuel:nat)
    requires x.op!=b'!',fuel>0,s.input==cursor::start(seq![x]+rest)
    ensures machine::read(s,fuel)==Some((State {input:cursor::start(rest),..s},x))
{
    assert((seq![x]+rest).skip(1) =~= rest);
}

proof fn term_ref(s:State,i:nat,rest:Symbols,fuel:nat)
    requires i<s.terms.len(),fuel>0,s.input==cursor::start(seq![sym(b'%',i)]+rest)
    ensures terms::term(s,fuel)==Some((State {input:cursor::start(rest),..s},s.terms[i as int]))
{ read_one(s,sym(b'%',i),rest,fuel); }

proof fn type_ref(s:State,i:nat,rest:Symbols,fuel:nat)
    requires i<s.types.len(),fuel>0,s.input==cursor::start(seq![sym(b'&',i)]+rest)
    ensures terms::ty(s,fuel)==Some((State {input:cursor::start(rest),..s},s.types[i as int]))
{ read_one(s,sym(b'&',i),rest,fuel); }

proof fn thm_ref(s:State,i:nat,rest:Symbols,g:goals::Goal,use_rule:eval::UseRule,find:eval::FindRule,fuel:nat)
    requires i<s.thms.len(),fuel>0,s.input==cursor::start(seq![sym(b'#',i)]+rest)
    ensures eval::expression(s,g,use_rule,find,fuel)==Some((State {input:cursor::start(rest),..s},s.thms[i as int]))
{ read_one(s,sym(b'#',i),rest,fuel); }

proof fn compound_eval(s:State,source:St,r:Record,use_rule:eval::UseRule,find:eval::FindRule,fuel:nat)
    requires matches_state(s,source),compact::step(source,r) is Some,r is App || r is Abs,fuel>=2
    ensures full::line(s,command(r),|s:State,g:goals::Goal|eval::expression(s,g,use_rule,find,fuel),fuel)
        matches Some(k) && matches_state(k,compact::step(source,r)->Some_0)
{
    let (op,a,b)=match r { Record::App(a,b)=>(b'@',a,b),Record::Abs(a,b)=>(b'\\',a,b),_=>arbitrary() };
    let (x,y,z)=(sym(op,0),sym(b'%',a),sym(b'%',b));
    let start=State {input:cursor::start(seq![x,y,z]),..s};
    assert(seq![x,y,z] =~= seq![x]+seq![y,z]);
    read_one(start,x,seq![y,z],fuel);
    assert(seq![y,z] =~= seq![y]+seq![z]);
    term_ref(State {input:cursor::start(seq![y,z]),..s},a,seq![z],(fuel-1) as nat);
    assert(seq![z] =~= seq![z]+Seq::<Symbol>::empty());
    term_ref(State {input:cursor::start(seq![z]),..s},b,seq![],(fuel-1) as nat);
}

proof fn types_line(s:State,u:St,r:Record,T:Theory,run:eval::Run,fuel:nat)
    requires matches_state(s,u),signature(u,T),compact::step(u,r) is Some,r is TyVar || r is TyApp,
        forall|i:int|0<=i<u.tys.len() ==> hol::is_type(T,#[trigger] u.tys[i])
    ensures full::line(s,command(r),run,fuel) matches Some(k) && matches_state(k,compact::step(u,r)->Some_0)
{
    match r {
        Record::TyVar(n) => { append_ty(s,r,Ty::Var(n)); }
        Record::TyApp(n,args) => {
            let vals=args.map_values(|i:nat|u.tys[i as int]);
            assert forall|j:int|0<=j<vals.len() implies hol::is_type(T,#[trigger] vals[j]) by {
                assert(args[j]<u.tys.len());
            }
            save_types_total(s,vals,0,T);
            let (q,ids)=save_types(s,vals,0)->Some_0;
            assert(vals.skip(0) =~= vals);
            assert(ids.map_values(|i:nat|kernel(q).tys[i as int]) =~= vals);
            append_ty(q,Record::TyApp(n,ids),Ty::App(n,vals));
        }
        _ => {}
    }
}

proof fn atoms_line(s:State,u:St,r:Record,T:Theory,run:eval::Run,fuel:nat)
    requires matches_state(s,u),signature(u,T),compact::step(u,r) is Some,r is Const || r is Var,
        forall|i:int|0<=i<u.tys.len() ==> hol::is_type(T,#[trigger] u.tys[i])
    ensures full::line(s,command(r),run,fuel) matches Some(k) && matches_state(k,compact::step(u,r)->Some_0)
{
    let (n,i)=match r { Record::Var(n,i) | Record::Const(n,i) => (n,i),_=>arbitrary() };
    let y=u.tys[i as int];
    save_type_total(s,y,T);
    let (q,a)=save_type(s,y)->Some_0;
    if r is Var { append_tm(q,Record::Var(n,a),Tm::Var(n,y)); }
    else { append_tm(q,Record::Const(n,a),Tm::Const(n,y)); }
}

proof fn identity_push(n:nat)
    ensures Seq::new(n,|i:int|i as nat).push(n)==Seq::new(n+1,|i:int|i as nat)
{ assert(Seq::new(n,|i:int|i as nat).push(n) =~= Seq::new(n+1,|i:int|i as nat)); }

proof fn declaration_same(s:State,u:St,r:Record,w:St)
    requires compact::step(kernel(s),r) matches Some(k) && k==(St{tys:k.tys,tms:k.tms,..w}),
        w.ths.len()==u.ths.len()+1,kernel(s).ths==u.ths,
        s.thms==Seq::new(u.ths.len(),|i:int|i as nat),s.types==w.tys,s.terms==w.tms
    ensures full::declaration(s,r) matches Some(k) && matches_state(k,w)
{
    append_replays(s,r);
    identity_push(u.ths.len());
}

proof fn name_record(s:State,u:St,n:Name,i:nat,run:eval::Run,fuel:nat)
    requires matches_state(s,u),compact::step(u,Record::Name(n,i)) is Some
    ensures full::line(s,Command::Name(n,i),run,fuel) matches Some(k)
        && matches_state(k,compact::step(u,Record::Name(n,i))->Some_0)
{
    let r=Record::Name(n,i);
    assert(i<u.ths.len() && n.len()>0 && !has_name(u,n));
    assert(s.thms[i as int]==i && s.thms.len()==u.ths.len());
    assert(kernel(s).names==u.names && !has_name(kernel(s),n));
    assert(compact::step(kernel(s),r) is Some);
    append_replays(s,r);
    let k=append(s,r)->Some_0;
    assert(kernel(k)==compact::step(kernel(s),r)->Some_0);
    assert(full::line(s,Command::Name(n,i),run,fuel)==Some(k));
}

proof fn axiom_def_record(s:State,u:St,r:Record,T:Theory,run:eval::Run,fuel:nat)
    requires matches_state(s,u),signature(u,T),compact::step(u,r) is Some,
        r is Axiom || r is Def,
        forall|i:int|0<=i<u.tys.len() ==> hol::is_type(T,#[trigger] u.tys[i]),
        forall|i:int|0<=i<u.tms.len() ==> fine(T,#[trigger] u.tms[i])
    ensures full::line(s,command(r),run,fuel) matches Some(k) && matches_state(k,compact::step(u,r)->Some_0)
{
    hide(kernel); hide(compact::replay); hide(save_term); hide(save_type);
    let i=match r {Record::Axiom(i) | Record::Def(_,i)=>i,_=>0nat};
    let w=compact::step(u,r)->Some_0;
    let t=u.tms[i as int];
    save_term_total(s,t,T);
    let (q,a)=save_term(s,t)->Some_0;
    let rr=match r {Record::Def(n,_) => Record::Def(n,a),_=>Record::Axiom(a)};
    declaration_same(q,u,rr,w);
}

proof fn typedef_record(s:State,u:St,r:Record,T:Theory,run:eval::Run,fuel:nat)
    requires matches_state(s,u),signature(u,T),compact::step(u,r) is Some,
        r is TyDef,
        forall|i:int|0<=i<u.tys.len() ==> hol::is_type(T,#[trigger] u.tys[i]),
        forall|i:int|0<=i<u.tms.len() ==> fine(T,#[trigger] u.tms[i])
    ensures full::line(s,command(r),run,fuel) matches Some(k) && matches_state(k,compact::step(u,r)->Some_0)
{
    hide(kernel); hide(compact::replay); hide(save_term); hide(save_type);
    let (y,t,h,n,a,b,vs)=(r->TyDef_0,r->TyDef_1,r->TyDef_2,r->TyDef_3,r->TyDef_4,r->TyDef_5,r->TyDef_6);
    let w=compact::step(u,r)->Some_0;
    let ns=seq![n,a,b]+vs;
    assert(ns[0]==n && ns[1]==a && ns[2]==b && ns.skip(3) =~= vs);
    assert(s.thms[h as int]==h);
    save_type_total(s,u.tys[y as int],T);
    let (q,i)=save_type(s,u.tys[y as int])->Some_0;
    save_term_total(q,u.tms[t as int],T);
    let (k,j)=save_term(q,u.tms[t as int])->Some_0;
    declaration_same(k,u,Record::TyDef(i,j,h,n,a,b,vs),w);
}

proof fn declaration_line(s:State,u:St,r:Record,T:Theory,run:eval::Run,fuel:nat)
    requires matches_state(s,u),signature(u,T),compact::step(u,r) is Some,
        r is Name || r is Axiom || r is Def || r is TyDef || r is TyDef2,
        forall|i:int|0<=i<u.tys.len() ==> hol::is_type(T,#[trigger] u.tys[i]),
        forall|i:int|0<=i<u.tms.len() ==> fine(T,#[trigger] u.tms[i])
    ensures full::line(s,command(r),run,fuel) matches Some(k) && matches_state(k,compact::step(u,r)->Some_0)
{
    match r {
        Record::Name(n,i) => name_record(s,u,n,i,run,fuel),
        Record::Axiom(..) | Record::Def(..) => axiom_def_record(s,u,r,T,run,fuel),
        Record::TyDef(..) => typedef_record(s,u,r,T,run,fuel),
        Record::TyDef2(_) => declaration_same(s,u,r,compact::step(u,r)->Some_0),
        _=>{}
    }
}

#[verifier::rlimit(10)]
proof fn determined(s:St,p:Proof,r:Thm,w:Thm)
    requires trace::inference_result(s,compact::rule(p),r),trace::inference_result(s,compact::rule(p),w)
    ensures r==w
{ match p { Proof::Refl(..) | Proof::Assume(..) | Proof::Beta(..) | Proof::Abs(..) |
    Proof::MkComb(..) | Proof::Trans(..) | Proof::EqMp(..) | Proof::Deduct(..) | Proof::Inst(..) | Proof::InstType(..) => {} } }

pub proof fn infer_result(s:State,p:Proof,r:Thm)
    requires trace::inference_result(kernel(s),compact::rule(p),r)
    ensures infer(s,p) matches Some((k,i)) &&
        k==(State {history:k.history,..s}) && kernel(k)==add_th(kernel(s),r) && i==kernel(s).ths.len()
{
    let l=compact::rule(p);
    assert(exists|a:Thm| #[trigger] trace::inference_result(kernel(s),l,a));
    let a=choose|a:Thm| #[trigger] trace::inference_result(kernel(s),l,a);
    determined(kernel(s),p,r,a);
    assert(trace::step(kernel(s),l)==Some(add_th(kernel(s),r))) by {match p { Proof::Refl(..) | Proof::Assume(..) | Proof::Beta(..) | Proof::Abs(..) | Proof::MkComb(..) | Proof::Trans(..) | Proof::EqMp(..) | Proof::Deduct(..) | Proof::Inst(..) | Proof::InstType(..) => {} }}
    append_replays(s,Record::Prove(p));
}

proof fn source_result(s:St,p:Proof)
    requires compact::step(s,Record::Prove(p)) is Some
    ensures compact::step(s,Record::Prove(p)) matches Some(k) &&
        k.ths.len()>0 && k==add_th(s,k.ths.last()) && trace::inference_result(s,compact::rule(p),k.ths.last())
{ match p { _=>{} } }

#[verifier::rlimit(15)]
proof fn unary_line(s:State,u:St,p:Proof,T:Theory,use_rule:eval::UseRule,find:eval::FindRule,fuel:nat)
    requires matches_state(s,u),signature(u,T),compact::step(u,Record::Prove(p)) is Some,
        p is Assume || p is Refl || p is Beta,fuel>=2,
        forall|i:int|0<=i<u.tms.len() ==> fine(T,#[trigger] u.tms[i])
    ensures full::line(s,command(Record::Prove(p)),|s:State,g:goals::Goal|eval::expression(s,g,use_rule,find,fuel),fuel)
        matches Some(k) && matches_state(k,compact::step(u,Record::Prove(p))->Some_0)
{
    hide(eval::expression); hide(eval::from_symbol); hide(full::line); hide(terms::term); hide(terms::ty);
    hide(infer); hide(kernel); hide(compact::replay); hide(save_term); hide(save_type);
    hide(push_type); hide(push_term); hide(append);
    let (op,i)=match p {
        Proof::Refl(i) => (b'r',i),
        Proof::Assume(i) => (b'u',i),
        Proof::Beta(i) => (b'b',i),
        _ => arbitrary(),
    };
    let w=compact::step(u,Record::Prove(p))->Some_0;
    let r=w.ths.last();
    source_result(u,p);
    let t=u.tms[i as int];
    let (x,y)=(sym(op,0),sym(b'%',i));
    let a=State {input:cursor::start(seq![x,y]),..s};
    let b=State {input:cursor::start(seq![y]),..s};
    let c=State {input:cursor::start(seq![]),..s};
    assert(seq![x,y] =~= seq![x]+seq![y]);
    read_one(a,x,seq![y],fuel);
    call_ordinary(a,x.op,x.number,seq![y],use_rule,find,fuel);
    assert(seq![y] =~= seq![y]+Seq::<Symbol>::empty());
    term_ref(b,i,seq![],fuel);
    history_same(c,s);
    save_term_total(c,t,T);
    let (q,j)=save_term(c,t)->Some_0;
    let pp=match p { Proof::Assume(_) => Proof::Assume(j),Proof::Refl(_)=>Proof::Refl(j), _=>Proof::Beta(j) };
    infer_result(q,pp,r);
    let (k,h)=infer(q,pp)->Some_0;
    assert(k.input==cursor::start(seq![]) && h==u.ths.len());
    assert(cursor::finished(k.macros,k.input));
    if p is Beta {type_same(T,*t->Comb_0);type_same(T,*t->Comb_1);}
    let res=match p {
        Proof::Refl(_) => derived::refl(c,t),
        Proof::Assume(_) => derived::assume(c,t),
        _=>derived::beta(c,t),
    };
    assert(res==Some((k,h)));
    let sub=|s:State,g:goals::Goal|eval::expression(s,g,use_rule,find,(fuel-1) as nat);
    assert(eval::ordinary(b,x,goals::Goal::Any,sub,fuel)==res);
    assert(eval::expression(a,goals::Goal::Any,use_rule,find,fuel)==Some((k,h)));
    identity_push(u.ths.len());
    history_same(number_thm(k,h),k);
    assert(matches_state(number_thm(k,h),w));
    let run=|s:State,g:goals::Goal|eval::expression(s,g,use_rule,find,fuel);
    finished_proof(s,w,proof_tokens(p),run,fuel);
}

#[verifier::rlimit(15)]
proof fn binary_line(s:State,u:St,p:Proof,use_rule:eval::UseRule,find:eval::FindRule,fuel:nat)
    requires matches_state(s,u),compact::step(u,Record::Prove(p)) is Some,
        p is MkComb || p is Trans || p is EqMp || p is Deduct,fuel>=2
    ensures full::line(s,command(Record::Prove(p)),|s:State,g:goals::Goal|eval::expression(s,g,use_rule,find,fuel),fuel)
        matches Some(k) && matches_state(k,compact::step(u,Record::Prove(p))->Some_0)
{
    hide(eval::expression); hide(eval::from_symbol); hide(full::line); hide(terms::term); hide(terms::ty);
    hide(infer); hide(kernel); hide(compact::replay); hide(save_term); hide(save_type);
    hide(push_type); hide(push_term); hide(append);
    let (op,i,j)=match p {
        Proof::MkComb(i,j) => (b'e',i,j),
        Proof::Trans(i,j) => (b'v',i,j),
        Proof::EqMp(i,j) => (b'q',i,j),
        Proof::Deduct(i,j) => (b'z',i,j),
        _ => arbitrary(),
    };
    source_result(u,p);
    let w=compact::step(u,Record::Prove(p))->Some_0;
    let r=w.ths.last();
    let (x,y,z)=(sym(op,0),sym(b'#',i),sym(b'#',j));
    let a=State {input:cursor::start(seq![x,y,z]),..s};
    let b=State {input:cursor::start(seq![y,z]),..s};
    let c=State {input:cursor::start(seq![z]),..s};
    let d=State {input:cursor::start(seq![]),..s};
    assert(seq![x,y,z] =~= seq![x]+seq![y,z]);
    read_one(a,x,seq![y,z],fuel);
    call_ordinary(a,x.op,x.number,seq![y,z],use_rule,find,fuel);
    assert(seq![y,z] =~= seq![y]+seq![z]);
    assert(s.thms[i as int]==i && s.thms[j as int]==j);
    thm_ref(b,i,seq![z],goals::Goal::Any,use_rule,find,(fuel-1) as nat);
    assert(seq![z] =~= seq![z]+Seq::<Symbol>::empty());
    let first=u.ths[i as int].c;
    let (sc,g)=match p {
        Proof::Trans(..) => (c,goals::Goal::Left(eq_r(first))),
        Proof::EqMp(..) => (c,goals::Goal::Whole(eq_l(first))),
        Proof::Deduct(..) => (State{scope:s.scope.push(first),..c},goals::Goal::Any),
        _ => (c,goals::Goal::Any),
    };
    history_same(c,s);
    thm_ref(sc,j,seq![],g,use_rule,find,(fuel-1) as nat);
    history_same(d,s);
    infer_result(d,p,r);
    let (k,h)=infer(d,p)->Some_0;
    let sub=|s:State,g:goals::Goal|eval::expression(s,g,use_rule,find,(fuel-1) as nat);
    assert(eval::ordinary(b,x,goals::Goal::Any,sub,fuel)==Some((k,h)));
    assert(eval::expression(a,goals::Goal::Any,use_rule,find,fuel)==Some((note(k,h),h)));
    assert(cursor::finished(note(k,h).macros,note(k,h).input));
    identity_push(u.ths.len());
    history_same(number_thm(note(k,h),h),k);
    assert(matches_state(number_thm(note(k,h),h),w));
    let run=|s:State,g:goals::Goal|eval::expression(s,g,use_rule,find,fuel);
    finished_proof(s,w,proof_tokens(p),run,fuel);
}

pub open spec fn values<A>(ps:Seq<(nat,nat)>,table:Seq<A>) -> Seq<(A,A)> {
    ps.map_values(|x:(nat,nat)| (table[x.0 as int],table[x.1 as int]))
}

pub open spec fn accessible(ps:Seq<(nat,nat)>,n:nat) -> bool {
    forall|i:int|0<=i<ps.len() ==> (#[trigger] ps[i]).0<n && ps[i].1<n
}

proof fn operand_head(op:u8,ps:Seq<(nat,nat)>)
    requires ps.len()>0
    ensures operands(op,ps)==seq![sym(op,ps[0].0),sym(op,ps[0].1)]+operands(op,ps.skip(1))
{
    let f=|p:(nat,nat)| seq![sym(op,p.0),sym(op,p.1)];
    assert(ps.map_values(f).drop_first() =~= ps.skip(1).map_values(f));
}

pub open spec fn unique_keys<A>(ps:Seq<(A,A)>) -> bool {
    ps.map_values(|p:(A,A)|p.0).no_duplicates()
}

proof fn distinct_keys<A>(ps:Seq<(A,A)>,seen:Set<A>)
    requires unique_keys(ps),forall|j:int|0<=j<ps.len() ==> !seen.contains((#[trigger] ps[j]).0)
    ensures derived::distinct(ps,seen)==ps
    decreases ps.len()
{
    if ps.len()>0 {
        let tail=ps.skip(1);
        assert(tail.map_values(|p:(A,A)|p.0) =~= ps.map_values(|p:(A,A)|p.0).skip(1));
        assert forall|i:int|0<=i<tail.len() implies !seen.insert(ps[0].0).contains((#[trigger] tail[i]).0) by {
            assert(ps.map_values(|p:(A,A)|p.0)[i+1] != ps.map_values(|p:(A,A)|p.0)[0]);
        }
        distinct_keys(tail,seen.insert(ps[0].0));
        assert(seq![ps[0]]+tail =~= ps);
    }
}

proof fn read_term_pairs(s:State,ps:Seq<(nat,nat)>,fuel:nat)
    requires fuel>0,accessible(ps,s.terms.len()),s.input==cursor::start(operands(b'%',ps))
    ensures terms::pairs(s,ps.len(),|q:State|terms::term(q,fuel))==Some((State {input:cursor::start(seq![]),..s},values(ps,s.terms)))
    decreases ps.len()
{
    if ps.len()>0 {
        let (a,b)=ps[0];
        let (x,y)=(sym(b'%',a),sym(b'%',b));
        let tail=ps.skip(1); let rest=operands(b'%',tail);
        operand_head(b'%',ps);
        assert(operands(b'%',ps) =~= seq![x]+(seq![y]+rest));
        term_ref(s,a,seq![y]+rest,fuel);
        let q=State{input:cursor::start(seq![y]+rest),..s};
        term_ref(q,b,rest,fuel);
        let k=State{input:cursor::start(rest),..s};
        assert forall|j:int|0<=j<tail.len() implies (#[trigger] tail[j]).0<s.terms.len() && tail[j].1<s.terms.len() by {assert(tail[j]==ps[j+1]);}
        read_term_pairs(k,tail,fuel);
        assert(values(ps,s.terms) =~= seq![(s.terms[a as int],s.terms[b as int])]+values(tail,s.terms));
    } else {assert(operands(b'%',ps)=~=Seq::<Symbol>::empty());}
}

#[verifier::rlimit(15)]
proof fn indices_term(s:State,ps:Seq<(Tm,Tm)>,T:Theory)
    requires signature(kernel(s),T),
        forall|i:int|0<=i<ps.len() ==> fine(T,(#[trigger] ps[i]).0) && fine(T,ps[i].1)
    ensures derived::indices(s,ps,|s:State,t:Tm|save_term(s,t)) matches Some((k,ids)) &&
        saved(s,k) && accessible(ids,kernel(k).tms.len()) && values(ids,kernel(k).tms)==ps
    decreases ps.len()
{
    hide(kernel); hide(save_term); hide(compact::replay);
    if ps.len()>0 {
        let (x,y)=ps[0];
        save_term_total(s,x,T);
        let (q,i)=save_term(s,x)->Some_0;
        save_term_total(q,y,T);
        let (k,j)=save_term(q,y)->Some_0;
        saved_trans(s,q,k);
        let tail=ps.skip(1);
        assert forall|m:int|0<=m<tail.len() implies fine(T,(#[trigger] tail[m]).0) && fine(T,tail[m].1) by { assert(tail[m]==ps[m+1]); }
        indices_term(k,tail,T);
        let (l,ids)=derived::indices(k,tail,|s:State,t:Tm|save_term(s,t))->Some_0;
        saved_trans(s,k,l);
        let result=seq![(i,j)]+ids;
        assert forall|a:int|0<=a<result.len() implies
            (#[trigger] result[a]).0<kernel(l).tms.len() && result[a].1<kernel(l).tms.len()
            && kernel(l).tms[result[a].0 as int]==ps[a].0 && kernel(l).tms[result[a].1 as int]==ps[a].1 by {
            if a>0 { assert(result[a]==ids[a-1]); assert(values(ids,kernel(l).tms)[a-1]==tail[a-1]); }
        }
        assert(values(result,kernel(l).tms) =~= ps);
    }
}

proof fn read_ty_pairs(s:State,ps:Seq<(nat,nat)>,fuel:nat)
    requires fuel>0,accessible(ps,s.types.len()),s.input==cursor::start(operands(b'&',ps))
    ensures terms::pairs(s,ps.len(),|q:State|terms::ty(q,fuel))==Some((State {input:cursor::start(seq![]),..s},values(ps,s.types)))
    decreases ps.len()
{
    if ps.len()>0 {
        let (a,b)=ps[0];
        let (x,y)=(sym(b'&',a),sym(b'&',b));
        let tail=ps.skip(1); let rest=operands(b'&',tail);
        operand_head(b'&',ps);
        assert(operands(b'&',ps) =~= seq![x]+(seq![y]+rest));
        type_ref(s,a,seq![y]+rest,fuel);
        let q=State{input:cursor::start(seq![y]+rest),..s};
        type_ref(q,b,rest,fuel);
        let k=State{input:cursor::start(rest),..s};
        assert forall|j:int|0<=j<tail.len() implies (#[trigger] tail[j]).0<s.types.len() && tail[j].1<s.types.len() by {assert(tail[j]==ps[j+1]);}
        read_ty_pairs(k,tail,fuel);
        assert(values(ps,s.types) =~= seq![(s.types[a as int],s.types[b as int])]+values(tail,s.types));
    } else {assert(operands(b'&',ps)=~=Seq::<Symbol>::empty());}
}

#[verifier::rlimit(15)]
proof fn indices_ty(s:State,ps:Seq<(Ty,Ty)>,T:Theory)
    requires signature(kernel(s),T),
        forall|i:int|0<=i<ps.len() ==> hol::is_type(T,(#[trigger] ps[i]).0) && hol::is_type(T,ps[i].1)
    ensures derived::indices(s,ps,|s:State,t:Ty|save_type(s,t)) matches Some((k,ids)) &&
        saved(s,k) && accessible(ids,kernel(k).tys.len()) && values(ids,kernel(k).tys)==ps
    decreases ps.len()
{
    hide(kernel); hide(save_type); hide(compact::replay);
    if ps.len()>0 {
        let (x,y)=ps[0];
        save_type_total(s,x,T);
        let (q,i)=save_type(s,x)->Some_0;
        save_type_total(q,y,T);
        let (k,j)=save_type(q,y)->Some_0;
        saved_trans(s,q,k);
        let tail=ps.skip(1);
        assert forall|m:int|0<=m<tail.len() implies hol::is_type(T,(#[trigger] tail[m]).0) && hol::is_type(T,tail[m].1) by { assert(tail[m]==ps[m+1]); }
        indices_ty(k,tail,T);
        let (l,ids)=derived::indices(k,tail,|s:State,t:Ty|save_type(s,t))->Some_0;
        saved_trans(s,k,l);
        let result=seq![(i,j)]+ids;
        assert forall|a:int|0<=a<result.len() implies
            (#[trigger] result[a]).0<kernel(l).tys.len() && result[a].1<kernel(l).tys.len()
            && kernel(l).tys[result[a].0 as int]==ps[a].0 && kernel(l).tys[result[a].1 as int]==ps[a].1 by {
            if a>0 { assert(result[a]==ids[a-1]); assert(values(ids,kernel(l).tys)[a-1]==tail[a-1]); }
        }
        assert(values(result,kernel(l).tys) =~= ps);
    }
}

#[verifier::rlimit(15)]
proof fn abstraction_line(s:State,u:St,v:nat,i:nat,T:Theory,use_rule:eval::UseRule,find:eval::FindRule,fuel:nat)
    requires matches_state(s,u),signature(u,T),compact::step(u,Record::Prove(Proof::Abs(v,i))) is Some,fuel>=2,
        forall|j:int| 0<=j<u.tms.len() ==> fine(T,#[trigger] u.tms[j])
    ensures full::line(s,command(Record::Prove(Proof::Abs(v,i))),|s:State,g:goals::Goal|eval::expression(s,g,use_rule,find,fuel),fuel)
        matches Some(k) && matches_state(k,compact::step(u,Record::Prove(Proof::Abs(v,i)))->Some_0)
{
    hide(eval::expression); hide(eval::from_symbol); hide(full::line); hide(terms::term); hide(terms::ty);
    hide(infer); hide(kernel); hide(compact::replay); hide(save_term); hide(save_type);
    hide(push_type); hide(push_term); hide(append);
    let p=Proof::Abs(v,i);
    source_result(u,p);
    let r=compact::step(u,Record::Prove(p))->Some_0.ths.last();
    let (x,y,z)=(sym(b'f',0),sym(b'%',v),sym(b'#',i));
    let a=State {input:cursor::start(seq![x,y,z]),..s};
    let b=State {input:cursor::start(seq![y,z]),..s};
    let c=State {input:cursor::start(seq![z]),..s};
    let d=State {input:cursor::start(seq![]),..s};
    assert(seq![x,y,z] =~= seq![x]+seq![y,z]);
    read_one(a,x,seq![y,z],fuel);
    call_ordinary(a,x.op,x.number,seq![y,z],use_rule,find,fuel);
    assert(seq![y,z] =~= seq![y]+seq![z]);
    term_ref(b,v,seq![z],fuel);
    assert(seq![z] =~= seq![z]+Seq::<Symbol>::empty());
    assert(s.thms[i as int]==i);
    thm_ref(c,i,seq![],goals::Goal::Any,use_rule,find,(fuel-1) as nat);
    let t=u.tms[v as int];
    history_same(d,s);
    save_term_total(d,t,T);
    let (q,j)=save_term(d,t)->Some_0;
    infer_result(q,Proof::Abs(j,i),r);
    let (k,h)=infer(q,Proof::Abs(j,i))->Some_0;
    let sub=|s:State,g:goals::Goal|eval::expression(s,g,use_rule,find,(fuel-1) as nat);
    assert(eval::abs_goal(b,goals::Goal::Any,fuel)==Some((c,(t,goals::Goal::Any)))) by {};
    assert(eval::ordinary(b,x,goals::Goal::Any,sub,fuel)==Some((k,h)));
    assert(eval::expression(a,goals::Goal::Any,use_rule,find,fuel)==Some((note(k,h),h)));
    assert(cursor::finished(note(k,h).macros,note(k,h).input));
    history_same(number_thm(note(k,h),h),k);
    identity_push(u.ths.len());
    assert(matches_state(number_thm(note(k,h),h),compact::step(u,Record::Prove(p))->Some_0));
    let run=|s:State,g:goals::Goal|eval::expression(s,g,use_rule,find,fuel);
    finished_proof(s,compact::step(u,Record::Prove(p))->Some_0,proof_tokens(p),run,fuel);
}

#[verifier::rlimit(15)]
proof fn inst_line(s:State,u:St,i:nat,ps:Seq<(nat,nat)>,T:Theory,use_rule:eval::UseRule,find:eval::FindRule,fuel:nat)
    requires matches_state(s,u),signature(u,T),compact::step(u,Record::Prove(Proof::Inst(i,ps))) is Some,
        fuel>=2,
        forall|j:int|0<=j<u.tms.len() ==> fine(T,#[trigger] u.tms[j])
    ensures full::line(s,command_in(u,Record::Prove(Proof::Inst(i,ps))),|s:State,g:goals::Goal|eval::expression(s,g,use_rule,find,fuel),fuel)
        matches Some(k) && matches_state(k,compact::step(u,Record::Prove(Proof::Inst(i,ps)))->Some_0)
{
    hide(eval::expression); hide(eval::from_symbol); hide(full::line); hide(terms::term); hide(terms::ty);
    hide(infer); hide(kernel); hide(compact::replay); hide(save_term); hide(save_type);
    hide(push_type); hide(push_term); hide(append);
    let p=Proof::Inst(i,ps);
    source_result(u,p);
    let r=compact::step(u,Record::Prove(p))->Some_0.ths.last();
    let record=Record::Prove(p);
    let op=if ordered(u,record) {b'o'} else {b's'};
    let (x,y,rest)=(sym(op,ps.len()),sym(b'#',i),operands(b'%',ps));
    let text=command_in(u,record)->Proof_0;
    let a=State {input:cursor::start(text),..s};
    let b=State {input:cursor::start(seq![y]+rest),..s};
    let c=State {input:cursor::start(rest),..s};
    let d=State {input:cursor::start(seq![]),..s};
    assert(text =~= seq![x]+(seq![y]+rest));
    read_one(a,x,seq![y]+rest,fuel);
    call_ordinary(a,x.op,x.number,seq![y]+rest,use_rule,find,fuel);
    assert(s.thms[i as int]==i);
    thm_ref(b,i,rest,goals::Goal::Any,use_rule,find,(fuel-1) as nat);
    read_term_pairs(c,ps,fuel);
    let vs=values(ps,u.tms);
    if op==b's' {
        assert(vs.map_values(|p:(Tm,Tm)|p.0) =~= ps.map_values(|p:(nat,nat)|u.tms[p.0 as int]));
        distinct_keys(vs,Set::empty());
    }
    assert forall|j:int|0<=j<vs.len() implies fine(T,(#[trigger] vs[j]).0) && fine(T,vs[j].1) by {
        assert(ps[j].0<u.tms.len() && ps[j].1<u.tms.len());
    }
    history_same(d,s);
    indices_term(d,vs,T);
    let (q,ids)=derived::indices(d,vs,|s:State,t:Tm|save_term(s,t))->Some_0;

    let original=ps.map_values(|z:(nat,nat)| (u.tms[z.1 as int],u.tms[z.0 as int]));
    let target=ids.map_values(|z:(nat,nat)| (kernel(q).tms[z.1 as int],kernel(q).tms[z.0 as int]));
    assert forall|j:int|0<=j<vs.len() implies (#[trigger] vs[j]).0 is Var && type_of(vs[j].0)==type_of(vs[j].1) by {
        assert(original[j].1 is Var && type_of(original[j].0)==original[j].1->Var_1);
    }
    assert(original =~= target) by {
        assert forall|j:int| 0<=j<ids.len() implies target[j]==original[j] by {assert(values(ids,kernel(q).tms)[j]==vs[j]);}
    }
    infer_result(q,Proof::Inst(i,ids),r);
    let (k,h)=infer(q,Proof::Inst(i,ids))->Some_0;
    assert(derived::ordered_inst(d,i,vs)==Some((k,h)));
    if op==b's' { assert(derived::inst(d,i,vs)==Some((k,h))); }
    let sub=|s:State,g:goals::Goal|eval::expression(s,g,use_rule,find,(fuel-1) as nat);
    assert(eval::ordinary(b,x,goals::Goal::Any,sub,fuel)==Some((k,h)));
    assert(eval::expression(a,goals::Goal::Any,use_rule,find,fuel)==Some((note(k,h),h)));
    assert(cursor::finished(note(k,h).macros,note(k,h).input));
    history_same(number_thm(note(k,h),h),k);
    identity_push(u.ths.len());
    assert(matches_state(number_thm(note(k,h),h),compact::step(u,Record::Prove(p))->Some_0));
    let run=|s:State,g:goals::Goal|eval::expression(s,g,use_rule,find,fuel);
    finished_proof(s,compact::step(u,Record::Prove(p))->Some_0,text,run,fuel);
}

#[verifier::rlimit(15)]
proof fn inst_type_line(s:State,u:St,i:nat,ps:Seq<(nat,nat)>,T:Theory,use_rule:eval::UseRule,find:eval::FindRule,fuel:nat)
    requires matches_state(s,u),signature(u,T),compact::step(u,Record::Prove(Proof::InstType(i,ps))) is Some,
        fuel>=2,
        forall|j:int|0<=j<u.tys.len() ==> hol::is_type(T,#[trigger] u.tys[j])
    ensures full::line(s,command(Record::Prove(Proof::InstType(i,ps))),|s:State,g:goals::Goal|eval::expression(s,g,use_rule,find,fuel),fuel)
        matches Some(k) && matches_state(k,compact::step(u,Record::Prove(Proof::InstType(i,ps)))->Some_0)
{
    hide(eval::expression); hide(eval::from_symbol); hide(full::line); hide(terms::term); hide(terms::ty);
    hide(infer); hide(kernel); hide(compact::replay); hide(save_term); hide(save_type);
    hide(push_type); hide(push_term); hide(append);
    let p=Proof::InstType(i,ps);
    source_result(u,p);
    let r=compact::step(u,Record::Prove(p))->Some_0.ths.last();
    let (x,y,rest)=(sym(b't',ps.len()),sym(b'#',i),operands(b'&',ps));
    let a=State {input:cursor::start(proof_tokens(p)),..s};
    let b=State {input:cursor::start(seq![y]+rest),..s};
    let c=State {input:cursor::start(rest),..s};
    let d=State {input:cursor::start(seq![]),..s};
    assert(proof_tokens(p) =~= seq![x]+(seq![y]+rest));
    read_one(a,x,seq![y]+rest,fuel);
    call_ordinary(a,x.op,x.number,seq![y]+rest,use_rule,find,fuel);
    assert(s.thms[i as int]==i);
    thm_ref(b,i,rest,goals::Goal::Any,use_rule,find,(fuel-1) as nat);
    read_ty_pairs(c,ps,fuel);
    let vs=values(ps,u.tys);
    let kept=derived::distinct(vs,Set::empty());
    duplicates::members(vs,Set::empty());
    assert forall|j:int|0<=j<vs.len() implies hol::is_type(T,(#[trigger] vs[j]).0) && hol::is_type(T,vs[j].1) by {
        assert(ps[j].0<u.tys.len() && ps[j].1<u.tys.len());
    }
    history_same(d,s);
    assert forall|j:int|0<=j<kept.len() implies hol::is_type(T,(#[trigger] kept[j]).0) && hol::is_type(T,kept[j].1) by {
        let l=choose|l:int|0<=l<vs.len() && vs[l]==kept[j];
    }
    assert forall|j:int|0<=j<vs.len() implies (#[trigger] vs[j]).0 is Var by {
        assert(u.tys[ps[j].0 as int] is Var);
    }
    duplicates::same_lookup(vs);
    indices_ty(d,kept,T);
    let (q,ids)=derived::indices(d,kept,|s:State,t:Ty|save_type(s,t))->Some_0;

    let original=ps.map_values(|z:(nat,nat)| (u.tys[z.1 as int],u.tys[z.0 as int]->Var_0));
    let target=ids.map_values(|z:(nat,nat)| (kernel(q).tys[z.1 as int],kernel(q).tys[z.0 as int]->Var_0));
    assert forall|j:int|0<=j<ids.len() implies (#[trigger] ids[j]).0<kernel(q).tys.len() && ids[j].1<kernel(q).tys.len() && kernel(q).tys[ids[j].0 as int] is Var by {
        assert(values(ids,kernel(q).tys)[j]==kept[j]);
        let i=choose|i:int| 0<=i<vs.len() && vs[i]==kept[j];
        assert(vs[i].0 is Var);
    }
    assert(original =~= duplicates::substitutions(vs));
    assert(target =~= duplicates::substitutions(kept)) by {
        assert forall|j:int| 0<=j<ids.len() implies target[j]==duplicates::substitutions(kept)[j] by {
            assert(values(ids,kernel(q).tys)[j]==kept[j]);
        }
    }
    let source=u.ths[i as int];
    duplicates::same_inst(original,target,size(source.c),seq![],source.c);
    assert forall|j:int|0<=j<source.hyps.len() implies #[trigger] inst_top(target,source.hyps[j])==inst_top(original,source.hyps[j]) by {
        duplicates::same_inst(original,target,size(source.hyps[j]),seq![],source.hyps[j]);
    }
    assert(source.hyps.map_values(|h:Tm|inst_top(target,h)->Ok_0) =~= source.hyps.map_values(|h:Tm|inst_top(original,h)->Ok_0));
    infer_result(q,Proof::InstType(i,ids),r);
    let (k,h)=infer(q,Proof::InstType(i,ids))->Some_0;
    assert(derived::inst_type(d,i,vs)==Some((k,h)));
    let sub=|s:State,g:goals::Goal|eval::expression(s,g,use_rule,find,(fuel-1) as nat);
    assert(eval::ordinary(b,x,goals::Goal::Any,sub,fuel)==Some((k,h)));
    assert(eval::expression(a,goals::Goal::Any,use_rule,find,fuel)==Some((note(k,h),h)));
    assert(cursor::finished(note(k,h).macros,note(k,h).input));
    history_same(number_thm(note(k,h),h),k);
    identity_push(u.ths.len());
    assert(matches_state(number_thm(note(k,h),h),compact::step(u,Record::Prove(p))->Some_0));
    let run=|s:State,g:goals::Goal|eval::expression(s,g,use_rule,find,fuel);
    finished_proof(s,compact::step(u,Record::Prove(p))->Some_0,proof_tokens(p),run,fuel);
}

proof fn history_same(a:State,b:State)
    requires a.history==b.history
    ensures kernel(a)==kernel(b)
{}

proof fn finished_proof(s:State,u:St,text:Symbols,run:eval::Run,fuel:nat)
    requires run(State{input:cursor::start(text),..s},goals::Goal::Any) matches Some((k,i)) &&
        cursor::finished(k.macros,k.input) && matches_state(number_thm(k,i),u)
    ensures full::line(s,Command::Proof(text),run,fuel) matches Some(k) && matches_state(k,u)
{}

#[verifier::rlimit(15)]
proof fn call_ordinary(s:State,op:u8,n:nat,tail:Symbols,use_rule:eval::UseRule,find:eval::FindRule,fuel:nat)
    requires fuel>0,op!=b'!',op!=b'?',op!=b'.',op!=b'*',op!=b';',op!=b',',!eval::family_op(op),
        s.input==cursor::start(seq![sym(op,n)]+tail)
    ensures eval::expression(s,goals::Goal::Any,use_rule,find,fuel)==
        and_then(eval::ordinary(State { input:cursor::start(tail),..s },sym(op,n),goals::Goal::Any,
            |s:State,g:goals::Goal|eval::expression(s,g,use_rule,find,(fuel-1) as nat),fuel),
            |s:State,i:nat|Some((if eval::noted(op) {note(s,i)} else {s},i)))
{
    hide(eval::ordinary); hide(eval::enter); hide(note);
    hide(kernel); hide(compact::lemma::family); hide(compact::lemma::find);
    hide(eval::expression);
    read_one(s,sym(op,n),tail,fuel);
    let k=State {input:cursor::start(tail),..s};
    let run=|s:State,g:goals::Goal|eval::expression(s,g,use_rule,find,(fuel-1) as nat);
    let res=eval::ordinary(k,sym(op,n),goals::Goal::Any,run,fuel);
    assert forall|other:eval::Run|
        #[trigger] eval::ordinary(k,sym(op,n),goals::Goal::Any,other,fuel)!=res implies
        exists|a:State,g:goals::Goal| #[trigger] other(a,g)!=run(a,g) by {
        if !(exists|a:State,g:goals::Goal| #[trigger] other(a,g)!=run(a,g)) {assert(other =~= run);}
    }
    assert(eval::expression(s,goals::Goal::Any,use_rule,find,fuel)==eval::from_symbol(k,sym(op,n),goals::Goal::Any,use_rule,find,fuel)) by {reveal_with_fuel(eval::expression,2);}
    assert(eval::from_symbol(k,sym(op,n),goals::Goal::Any,use_rule,find,fuel)==
        and_then(res,|s:State,i:nat| Some((if eval::noted(op) {note(s,i)} else {s},i)))) by {
        assert(fuel!=0);
        assert(sym(op,n).op==op && goals::exact(goals::Goal::Any)==goals::Goal::Any);
        reveal_with_fuel(eval::from_symbol,4);
        reveal_with_fuel(eval::expression,4);
        match res { Some(_) => {}, None=>{} }
    }
}

proof fn one_line(s:State,u:St,r:Record,ds:Seq<hol::Decl>,use_rule:eval::UseRule,find:eval::FindRule,fuel:nat)
    requires matches_state(s,u),good(u,ds),compact::step(u,r) is Some,fuel>=2
    ensures full::line(s,command_in(u,r),|s:State,g:goals::Goal|eval::expression(s,g,use_rule,find,fuel),fuel)
        matches Some(k) && matches_state(k,compact::step(u,r)->Some_0)
{
    let run=|s:State,g:goals::Goal|eval::expression(s,g,use_rule,find,fuel);
    let T=hol::theory_of(ds);
    match r {
        Record::TyVar(..) | Record::TyApp(..) => types_line(s,u,r,T,run,fuel),
        Record::Const(..) | Record::Var(..) => atoms_line(s,u,r,T,run,fuel),
        Record::App(..) | Record::Abs(..) => compound_eval(s,u,r,use_rule,find,fuel),
        Record::Prove(p) => match p {
            Proof::Refl(..) | Proof::Assume(..) | Proof::Beta(..) => unary_line(s,u,p,T,use_rule,find,fuel),
            Proof::Abs(v,i) => abstraction_line(s,u,v,i,T,use_rule,find,fuel),
            Proof::Inst(i,ps) => inst_line(s,u,i,ps,T,use_rule,find,fuel),
            Proof::InstType(i,ps) => inst_type_line(s,u,i,ps,T,use_rule,find,fuel),
            _=> binary_line(s,u,p,use_rule,find,fuel),
        },
        _=>declaration_line(s,u,r,T,run,fuel),
    }
}

proof fn run_commands(rs:Seq<Record>,use_rule:eval::UseRule,find:eval::FindRule,fuel:nat)
    requires compact::replay(rs) is Some,fuel>=2
    ensures full::commands(file(rs).commands,0,use_rule,find,fuel) matches Some(k) && matches_state(k,compact::replay(rs)->Some_0)
    decreases rs.len()
{
    if rs.len()==0 {
        assert(Seq::new(0,|i:int|i as nat) =~= Seq::<nat>::empty());
    } else {
        let prefix=rs.drop_last();
        let u=compact::replay(prefix)->Some_0;
        let ds=crate::conversion::compact_sound(prefix);
        run_commands(prefix,use_rule,find,fuel);
        let s=full::commands(file(prefix).commands,0,use_rule,find,fuel)->Some_0;
        one_line(s,u,rs.last(),ds,use_rule,find,fuel);
        assert(file(rs).commands.drop_last() =~= file(prefix).commands);
        assert(file(rs).commands.last()==command_in(u,rs.last()));
    }
}

/// The full evaluator reconstructs the ordinary named theorems and declarations
/// with two units of expression depth. Internal syntax tables can contain extra rows.
pub proof fn explicit_file_evaluates(rs:Seq<Record>)
    requires compact::replay(rs) is Some
    ensures full::evaluate(file(rs),2) matches Some(k) && matches_state(k,compact::replay(rs)->Some_0)
            && st_claims(kernel(k))==st_claims(compact::replay(rs)->Some_0)
{
    let use_rule=|s:State,op:u8,n:nat,g:goals::Goal,e:bool,r:eval::Run,from:eval::RunFrom,f:nat|
        compact::lemma::family(s,op,n,g,e,r,from,f);
    let find=|s:State,g:goals::Goal,r:eval::Run,from:eval::RunFrom,f:nat|compact::lemma::find(s,g,r,from,f);
    run_commands(rs,use_rule,find,2);
}

/// A v1 record file has a compact command file with exactly its declarations and named statements.
pub proof fn v1_has_full_compact_proof(v:Seq<Seq<u8>>)
    requires crate::v1::validate(v) is Some
    ensures ({
        let src=crate::v1::validate(v)->Some_0;
        let rs=compact::encode(crate::v1::decode(v)->Some_0.1);
        let f=file(rs);
        full::evaluate(f,2) matches Some(s) && matches_state(s,src) && st_claims(kernel(s))==st_claims(src) &&
            (compact::write::writable_file(f) ==> full::validates(compact::write::lines(f).flatten(),kernel(s)))
    })
{
    crate::conversion::v1_has_compact_proof(v);
    let rs=compact::encode(crate::v1::decode(v)->Some_0.1);
    explicit_file_evaluates(rs);
    let f=file(rs);
    if compact::write::writable_file(f) {
        crate::conversion::wire::file_round_trip(f);
        let k=full::evaluate(f,2)->Some_0;
        assert(exists|w:File,d:nat| #[trigger] wire::parses(compact::write::lines(f).flatten(),w)
            && (#[trigger] full::evaluate(w,d) matches Some(s) && kernel(s)==kernel(k)));
    }
}

}
