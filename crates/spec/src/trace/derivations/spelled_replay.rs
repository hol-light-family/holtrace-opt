//! Proof that replay keeps names printable, also where substitution renames a bound
//! variable. The claims of a trace can therefore be written.
use super::*;
use crate::trace::reach::*;

verus! {

pub open spec fn terms_spell(ts: Seq<Tm>) -> bool {
    forall|i:int| 0 <= i < ts.len() ==> spell_named(#[trigger] ts[i])
}

pub open spec fn theorem_spells(th: Thm) -> bool {
    terms_spell(th.hyps) && spell_named(th.c)
}

pub open spec fn tables_spell(s: St) -> bool {
    &&& forall|i:int| 0 <= i < s.tys.len() ==> spell_type(#[trigger] s.tys[i])
    &&& terms_spell(s.tms)
    &&& forall|i:int| 0 <= i < s.ths.len() ==> theorem_spells(#[trigger] s.ths[i])
    &&& forall|i:int| 0 <= i < s.tydefs.len() ==> theorem_spells((#[trigger] s.tydefs[i]).rth)
}

proof fn terms_tail(ts:Seq<Tm>)
    requires terms_spell(ts), ts.len()>0
    ensures terms_spell(ts.skip(1))
{
    assert forall|i:int| 0<=i<ts.skip(1).len() implies spell_named(#[trigger] ts.skip(1)[i]) by {
        assert(ts.skip(1)[i]==ts[i+1]);
    }
}

proof fn terms_cons(t:Tm,ts:Seq<Tm>)
    requires spell_named(t), terms_spell(ts)
    ensures terms_spell(seq![t]+ts)
{
    let v=seq![t]+ts;
    assert forall|i:int| 0<=i<v.len() implies spell_named(#[trigger] v[i]) by {
        if i>0 { assert(v[i]==ts[i-1]); }
    }
}

proof fn union_spells(a:Seq<Tm>,b:Seq<Tm>)
    requires terms_spell(a), terms_spell(b)
    ensures terms_spell(term_union(a,b))
    decreases a.len()+b.len()
{
    if a.len()>0 && b.len()>0 {
        terms_tail(a); terms_tail(b);
        let c=alphaorder(a[0],b[0]);
        if c==0 { union_spells(a.skip(1),b.skip(1)); terms_cons(a[0],term_union(a.skip(1),b.skip(1))); }
        else if c<0 { union_spells(a.skip(1),b); terms_cons(a[0],term_union(a.skip(1),b)); }
        else { union_spells(a,b.skip(1)); terms_cons(b[0],term_union(a,b.skip(1))); }
    }
}

proof fn remove_spells(x:Tm,a:Seq<Tm>)
    requires terms_spell(a)
    ensures terms_spell(term_remove(x,a))
    decreases a.len()
{
    if a.len()>0 {
        terms_tail(a);
        if alphaorder(x,a[0])>0 { remove_spells(x,a.skip(1)); terms_cons(a[0],term_remove(x,a.skip(1))); }
    }
}

proof fn image_spells(a:Seq<Tm>,b:Seq<Tm>)
    requires a.len()==b.len(), terms_spell(b)
    ensures terms_spell(term_image(a,b))
    decreases a.len()
{
    if a.len()>0 {
        terms_tail(b); image_spells(a.skip(1),b.skip(1));
        let rest=term_image(a.skip(1),b.skip(1));
        union_spells(seq![b[0]],rest);
        if b[0]==a[0] && rest==a.skip(1) {
            assert(a =~= seq![a[0]]+a.skip(1)); terms_cons(a[0],rest);
        }
    }
}

proof fn equality_spells(x:Tm,y:Tm)
    requires spell_named(x), spell_named(y)
    ensures spell_named(mk_eq(x,y))
{
    type_spelling(x);
    let a=type_of(x); spell_fun(a,bool_ty()); spell_fun(a,fun_ty(a,bool_ty()));
    reveal_with_fuel(spell_named,4);
}

proof fn primes_spell(n:Name,k:nat)
    requires spellable(n)
    ensures spellable(primes(n,k))
    decreases k
{
    if k>0 {
        let p=n.push(39u8);
        assert forall|i:int| 0<=i<p.len() implies 32<=#[trigger] p[i]<=126 by {
            if i<n.len() { assert(p[i]==n[i]); }
        }
        primes_spell(p,(k-1) as nat);
    }
}

proof fn variant_spells(f:spec_fn(Tm)->bool,n:Name,a:Ty)
    requires spellable(n)
    ensures spellable(variant(f,n,a))
{ primes_spell(n,choose|k:nat| is_variant_count(f,n,a,k)); }

spec fn spell_replacements(th:Subst) -> bool {
    forall|i:int| 0<=i<th.len() ==> spell_named((#[trigger] th[i]).0)
}

proof fn subst_spells(th:Subst,t:Tm)
    requires spell_named(t), spell_replacements(th)
    ensures spell_named(vsubst(th,t))
    decreases t
{
    match t {
        Tm::Var(..) => {
            lookup_in(th,t);
            if lookup(th,t)!=t {
                let i=choose|i:int| 0<=i<th.len() && th[i].1==t && lookup(th,t)==#[trigger] th[i].0;
                assert(spell_named(th[i].0));
            }
        },
        Tm::Const(..) => {},
        Tm::Comb(f,x) => { subst_spells(th,*f); subst_spells(th,*x); }
        Tm::Abs(n,a,b) => {
            let v=Tm::Var(n,a); let th1=without(th,v);
            assert forall|i:int| 0<=i<th1.len() implies spell_named((#[trigger] th1[i]).0) by {
                assert(th1.contains(th1[i])); filter_in(th,other_than(v),th1[i]);
                let j=choose|j:int| 0<=j<th.len() && th[j]==th1[i]; assert(spell_named(th[j].0));
            }
            subst_spells(th1,*b);
            let b1=vsubst(th1,*b);
            if th1.len()>0 && b1!=*b && captures(th1,v,*b) {
                let z=variant(free_in(b1),n,a); variant_spells(free_in(b1),n,a);
                let th2=seq![(Tm::Var(z,a),v)]+th1;
                assert forall|i:int| 0<=i<th2.len() implies spell_named((#[trigger] th2[i]).0) by {
                    if i>0 { assert(th2[i]==th1[i-1]); }
                }
                subst_spells(th2,*b);
            }
        }
    }
}

pub open spec fn spelled_type_pairs(th:TySubst) -> bool {
    forall|i:int| 0<=i<th.len() ==> spell_type((#[trigger] th[i]).0)
}

proof fn tylookup_spells(th:TySubst,n:Name)
    requires spellable(n), spelled_type_pairs(th)
    ensures spell_type(ty_lookup(th,n))
    decreases th.len()
{
    if th.len()>0 && th[0].1!=n {
        assert forall|i:int| 0<=i<th.skip(1).len() implies spell_type((#[trigger] th.skip(1)[i]).0) by {
            assert(th.skip(1)[i]==th[i+1]);
        }
        tylookup_spells(th.skip(1),n);
    }
}

proof fn tyinst_spells(th:TySubst,a:Ty)
    requires spell_type(a), spelled_type_pairs(th)
    ensures spell_type(type_subst(th,a))
    decreases a
{
    match a {
        Ty::Var(n) => tylookup_spells(th,n),
        Ty::App(_,args) => {
            let ys=type_subst(th,a)->App_1;
            assert forall|i:int| 0<=i<args.len() implies spell_type(#[trigger] ys[i]) by { tyinst_spells(th,args[i]); }
        }
    }
}

proof fn inst_spells(fuel:nat,env:Env,th:TySubst,t:Tm)
    requires spell_named(t), spelled_type_pairs(th)
    ensures inst(fuel,env,th,t) matches IRes::Ok(r) ==> spell_named(r)
    decreases fuel
{
    if fuel>0 {
        let f=(fuel-1) as nat;
        match t {
            Tm::Var(_,a) | Tm::Const(_,a) => tyinst_spells(th,a),
            Tm::Comb(g,x) => { inst_spells(f,env,th,*g); inst_spells(f,env,th,*x); }
            Tm::Abs(n,a,b) => {
                tyinst_spells(th,a); let a2=type_subst(th,a); let v2=Tm::Var(n,a2);
                let e=env.push((Tm::Var(n,a),v2)); inst_spells(f,e,th,*b);
                if inst(f,e,th,*b)==IRes::Clash(v2) {
                    let z=variant(inst_free(th,*b),n,a2); variant_spells(inst_free(th,*b),n,a2);
                    let ren=seq![(Tm::Var(z,a),Tm::Var(n,a))]; subst_spells(ren,*b);
                    inst_spells(f,env.push((Tm::Var(z,a),Tm::Var(z,a2))),th,vsubst(ren,*b));
                }
            }
        }
    }
}

proof fn inference_spells(s:St,l:Line,r:Thm)
    requires tables_spell(s), inference_result(s,l,r)
    ensures theorem_spells(r)
{
    match l {
        Line::Refl(i) => equality_spells(s.tms[i as int],s.tms[i as int]),
        Line::Assume(_) => {},
        Line::Beta(i) => {
            let t=s.tms[i as int]; reveal_with_fuel(spell_named,3); equality_spells(t,*(*t->Comb_0)->Abs_2);
        }
        Line::Trans(i,j) | Line::MkComb(i,j) | Line::EqMp(i,j) => {
            let a=s.ths[i as int]; let b=s.ths[j as int]; union_spells(a.hyps,b.hyps);
            reveal_with_fuel(spell_named,4);
            if l is MkComb { equality_spells(comb(eq_l(a.c),eq_l(b.c)),comb(eq_r(a.c),eq_r(b.c))); }
        }
        Line::Deduct(i,j) => {
            let a=s.ths[i as int]; let b=s.ths[j as int]; equality_spells(a.c,b.c);
            remove_spells(b.c,a.hyps); remove_spells(a.c,b.hyps);
            union_spells(term_remove(b.c,a.hyps),term_remove(a.c,b.hyps));
        }
        Line::AbsR(v,i) => {
            let x=s.tms[v as int]; let a=s.ths[i as int]; reveal_with_fuel(spell_named,3);
            equality_spells(abs(x->Var_0,x->Var_1,eq_l(a.c)),abs(x->Var_0,x->Var_1,eq_r(a.c)));
        }
        Line::Inst(i,ids) => {
            let a=s.ths[i as int];
            let th=ids.map_values(|q:(nat,nat)| (s.tms[q.1 as int],s.tms[q.0 as int]));
            assert forall|j:int| 0<=j<th.len() implies spell_named((#[trigger] th[j]).0) by {
                assert(ids[j].1<s.tms.len());
            }
            subst_spells(th,a.c); let m=a.hyps.map_values(|t:Tm| vsubst(th,t));
            assert forall|j:int| 0<=j<m.len() implies spell_named(#[trigger] m[j]) by { subst_spells(th,a.hyps[j]); }
            image_spells(a.hyps,m);
        }
        Line::InstType(i,ids) => {
            let a=s.ths[i as int];
            let th=ids.map_values(|q:(nat,nat)| (s.tys[q.1 as int],s.tys[q.0 as int]->Var_0));
            assert forall|j:int| 0<=j<th.len() implies spell_type((#[trigger] th[j]).0) by { assert(ids[j].1<s.tys.len()); }
            inst_spells(size(a.c),seq![],th,a.c);
            let m=a.hyps.map_values(|t:Tm| inst_top(th,t)->Ok_0);
            assert forall|j:int| 0<=j<m.len() implies spell_named(#[trigger] m[j]) by {
                let t=a.hyps[j]; assert(inst_top(th,t) is Ok); inst_spells(size(t),seq![],th,t);
            }
            image_spells(a.hyps,m);
        }
        _=>{}
    }
}

proof fn eqs_spell(n:Name,a:Name,r:Name,p:Tm,t:Ty,vs:Seq<Name>)
    requires spellable(n), spellable(a), spellable(r), spell_named(p), spell_type(t),
        forall|i:int| 0<=i<vs.len() ==> spellable(#[trigger] vs[i])
    ensures theorem_spells(tydef_thms(n,a,r,p,t,vs).ath), theorem_spells(tydef_thms(n,a,r,p,t,vs).rth)
{
    let ys=vs.map_values(|x:Name| Ty::Var(x)); let b=Ty::App(n,ys);
    assert forall|i:int| 0<=i<ys.len() implies spell_type(#[trigger] ys[i]) by { assert(spellable(vs[i])); }
    spell_fun(t,b); spell_fun(b,t);
    let ab=Tm::Const(a,fun_ty(t,b)); let rep=Tm::Const(r,fun_ty(b,t));
    let x=Tm::Var(n_a(),b); let y=Tm::Var(n_r(),t);
    names(); assert(n_a()[0]==97 && n_r()[0]==114);
    assert(spellable(n_a())); assert(spellable(n_r()));
    let lhs=comb(ab,comb(rep,x)); let rhs=comb(rep,comb(ab,y));
    assert(spell_named(lhs) && spell_named(rhs)) by { reveal_with_fuel(spell_named,4); }
    equality_spells(lhs,x); equality_spells(rhs,y); equality_spells(comb(p,y),mk_eq(rhs,y));
}

proof fn step_spells(s:St,l:Line)
    requires tables_spell(s), writable_proof_line(l), step(s,l) is Some
    ensures tables_spell(step(s,l)->Some_0)
{
    let u=step(s,l)->Some_0;
    match l {
        Line::TyVar(_) => { assert(tables_spell(u)); },
        Line::TyApp(n,ids) => {
            let args=ids.map_values(|i:nat| s.tys[i as int]);
            assert forall|i:int| 0<=i<args.len() implies spell_type(#[trigger] args[i]) by { assert(ids[i]<s.tys.len()); }
            assert(tables_spell(u));
        }
        Line::Var(_,_) | Line::Const(_,_) | Line::Comb(..) | Line::Abs(..) => { assert(tables_spell(u)); },
        Line::Axiom(_) => { assert(tables_spell(u)); },
        Line::Def(n,i) => {
            let t=s.tms[i as int]; let rhs=eq_r(t); let lhs=eq_l(t);
            assert(spell_named(lhs) && spell_named(rhs)) by { reveal_with_fuel(spell_named,3); }
            equality_spells(Tm::Const(n,lhs->Var_1),rhs);
            assert(tables_spell(u));
        }
        Line::TyDef(y,p,i,n,a,r,vs) => {
            let raw=seq![n,a,r]+vs;
            assert(raw[0]==n && raw[1]==a && raw[2]==r);
            assert(spellable(n) && spellable(a) && spellable(r));
            assert forall|j:int| 0<=j<vs.len() implies spellable(#[trigger] vs[j]) by { assert(raw[j+3]==vs[j]); }
            let h=s.ths[i as int]; let ty=s.tys[y as int];
            eqs_spell(n,a,r,s.tms[p as int],ty,vs);
            assert(tables_spell(u));
        }
        Line::TyDef2(_) | Line::Claim(_) | Line::Name(..) => { assert(tables_spell(u)); },
        _ => {
            let r=choose|r:Thm| #[trigger] inference_result(s,l,r);
            inference_spells(s,l,r);
            assert(tables_spell(u));
        }
    }
}

/// Replayed theorem statements have printable names even after capture-avoiding substitution.
pub proof fn replay_spelling(t:Trace)
    requires replay(t) is Some, written(seq![],t)
    ensures tables_spell(replay(t)->Some_0),
        forall|i:int| 0<=i<replay(t)->Some_0.ths.len() ==> spell_named((#[trigger] replay(t)->Some_0.ths[i]).c),
        forall|i:int,j:int| 0<=i<replay(t)->Some_0.ths.len() && 0<=j<replay(t)->Some_0.ths[i].hyps.len()
            ==> spell_named(#[trigger] replay(t)->Some_0.ths[i].hyps[j])
    decreases t.len()
{
    if t.len()>0 {
        let p=t.drop_last();
        assert forall|i:int| 0<=i<p.len() implies writable_proof_line(#[trigger] p[i]) by { assert(t[i]==p[i]); }
        replay_spelling(p); assert(writable_proof_line(t.last())); step_spells(replay(p)->Some_0,t.last());
    }
}

}
