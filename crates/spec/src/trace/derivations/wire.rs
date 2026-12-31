//! The same construction with printable variable names. A derivation can use any
//! names for its auxiliary variables, and a file only printable ones, so they are
//! renamed first.
use super::*;
use crate::trace::substitutions::*;

verus! {

pub open spec fn rename_hyps(k:nat,h:Set<Term>) -> Set<Term> {
    h.map(|p:Term| rename(k,p))
}

spec fn spelled(ds:Seq<Decl>,k:nat,h:Set<Term>,c:Term) -> bool {
    proves(theory_of(ds),h,c) && derivable(ds,true,rename_hyps(k,h),rename(k,c))
}

spec fn spelling(ds:Seq<Decl>,k:nat) -> Judgement { |h:Set<Term>,c:Term| spelled(ds,k,h,c) }

proof fn term_injective(k:nat,x:Term,y:Term)
    requires rename(k,x)==rename(k,y)
    ensures x==y
    decreases x
{
    match (x,y) {
        (Term::Free(n,a),Term::Free(m,b)) => {
            original_name(k,n); original_name(k,m); original_type(k,a); original_type(k,b);
        }
        (Term::Const(_,a),Term::Const(_,b)) => { original_type(k,a); original_type(k,b); }
        (Term::Lam(a,b),Term::Lam(c,d)) => { original_type(k,a); original_type(k,c); term_injective(k,*b,*d); }
        (Term::App(f,a),Term::App(g,b)) => { term_injective(k,*f,*g); term_injective(k,*a,*b); }
        _=>{},
    }
}

proof fn rename_union(k:nat,g:Set<Term>,h:Set<Term>)
    ensures rename_hyps(k,g+h)==rename_hyps(k,g)+rename_hyps(k,h)
{
    let f=|p:Term| rename(k,p);
    assert forall|q:Term| #[trigger] (g+h).map(f).contains(q) <==> g.map(f).contains(q)||h.map(f).contains(q) by {
        if (g+h).map(f).contains(q) {
            let p=choose|p:Term| (g+h).contains(p) && f(p)==q;
            assert(g.contains(p)||h.contains(p));
        } else if g.map(f).contains(q) {
            let p=choose|p:Term| g.contains(p) && f(p)==q; assert((g+h).contains(p));
        } else if h.map(f).contains(q) {
            let p=choose|p:Term| h.contains(p) && f(p)==q; assert((g+h).contains(p));
        }
    }
    assert((g+h).map(f) =~= g.map(f)+h.map(f));
}

proof fn rename_remove(k:nat,h:Set<Term>,c:Term)
    ensures rename_hyps(k,h.remove(c))==rename_hyps(k,h).remove(rename(k,c))
{
    let f=|p:Term| rename(k,p);
    assert forall|q:Term| #[trigger] h.remove(c).map(f).contains(q) <==> h.map(f).contains(q) && q!=f(c) by {
        if h.remove(c).map(f).contains(q) {
            let p=choose|p:Term| h.remove(c).contains(p) && f(p)==q;
            if q==f(c) { term_injective(k,p,c); }
        } else if h.map(f).contains(q) && q!=f(c) {
            let p=choose|p:Term| h.contains(p) && f(p)==q; assert(h.remove(c).contains(p));
        }
    }
    assert(h.remove(c).map(f) =~= h.map(f).remove(f(c)));
}

proof fn map_after(k:nat,h:Set<Term>,f:spec_fn(Term)->Term,g:spec_fn(Term)->Term)
    requires forall|p:Term| #[trigger] h.contains(p) ==> rename(k,f(p))==g(rename(k,p))
    ensures rename_hyps(k,h.map(f))==rename_hyps(k,h).map(g)
{
    let r=|p:Term| rename(k,p);
    assert forall|q:Term| #[trigger] h.map(f).map(r).contains(q) <==> h.map(r).map(g).contains(q) by {
        if h.map(f).map(r).contains(q) {
            let t=choose|t:Term| h.map(f).contains(t) && r(t)==q;
            let p=choose|p:Term| h.contains(p) && f(p)==t; assert(h.map(r).contains(r(p)));
        }
        if h.map(r).map(g).contains(q) {
            let t=choose|t:Term| h.map(r).contains(t) && g(t)==q;
            let p=choose|p:Term| h.contains(p) && r(p)==t; assert(h.map(f).contains(f(p)));
        }
    }
    assert(h.map(f).map(r) =~= h.map(r).map(g));
}

proof fn spelled_premise(ds:Seq<Decl>,k:nat,h:Set<Term>,c:Term)
    requires legal(ds), prepared(k,theory_of(ds)), proves(theory_of(ds),h,c)
    ensures spelled_sequent(rename_hyps(k,h),rename(k,c))
{
    let T=theory_of(ds); legal_sane(ds); provable_is_typed(T,h,c); rename_typing(k,T,c);
    assert forall|p:Term| #[trigger] rename_hyps(k,h).contains(p) implies spell_term(p) by {
        let x=choose|x:Term| h.contains(x) && rename(k,x)==p;
        rename_typing(k,T,x);
    }
}

proof fn rename_empty(k:nat)
    ensures rename_hyps(k,Set::empty())==Set::<Term>::empty()
{ assert(rename_hyps(k,Set::empty()) =~= Set::<Term>::empty()); }

proof fn rename_one(k:nat,x:Term)
    ensures rename_hyps(k,set![x])==set![rename(k,x)]
{
    let one=set![x]; let f=|u:Term| rename(k,u);
    assert forall|q:Term| #[trigger] one.map(f).contains(q) <==> q==f(x) by {
        if one.map(f).contains(q) {
            let p=choose|p:Term| one.contains(p) && f(p)==q; assert(p==x);
        } else if q==f(x) { assert(one.contains(x)); }
    }
    assert(rename_hyps(k,one) =~= set![rename(k,x)]);
}


proof fn axiom_closed(ds:Seq<Decl>,k:nat)
    requires legal(ds), prepared(k,theory_of(ds))
    ensures rule_axiom(theory_of(ds),spelling(ds,k))
{
    let T=theory_of(ds); legal_sane(ds); reveal(rule_axiom);
    assert forall|c:Term| #[trigger] T.axioms.contains(c) implies #[trigger] spelled(ds,k,Set::empty(),c) by {
        by_axiom(T,c); rename_empty(k);
        let out=rename_hyps(k,Set::empty()); let conclusion=rename(k,c);
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) && written(p,w.trace) by {
            let w=from_axiom(ds,p,c);
            assert(witness(ds,p,w,out,conclusion) && written(p,w.trace));
        }
        reveal(derivable);
    }
}

proof fn refl_closed(ds:Seq<Decl>,k:nat)
    requires legal(ds), prepared(k,theory_of(ds))
    ensures rule_refl(theory_of(ds),spelling(ds,k))
{
    let T=theory_of(ds); legal_sane(ds); reveal(rule_refl);
    assert forall|x:Term,a:Ty| #[trigger] has_type(T,x,a) implies #[trigger] spelled(ds,k,Set::empty(),eq(a,x,x)) by {
        by_refl(T,x,a); rename_typing(k,T,x); renamed_eq(k,a,x,x); rename_empty(k);
        let out=rename_hyps(k,Set::empty()); let conclusion=rename(k,eq(a,x,x));
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) && written(p,w.trace) by {
            let w=from_refl(ds,p,rename(k,x),rename_ty(k,a));
            assert(witness(ds,p,w,out,conclusion) && written(p,w.trace));
        }
        reveal(derivable);
    }
}

proof fn trans_closed(ds:Seq<Decl>,k:nat)
    requires legal(ds), prepared(k,theory_of(ds))
    ensures rule_trans(theory_of(ds),spelling(ds,k))
{
    let T=theory_of(ds); legal_sane(ds); reveal(rule_trans);
    assert forall|g:Set<Term>,h:Set<Term>,a:Ty,x:Term,y:Term,z:Term| #[trigger] spelled(ds,k,g,eq(a,x,y)) && #[trigger] spelled(ds,k,h,eq(a,y,z)) implies #[trigger] spelled(ds,k,g+h,eq(a,x,z)) by {
        by_trans(T,g,h,a,x,y,z); renamed_eq(k,a,x,y); renamed_eq(k,a,y,z); renamed_eq(k,a,x,z); rename_union(k,g,h);
        let out=rename_hyps(k,g+h); let conclusion=rename(k,eq(a,x,z));
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) && written(p,w.trace) by {
            let w=from_trans(ds,true,p,rename_hyps(k,g),rename_hyps(k,h),rename_ty(k,a),rename(k,x),rename(k,y),rename(k,z));
            assert(witness(ds,p,w,out,conclusion) && written(p,w.trace));
        }
        reveal(derivable);
    }
}

proof fn mk_comb_closed(ds:Seq<Decl>,k:nat)
    requires legal(ds), prepared(k,theory_of(ds))
    ensures rule_mk_comb(theory_of(ds),spelling(ds,k))
{
    let T=theory_of(ds); legal_sane(ds); reveal(rule_mk_comb);
    assert forall|g:Set<Term>,h:Set<Term>,a:Ty,b:Ty,f:Term,f2:Term,x:Term,x2:Term| #[trigger] spelled(ds,k,g,eq(fun_ty(a,b),f,f2)) && #[trigger] spelled(ds,k,h,eq(a,x,x2)) implies #[trigger] spelled(ds,k,g+h,eq(b,app(f,x),app(f2,x2))) by {
        by_mk_comb(T,g,h,a,b,f,f2,x,x2); renamed_eq(k,fun_ty(a,b),f,f2); renamed_fun(k,a,b); renamed_eq(k,a,x,x2); renamed_eq(k,b,app(f,x),app(f2,x2)); rename_union(k,g,h);
        let out=rename_hyps(k,g+h); let conclusion=rename(k,eq(b,app(f,x),app(f2,x2)));
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) && written(p,w.trace) by {
            let w=from_comb(ds,true,p,rename_hyps(k,g),rename_hyps(k,h),rename_ty(k,a),rename_ty(k,b),rename(k,f),rename(k,f2),rename(k,x),rename(k,x2));
            assert(witness(ds,p,w,out,conclusion) && written(p,w.trace));
        }
        reveal(derivable);
    }
}

proof fn abs_closed(ds:Seq<Decl>,k:nat)
    requires legal(ds), prepared(k,theory_of(ds))
    ensures rule_abs(theory_of(ds),spelling(ds,k))
{
    let T=theory_of(ds); legal_sane(ds); reveal(rule_abs);
    assert forall|h:Set<Term>,n:Name,a:Ty,b:Ty,x:Term,y:Term| #[trigger] spelled(ds,k,h,eq(b,x,y)) && is_type(T,a) && (forall|z:Term| #[trigger] h.contains(z) ==> !is_free(n,a,z)) implies #[trigger] spelled(ds,k,h,eq(fun_ty(a,b),lam(n,a,x),lam(n,a,y))) by {
        by_abs(T,h,n,a,b,x,y); renamed_name(k,n); renamed_type_ok(k,T,a);
        renamed_eq(k,b,x,y); renamed_eq(k,fun_ty(a,b),lam(n,a,x),lam(n,a,y)); renamed_fun(k,a,b);
        renamed_lam(k,n,a,x); renamed_lam(k,n,a,y);
        assert forall|z:Term| #[trigger] rename_hyps(k,h).contains(z) implies !is_free(rename_name(k,n),rename_ty(k,a),z) by {
            let u=choose|u:Term| h.contains(u) && rename(k,u)==z;
            not_free_is(u,0,n,a); renamed_free(k,n,a,u); not_free_is(z,0,rename_name(k,n),rename_ty(k,a));
        }
        let out=rename_hyps(k,h); let conclusion=rename(k,eq(fun_ty(a,b),lam(n,a,x),lam(n,a,y)));
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) && written(p,w.trace) by {
            let w=from_abs(ds,true,p,rename_hyps(k,h),rename_name(k,n),rename_ty(k,a),rename_ty(k,b),rename(k,x),rename(k,y));
            assert(witness(ds,p,w,out,conclusion) && written(p,w.trace));
        }
        reveal(derivable);
    }
}

proof fn beta_closed(ds:Seq<Decl>,k:nat)
    requires legal(ds), prepared(k,theory_of(ds))
    ensures rule_beta(theory_of(ds),spelling(ds,k))
{
    let T=theory_of(ds); legal_sane(ds); reveal(rule_beta);
    assert forall|n:Name,a:Ty,b:Ty,x:Term| is_type(T,a) && #[trigger] has_type(T,x,b) implies #[trigger] spelled(ds,k,Set::empty(),eq(b,app(lam(n,a,x),Term::Free(n,a)),x)) by {
        by_beta(T,n,a,b,x); renamed_name(k,n); renamed_type_ok(k,T,a); rename_typing(k,T,x); renamed_lam(k,n,a,x); renamed_eq(k,b,app(lam(n,a,x),Term::Free(n,a)),x); rename_empty(k);
        let out=rename_hyps(k,Set::empty()); let conclusion=rename(k,eq(b,app(lam(n,a,x),Term::Free(n,a)),x));
        assert(rename(k,Term::Free(n,a)) == Term::Free(rename_name(k,n),rename_ty(k,a)));
        assert(rename(k,app(lam(n,a,x),Term::Free(n,a))) ==
            app(lam(rename_name(k,n),rename_ty(k,a),rename(k,x)),Term::Free(rename_name(k,n),rename_ty(k,a))));
        assert(conclusion==eq(rename_ty(k,b),app(lam(rename_name(k,n),rename_ty(k,a),rename(k,x)),
            Term::Free(rename_name(k,n),rename_ty(k,a))),rename(k,x)));
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) && written(p,w.trace) by {
            let w=from_beta(ds,p,rename_name(k,n),rename_ty(k,a),rename(k,x),rename_ty(k,b));
            assert(witness(ds,p,w,out,conclusion) && written(p,w.trace));
        }
        reveal(derivable);
    }
}

proof fn assume_closed(ds:Seq<Decl>,k:nat)
    requires legal(ds), prepared(k,theory_of(ds))
    ensures rule_assume(theory_of(ds),spelling(ds,k))
{
    let T=theory_of(ds); legal_sane(ds); reveal(rule_assume);
    assert forall|x:Term| #[trigger] has_type(T,x,bool_ty()) implies #[trigger] spelled(ds,k,set![x],x) by {
        by_assume(T,x); rename_typing(k,T,x); renamed_fun(k,bool_ty(),bool_ty()); rename_one(k,x);
        let out=rename_hyps(k,set![x]); let conclusion=rename(k,x);
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) && written(p,w.trace) by {
            let w=from_assume(ds,p,rename(k,x));
            assert(witness(ds,p,w,out,conclusion) && written(p,w.trace));
        }
        reveal(derivable);
    }
}

proof fn eq_mp_closed(ds:Seq<Decl>,k:nat)
    requires legal(ds), prepared(k,theory_of(ds))
    ensures rule_eq_mp(theory_of(ds),spelling(ds,k))
{
    let T=theory_of(ds); legal_sane(ds); reveal(rule_eq_mp);
    assert forall|g:Set<Term>,h:Set<Term>,x:Term,y:Term| #[trigger] spelled(ds,k,g,eq(bool_ty(),x,y)) && #[trigger] spelled(ds,k,h,x) implies #[trigger] spelled(ds,k,g+h,y) by {
        by_eq_mp(T,g,h,x,y); renamed_eq(k,bool_ty(),x,y); renamed_fun(k,bool_ty(),bool_ty()); rename_union(k,g,h);
        let out=rename_hyps(k,g+h); let conclusion=rename(k,y);
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) && written(p,w.trace) by {
            let w=from_eq_mp(ds,true,p,rename_hyps(k,g),rename_hyps(k,h),rename(k,x),rename(k,y));
            assert(witness(ds,p,w,out,conclusion) && written(p,w.trace));
        }
        reveal(derivable);
    }
}

proof fn deduct_closed(ds:Seq<Decl>,k:nat)
    requires legal(ds), prepared(k,theory_of(ds))
    ensures rule_deduct(theory_of(ds),spelling(ds,k))
{
    let T=theory_of(ds); legal_sane(ds); reveal(rule_deduct);
    assert forall|g:Set<Term>,h:Set<Term>,x:Term,y:Term| #[trigger] spelled(ds,k,g,x) && #[trigger] spelled(ds,k,h,y) implies #[trigger] spelled(ds,k,g.remove(y)+h.remove(x),eq(bool_ty(),x,y)) by {
        by_deduct(T,g,h,x,y); rename_remove(k,g,y); rename_remove(k,h,x); rename_union(k,g.remove(y),h.remove(x)); renamed_eq(k,bool_ty(),x,y); renamed_fun(k,bool_ty(),bool_ty());
        let out=rename_hyps(k,g.remove(y)+h.remove(x)); let conclusion=rename(k,eq(bool_ty(),x,y));
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) && written(p,w.trace) by {
            let w=from_deduct(ds,true,p,rename_hyps(k,g),rename_hyps(k,h),rename(k,x),rename(k,y));
            assert(witness(ds,p,w,out,conclusion) && written(p,w.trace));
        }
        reveal(derivable);
    }
}

proof fn inst_closed(ds:Seq<Decl>,k:nat)
    requires legal(ds), prepared(k,theory_of(ds))
    ensures rule_inst(theory_of(ds),spelling(ds,k))
{
    let T=theory_of(ds); legal_sane(ds); reveal(rule_inst);
    assert forall|h:Set<Term>,c:Term,s:spec_fn(Name,Ty)->Term| #[trigger] spelled(ds,k,h,c) && (forall|n:Name,y:Ty| is_type(T,y) ==> has_type(T,#[trigger] s(n,y),y)) implies spelled(ds,k,h.map(|t:Term| subst(s,t)),#[trigger] subst(s,c)) by {
        by_inst(T,h,c,s); let sub=term_transport(k,T,s); term_transport_good(k,T,s); spelled_premise(ds,k,h,c);
        inst_renames(k,T,s,c);
        assert forall|u:Term| #[trigger] h.contains(u) implies rename(k,subst(s,u))==subst(sub,rename(k,u)) by { inst_renames(k,T,s,u); }
        map_after(k,h,|u:Term| subst(s,u),|u:Term| subst(sub,u));
        let out=rename_hyps(k,h.map(|t:Term| subst(s,t))); let conclusion=rename(k,subst(s,c));
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) && written(p,w.trace) by {
            let w={
                let w=use_premise(ds,true,p,rename_hyps(k,h),rename(k,c));
                let r=from_inst(ds,w.trace,w.theorem,rename_hyps(k,h),rename(k,c),sub);
                after_premise(ds,p,w.trace,r,out,conclusion); written_trans(p,w.trace,r.trace); r
            };
            assert(witness(ds,p,w,out,conclusion) && written(p,w.trace));
        }
        reveal(derivable);
    }
}

proof fn inst_type_closed(ds:Seq<Decl>,k:nat)
    requires legal(ds), prepared(k,theory_of(ds))
    ensures rule_inst_type(theory_of(ds),spelling(ds,k))
{
    let T=theory_of(ds); legal_sane(ds); reveal(rule_inst_type);
    assert forall|h:Set<Term>,c:Term,s:spec_fn(Name)->Ty| #[trigger] spelled(ds,k,h,c) && (forall|n:Name| is_type(T,#[trigger] s(n))) implies spelled(ds,k,h.map(|t:Term| subst_tys(s,t)),#[trigger] subst_tys(s,c)) by {
        by_inst_type(T,h,c,s); let sub=type_transport(k,s); type_transport_good(k,T,s); spelled_premise(ds,k,h,c);
        inst_type_renames(k,s,c);
        assert forall|u:Term| #[trigger] h.contains(u) implies rename(k,subst_tys(s,u))==subst_tys(sub,rename(k,u)) by { inst_type_renames(k,s,u); }
        map_after(k,h,|u:Term| subst_tys(s,u),|u:Term| subst_tys(sub,u));
        let out=rename_hyps(k,h.map(|t:Term| subst_tys(s,t))); let conclusion=rename(k,subst_tys(s,c));
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) && written(p,w.trace) by {
            let w={
                let w=use_premise(ds,true,p,rename_hyps(k,h),rename(k,c));
                let r=from_inst_type(ds,w.trace,w.theorem,rename_hyps(k,h),rename(k,c),sub);
                after_premise(ds,p,w.trace,r,out,conclusion); written_trans(p,w.trace,r.trace); r
            };
            assert(witness(ds,p,w,out,conclusion) && written(p,w.trace));
        }
        reveal(derivable);
    }
}

/// Spell every auxiliary variable in a derivation and emit a writable suffix.
pub proof fn derive_spelled(k:nat,ds:Seq<Decl>,p:Trace,h:Set<Term>,c:Term) -> (w:Certificate)
    requires presents(ds,p), prepared(k,theory_of(ds)), proves(theory_of(ds),h,c)
    ensures witness(ds,p,w,rename_hyps(k,h),rename(k,c)), written(p,w.trace)
{
    let T=theory_of(ds); let P=spelling(ds,k);
    axiom_closed(ds,k); refl_closed(ds,k); trans_closed(ds,k); mk_comb_closed(ds,k); abs_closed(ds,k); beta_closed(ds,k); assume_closed(ds,k); eq_mp_closed(ds,k); deduct_closed(ds,k); inst_closed(ds,k); inst_type_closed(ds,k);
    rules_split(T,P); assert(closed_under_rules(T,P)); assert(P(h,c));
    use_premise(ds,true,p,rename_hyps(k,h),rename(k,c))
}

}
