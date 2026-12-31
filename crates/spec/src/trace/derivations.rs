//! Trace lines for a derivation in HOL, by induction on the ten rules. The main
//! result is `derive`. A HOL rule can need several lines, because the
//! kernel's rules fix bound names and the order of hypotheses.
use crate::trace::*;
use crate::hol::Theory;
use crate::trace::state::*;
use crate::trace::syntax::*;
use crate::trace::hol_facts::*;
use crate::v1::spelling::*;
use crate::trace::completeness::*;
use crate::trace::refine::*;
use crate::trace::sound::*;
use crate::trace::syntax_facts::*;
use vstd::prelude::*;

mod spelled_replay;
pub use spelled_replay::*;
mod wire;
pub use wire::*;

verus! {

/// The comparison advances past equal fields and orders unequal fields.
spec fn chain(ab: int, bc: int, ac: int) -> bool {
    &&& (ab <= 0 && bc <= 0 ==> ac <= 0 && (ab < 0 || bc < 0 ==> ac < 0))
    &&& (ab >= 0 && bc >= 0 ==> ac >= 0 && (ab > 0 || bc > 0 ==> ac > 0))
}

proof fn name_chain(a: Name, b: Name, c: Name)
    ensures chain(cmp_name(a,b), cmp_name(b,c), cmp_name(a,c))
    decreases a.len()
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 && a[0] == b[0] && b[0] == c[0] {
        name_chain(a.skip(1), b.skip(1), c.skip(1));
    }
}

proof fn type_chain(a: Ty, b: Ty, c: Ty)
    ensures chain(cmp_ty(a,b), cmp_ty(b,c), cmp_ty(a,c))
    decreases a, 1nat, 0int
{
    match (a,b,c) {
        (Ty::Var(x),Ty::Var(y),Ty::Var(z)) => name_chain(x,y,z),
        (Ty::App(x,s), Ty::App(y,t), Ty::App(z,u)) => {
            name_chain(x,y,z);
            if cmp_name(x,y) == 0 && cmp_name(y,z) == 0 {
                crate::trace::syntax_facts::cmp_name_eq(x,y);
                crate::trace::syntax_facts::cmp_name_eq(y,z);
                type_list_chain(a,b,c,s,t,u,0);
            }
        }
        _ => {}
    }
}

proof fn type_list_chain(a: Ty,b: Ty,c: Ty, s: Seq<Ty>,t: Seq<Ty>,u: Seq<Ty>, i:nat)
    requires a matches Ty::App(_,x) && x == s, b matches Ty::App(_,x) && x == t,
        c matches Ty::App(_,x) && x == u, i <= s.len(), i <= t.len(), i <= u.len()
    ensures chain(cmp_tys(a,s,t,i),cmp_tys(b,t,u,i),cmp_tys(a,s,u,i))
    decreases a, 0nat, s.len() - i
{
    if i < s.len() && i < t.len() && i < u.len() {
        type_chain(s[i as int],t[i as int],u[i as int]);
        if cmp_ty(s[i as int],t[i as int]) == 0 && cmp_ty(t[i as int],u[i as int]) == 0 {
            type_list_chain(a,b,c,s,t,u,i+1);
        }
    }
}

spec fn aligned(a: Seq<Tm>, b: Seq<Tm>) -> Env {
    Seq::new(a.len(), |i:int| (a[i],b[i]))
}

proof fn align_push(a: Seq<Tm>, b: Seq<Tm>, x: Tm, y: Tm)
    requires a.len() == b.len()
    ensures aligned(a.push(x),b.push(y)) == aligned(a,b).push((x,y))
{ assert(aligned(a.push(x),b.push(y)) =~= aligned(a,b).push((x,y))); }

proof fn variable_chain(sa: Seq<Tm>, sb: Seq<Tm>, sc: Seq<Tm>, a: Tm,b: Tm,c: Tm)
    requires sa.len() == sb.len(), sb.len() == sc.len(), a is Var, b is Var, c is Var
    ensures chain(ordav(aligned(sa,sb),a,b), ordav(aligned(sb,sc),b,c), ordav(aligned(sa,sc),a,c))
    decreases sa.len()
{
    if sa.len() == 0 {
        name_chain(a->Var_0,b->Var_0,c->Var_0);
        type_chain(a->Var_1,b->Var_1,c->Var_1);
        crate::trace::syntax_facts::cmp_name_eq(a->Var_0,b->Var_0);
        crate::trace::syntax_facts::cmp_name_eq(b->Var_0,c->Var_0);
        cmp_name_refl(a->Var_0);
    } else {
        let (e,f,g) = (aligned(sa,sb),aligned(sb,sc),aligned(sa,sc));
        assert(e.last() == (sa.last(),sb.last()));
        assert(f.last() == (sb.last(),sc.last()));
        assert(g.last() == (sa.last(),sc.last()));
        if a != sa.last() && b != sb.last() && c != sc.last() {
            assert(e.drop_last() =~= aligned(sa.drop_last(),sb.drop_last()));
            assert(f.drop_last() =~= aligned(sb.drop_last(),sc.drop_last()));
            assert(g.drop_last() =~= aligned(sa.drop_last(),sc.drop_last()));
            variable_chain(sa.drop_last(),sb.drop_last(),sc.drop_last(),a,b,c);
        }
    }
}

spec fn kind(t: Tm) -> nat {
    match t { Tm::Const(..) => 0, Tm::Var(..) => 1, Tm::Comb(..) => 2, Tm::Abs(..) => 3 }
}

proof fn kinds_order(env: Env, a: Tm,b: Tm)
    ensures kind(a) < kind(b) ==> orda(env,a,b) < 0,
        kind(a) > kind(b) ==> orda(env,a,b) > 0
{ match (a,b) { _ => {} } }

proof fn term_chain(sa:Seq<Tm>, sb:Seq<Tm>, sc:Seq<Tm>, a:Tm,b:Tm,c:Tm)
    requires sa.len() == sb.len(), sb.len() == sc.len()
    ensures chain(orda(aligned(sa,sb),a,b),orda(aligned(sb,sc),b,c),orda(aligned(sa,sc),a,c))
    decreases a
{
    kinds_order(aligned(sa,sb),a,b); kinds_order(aligned(sb,sc),b,c); kinds_order(aligned(sa,sc),a,c);
    if kind(a) == kind(b) && kind(b) == kind(c) {
        match (a,b,c) {
            (Tm::Var(..),Tm::Var(..),Tm::Var(..)) => variable_chain(sa,sb,sc,a,b,c),
            (Tm::Const(x,u),Tm::Const(y,v),Tm::Const(z,w)) => {
                name_chain(x,y,z); type_chain(u,v,w);
                crate::trace::syntax_facts::cmp_name_eq(x,y);
                crate::trace::syntax_facts::cmp_name_eq(y,z);
                cmp_name_refl(x);
            }
            (Tm::Comb(f,x),Tm::Comb(g,y),Tm::Comb(h,z)) => {
                term_chain(sa,sb,sc,*f,*g,*h);
                term_chain(sa,sb,sc,*x,*y,*z);
            }
            (Tm::Abs(x,u,t),Tm::Abs(y,v,r),Tm::Abs(z,w,q)) => {
                type_chain(u,v,w);
                let (vx,vy,vz) = (Tm::Var(x,u),Tm::Var(y,v),Tm::Var(z,w));
                align_push(sa,sb,vx,vy); align_push(sb,sc,vy,vz); align_push(sa,sc,vx,vz);
                term_chain(sa.push(vx),sb.push(vy),sc.push(vz),*t,*r,*q);
            }
            _ => {}
        }
    }
}

proof fn alpha_chain(a: Tm,b: Tm,c: Tm)
    ensures chain(alphaorder(a,b),alphaorder(b,c),alphaorder(a,c))
{
    let e=Seq::<Tm>::empty(); assert(aligned(e,e) =~= Seq::<(Tm,Tm)>::empty());
    term_chain(e,e,e,a,b,c);
}

proof fn bound_order(sa:Seq<Tm>, sb:Seq<Tm>, a:Tm,b:Tm)
    requires sa.len()==sb.len(), a is Var, b is Var,
        index(sa,a)==index(sb,b), index(sa,a) is None ==> a==b
    ensures ordav(aligned(sa,sb),a,b)==0
    decreases sa.len()
{
    if sa.len()==0 { cmp_name_refl(a->Var_0); cmp_ty_refl(a->Var_1); }
    else {
        let e=aligned(sa,sb);
        assert(e.last()==(sa.last(),sb.last()));
        assert(e.drop_last() =~= aligned(sa.drop_last(),sb.drop_last()));
        if sa.last()!=a && sb.last()!=b { bound_order(sa.drop_last(),sb.drop_last(),a,b); }
    }
}

proof fn same_order(sa:Seq<Tm>, sb:Seq<Tm>, a:Tm,b:Tm)
    requires sa.len()==sb.len(), below(sa,a)==below(sb,b)
    ensures orda(aligned(sa,sb),a,b)==0
    decreases a
{
    match (a,b) {
        (Tm::Var(..),Tm::Var(..)) => bound_order(sa,sb,a,b),
        (Tm::Const(n,ty),Tm::Const(..)) => { cmp_name_refl(n); cmp_ty_refl(ty); }
        (Tm::Comb(f,x),Tm::Comb(g,y)) => { same_order(sa,sb,*f,*g); same_order(sa,sb,*x,*y); }
        (Tm::Abs(n,ty,x),Tm::Abs(m,_,y)) => {
            cmp_ty_refl(ty);
            let v=Tm::Var(n,ty); let w=Tm::Var(m,ty); align_push(sa,sb,v,w);
            same_order(sa.push(v),sb.push(w),*x,*y);
        }
        _ => {}
    }
}

pub proof fn alpha_same(a:Tm,b:Tm)
    requires nameless(a)==nameless(b)
    ensures alphaorder(a,b)==0
{
    let e=Seq::<Tm>::empty(); below_none(a); below_none(b);
    assert(aligned(e,e) =~= Seq::<(Tm,Tm)>::empty());
    same_order(e,e,a,b);
}

/// The rule DEDUCT removes exactly the requested hypothesis in an ordered list.
pub open spec fn before(t: Tm, l: Seq<Tm>) -> bool {
    forall|i:int| 0 <= i < l.len() ==> alphaorder(t, #[trigger] l[i]) < 0
}

pub open spec fn ordered(l: Seq<Tm>) -> bool
    decreases l.len()
{
    l.len() == 0 || before(l[0],l.skip(1)) && ordered(l.skip(1))
}

proof fn before_cons(t: Tm,l: Seq<Tm>)
    requires l.len() > 0
    ensures before(t,l) <==> alphaorder(t,l[0]) < 0 && before(t,l.skip(1))
{
    if before(t,l) {
        assert forall|i:int| 0 <= i < l.skip(1).len() implies alphaorder(t,#[trigger] l.skip(1)[i]) < 0
            by { assert(l.skip(1)[i] == l[i+1]); }
    } else if alphaorder(t,l[0]) < 0 && before(t,l.skip(1)) {
        assert forall|i:int| 0 <= i < l.len() implies alphaorder(t,#[trigger] l[i]) < 0
            by { if i>0 { assert(l[i] == l.skip(1)[i-1]); } }
    }
}

proof fn earlier(a:Tm,b:Tm,s:Seq<Tm>)
    requires alphaorder(a,b) <= 0, before(b,s)
    ensures before(a,s)
{
    assert forall|i:int| 0 <= i < s.len() implies alphaorder(a,#[trigger] s[i]) < 0 by { alpha_chain(a,b,s[i]); }
}

proof fn before_union(t:Tm,a:Seq<Tm>,b:Seq<Tm>)
    requires before(t,a), before(t,b)
    ensures before(t,term_union(a,b))
    decreases a.len()+b.len()
{
    if a.len()>0 && b.len()>0 {
        before_cons(t,a); before_cons(t,b);
        let o=alphaorder(a[0],b[0]); let u=term_union(a,b);
        if o==0 { before_union(t,a.skip(1),b.skip(1)); assert(u.skip(1) =~= term_union(a.skip(1),b.skip(1))); }
        else if o<0 { before_union(t,a.skip(1),b); assert(u.skip(1) =~= term_union(a.skip(1),b)); }
        else { before_union(t,a,b.skip(1)); assert(u.skip(1) =~= term_union(a,b.skip(1))); }
        before_cons(t,u);
    }
}

proof fn union_order(a:Seq<Tm>,b:Seq<Tm>)
    requires ordered(a), ordered(b)
    ensures ordered(term_union(a,b))
    decreases a.len()+b.len()
{
    if a.len()>0 && b.len()>0 {
        let o=alphaorder(a[0],b[0]); let u=term_union(a,b);
        if o==0 {
            union_order(a.skip(1),b.skip(1));
            earlier(a[0],b[0],b.skip(1));
            before_union(a[0],a.skip(1),b.skip(1));
            assert(u.skip(1) =~= term_union(a.skip(1),b.skip(1)));
        } else if o<0 {
            union_order(a.skip(1),b);
            earlier(a[0],b[0],b.skip(1)); before_cons(a[0],b);
            before_union(a[0],a.skip(1),b);
            assert(u.skip(1) =~= term_union(a.skip(1),b));
        } else {
            union_order(a,b.skip(1));
            alpha_same(a[0],a[0]); alpha_chain(a[0],b[0],a[0]);
            earlier(b[0],a[0],a.skip(1)); before_cons(b[0],a);
            before_union(b[0],a,b.skip(1));
            assert(u.skip(1) =~= term_union(a,b.skip(1)));
        }
    }
}

proof fn before_remove(x:Tm,y:Tm,l:Seq<Tm>)
    requires before(x,l)
    ensures before(x,term_remove(y,l))
    decreases l.len()
{
    if l.len()>0 {
        before_cons(x,l);
        if alphaorder(y,l[0])>0 {
            before_remove(x,y,l.skip(1)); let u=term_remove(y,l);
            assert(u.skip(1) =~= term_remove(y,l.skip(1))); before_cons(x,u);
        }
    }
}

proof fn smaller_absent(t:Tm,l:Seq<Tm>)
    requires before(t,l)
    ensures !hs(l).contains(nameless(t))
{
    hs_in(l,nameless(t));
    assert forall|i:int| 0 <= i < l.len() implies nameless(#[trigger] l[i]) != nameless(t) by {
        if nameless(l[i])==nameless(t) { alpha_same(t,l[i]); }
    }
}

proof fn remove_exact(t:Tm,l:Seq<Tm>)
    requires ordered(l)
    ensures ordered(term_remove(t,l)), hs(term_remove(t,l)) == hs(l).remove(nameless(t))
    decreases l.len()
{
    if l.len()==0 { hs_empty(l); assert(hs(l).remove(nameless(t)) =~= hs(l)); }
    else {
        hs_cons(l); let k=alphaorder(t,l[0]);
        if k>0 {
            let u=term_remove(t,l);
            assert(u.skip(1) =~= term_remove(t,l.skip(1))); hs_cons(u);
            remove_exact(t,l.skip(1)); before_remove(l[0],t,l.skip(1));
            if nameless(t)==nameless(l[0]) { alpha_same(t,l[0]); }
        } else {
            earlier(t,l[0],l.skip(1)); smaller_absent(t,l.skip(1));
            if k==0 { aconv_same(t,l[0]); }
            else { before_cons(t,l); smaller_absent(t,l); }
        }
        assert(hs(term_remove(t,l)) =~= hs(l).remove(nameless(t)));
    }
}

pub proof fn image_order(l:Seq<Tm>,m:Seq<Tm>)
    requires ordered(l), l.len()==m.len()
    ensures ordered(term_image(l,m))
    decreases l.len()
{
    if l.len()>0 {
        image_order(l.skip(1),m.skip(1));
        let one=seq![m[0]];
        assert(one.skip(1) =~= Seq::<Tm>::empty());
        assert(ordered(one)) by { reveal_with_fuel(ordered,2); }
        union_order(one,term_image(l.skip(1),m.skip(1)));
    }
}

/// Names introduced by a type definition must also fit later type and term records.
pub open spec fn writable_proof_line(l: Line) -> bool {
    &&& crate::v1::write::writable(l)
    &&& match l {
        Line::TyDef(_, _, _, n, a, r, vs) => n.len() > 0 && a.len() > 0 && r.len() > 0
            && forall|i:int| 0 <= i < vs.len() ==> (#[trigger] vs[i]).len() > 0,
        _ => true,
    }
}

/// Every instruction following the prefix can be written in ordinary noclaims v1.
pub open spec fn written(p:Trace,q:Trace) -> bool {
    forall|i:int| p.len() <= i < q.len() ==> writable_proof_line(#[trigger] q[i])
}

pub proof fn written_trans(p:Trace,q:Trace,r:Trace)
    requires q.is_prefix_of(r), written(p,q), written(q,r)
    ensures written(p,r)
{
    assert forall|i:int| p.len() <= i < r.len() implies writable_proof_line(#[trigger] r[i]) by {
        if i < q.len() { assert(q[i]==r[i]); }
    }
}

pub proof fn written_push(p:Trace,l:Line)
    requires writable_proof_line(l)
    ensures written(p,p.push(l))
{
    assert forall|i:int| p.len() <= i < p.push(l).len() implies writable_proof_line(#[trigger] p.push(l)[i]) by {
        assert(i==p.len());
    }
}

/// Proof construction only appends syntax and theorems.
pub open spec fn extends(p: Trace,q: Trace) -> bool {
    let s=replay(p)->Some_0; let t=replay(q)->Some_0;
    &&& p.is_prefix_of(q) && replay(p) is Some && replay(q) is Some
    &&& s.tys.is_prefix_of(t.tys) && s.tms.is_prefix_of(t.tms) && s.ths.is_prefix_of(t.ths)
    &&& t == (St { tys:t.tys, tms:t.tms, ths:t.ths, ..s })
}

proof fn trans_prefix<A>(p:Seq<A>,q:Seq<A>,r:Seq<A>)
    requires p.is_prefix_of(q), q.is_prefix_of(r)
    ensures p.is_prefix_of(r)
{
    assert forall|i:int| 0 <= i < p.len() implies #[trigger] p[i] == r[i] by { assert(q[i]==r[i]); }
}

pub proof fn trans_extends(p:Trace,q:Trace,r:Trace)
    requires extends(p,q), extends(q,r)
    ensures extends(p,r)
{
    trans_prefix(p,q,r);
    let (s,t,u) = (replay(p)->Some_0,replay(q)->Some_0,replay(r)->Some_0);
    trans_prefix(s.tys,t.tys,u.tys); trans_prefix(s.tms,t.tms,u.tms); trans_prefix(s.ths,t.ths,u.ths);
}

pub proof fn after_syntax(ds:Seq<Decl>,p:Trace,q:Trace)
    requires presents(ds,p), grew(p,q)
    ensures presents(ds,q), extends(p,q)
{ grew_presents(p,q,ds); }

pub struct Certificate { pub trace: Trace, pub theorem: nat }

pub open spec fn statement(s:St,i:nat,h:Set<Term>,c:Term) -> bool {
    &&& i < s.ths.len()
    &&& ordered(s.ths[i as int].hyps)
    &&& hyps(s.ths[i as int]) == h && nameless(s.ths[i as int].c) == c
}

pub open spec fn witness(ds:Seq<Decl>,p:Trace,w:Certificate,h:Set<Term>,c:Term) -> bool {
    &&& extends(p,w.trace) && presents(ds,w.trace)
    &&& statement(replay(w.trace)->Some_0,w.theorem,h,c)
}

#[verifier::opaque]
spec fn derivable(ds:Seq<Decl>,wire:bool,h:Set<Term>,c:Term) -> bool {
    forall|p:Trace| #[trigger] presents(ds,p) ==> exists|w:Certificate| #[trigger] witness(ds,p,w,h,c) && (wire ==> written(p,w.trace))
}

proof fn use_premise(ds:Seq<Decl>,wire:bool,p:Trace,h:Set<Term>,c:Term) -> (w:Certificate)
    requires derivable(ds,wire,h,c), presents(ds,p)
    ensures witness(ds,p,w,h,c), wire ==> written(p,w.trace)
{ reveal(derivable); choose|w:Certificate| #[trigger] witness(ds,p,w,h,c) && (wire ==> written(p,w.trace)) }

proof fn use_premises(ds:Seq<Decl>,wire:bool,p:Trace,g:Set<Term>,a:Term,h:Set<Term>,b:Term) -> (pair:(Certificate,Certificate))
    requires derivable(ds,wire,g,a), derivable(ds,wire,h,b), presents(ds,p)
    ensures witness(ds,p,pair.0,g,a), witness(ds,p,pair.1,h,b),
        statement(replay(pair.1.trace)->Some_0,pair.0.theorem,g,a),
        wire ==> written(p,pair.1.trace)
{
    let x=use_premise(ds,wire,p,g,a);
    let y=use_premise(ds,wire,x.trace,h,b);
    trans_extends(p,x.trace,y.trace); if wire { written_trans(p,x.trace,y.trace); }
    (x,y)
}

pub proof fn apply_inference(ds:Seq<Decl>,p:Trace,l:Line,r:Thm) -> (w:Certificate)
    requires presents(ds,p), inference_result(replay(p)->Some_0,l,r), ordered(r.hyps)
    ensures witness(ds,p,w,hyps(r),nameless(r.c)), written(p,w.trace),
        w.trace==p.push(l), replay(w.trace)->Some_0.ths[w.theorem as int]==r
{
    let s=replay(p)->Some_0;
    let result=choose|other:Thm| #[trigger] inference_result(s,l,other);
    match l {
        Line::Refl(..)|Line::Assume(..)|Line::Beta(..)|Line::Trans(..)|Line::MkComb(..)|
        Line::AbsR(..)|Line::EqMp(..)|Line::Deduct(..)|Line::Inst(..)|Line::InstType(..)=>{},
        _=>{},
    }
    written_push(p,l);
    assert(result==r);
    assert(step(s,l)==Some(add_th(s,r)));
    let q=p.push(l);
    assert(q.drop_last() =~= p);
    crate::trace::soundness::inference_sound(s,ds,l,r);
    good_th(s,ds,r);
    let t=add_th(s,r);
    assert forall|c:Term| #[trigger] theory_of(ds).axioms.contains(c) implies available(t,c) by {
        let i=choose|i:int| 0<=i<s.ths.len() && (#[trigger] s.ths[i]).hyps.len()==0 && nameless(s.ths[i].c)==c;
        assert(t.ths[i]==s.ths[i]);
    }
    Certificate{trace:q,theorem:s.ths.len()}
}

pub proof fn after_premise(ds:Seq<Decl>,p:Trace,q:Trace,w:Certificate,h:Set<Term>,c:Term)
    requires extends(p,q), witness(ds,q,w,h,c)
    ensures witness(ds,p,w,h,c)
{ trans_extends(p,q,w.trace); }

/// The HOL equality constructor determines both operands and their type in the named term.
proof fn read_equation(T:Theory,t:Thm,ty:Ty,l:Term,r:Term)
    requires sane(T), proved(T,t), nameless(t.c)==eq(ty,l,r)
    ensures is_eq(t.c), nameless(eq_l(t.c))==l, nameless(eq_r(t.c))==r,
        type_of(eq_l(t.c))==ty, type_of(eq_r(t.c))==ty
{
    reveal_with_fuel(nameless,4);
    assert(is_eq(t.c));
    proved_eq(T,t);
    assert(eq(ty,l,r)==eq(type_of(eq_l(t.c)),nameless(eq_l(t.c)),nameless(eq_r(t.c))));
    assert(fun_ty(ty,fun_ty(ty,bool_ty()))->App_1[0] == ty);
}

proof fn from_axiom(ds:Seq<Decl>,p:Trace,c:Term) -> (w:Certificate)
    requires presents(ds,p), theory_of(ds).axioms.contains(c)
    ensures witness(ds,p,w,Set::empty(),c),
        true ==> written(p,w.trace)
{
    let s=replay(p)->Some_0;
    let i=choose|i:int| 0<=i<s.ths.len() && (#[trigger] s.ths[i]).hyps.len()==0 && nameless(s.ths[i].c)==c;
    hs_empty(s.ths[i].hyps);
    Certificate{trace:p,theorem:i as nat}
}

proof fn from_refl(ds:Seq<Decl>,p:Trace,x:Term,ty:Ty) -> (w:Certificate)
    requires presents(ds,p), has_type(theory_of(ds),x,ty)
    ensures witness(ds,p,w,Set::empty(),eq(ty,x,x)),
        spell_term(x) ==> written(p,w.trace)
{
    legal_sane(ds); let T=theory_of(ds);
    let q=append_term(p,T,x); after_syntax(ds,p,q);
    let s=replay(q)->Some_0; let i=(s.tms.len()-1) as nat;
    let t=s.tms[i as int]; type_same(T,t);
    let c=mk_eq(t,t); mk_eq_is(t,t); no_hyps(c);
    let w=apply_inference(ds,q,Line::Refl(i),Thm{hyps:seq![],c});
    if spell_term(x) { written_trans(p,q,w.trace); }
    after_premise(ds,p,q,w,Set::empty(),eq(ty,x,x)); w
}

proof fn from_assume(ds:Seq<Decl>,p:Trace,x:Term) -> (w:Certificate)
    requires presents(ds,p), has_type(theory_of(ds),x,bool_ty())
    ensures witness(ds,p,w,set![x],x),
        spell_term(x) ==> written(p,w.trace)
{
    legal_sane(ds); let T=theory_of(ds);
    let q=append_term(p,T,x); after_syntax(ds,p,q);
    let s=replay(q)->Some_0; let i=(s.tms.len()-1) as nat;
    let t=s.tms[i as int]; type_same(T,t);
    let h=seq![t]; let empty=Seq::<Tm>::empty();
    assert(h.skip(1) =~= empty);
    assert(ordered(h)) by { reveal_with_fuel(ordered,2); }
    hs_cons(h); hs_empty(empty); assert(hs(h) =~= set![x]);
    let w=apply_inference(ds,q,Line::Assume(i),Thm{hyps:h,c:t});
    if spell_term(x) { written_trans(p,q,w.trace); }
    after_premise(ds,p,q,w,set![x],x); w
}

proof fn from_beta(ds:Seq<Decl>,p:Trace,n:Name,ty:Ty,x:Term,b:Ty) -> (w:Certificate)
    requires presents(ds,p), is_type(theory_of(ds),ty), has_type(theory_of(ds),x,b)
    ensures witness(ds,p,w,Set::empty(),eq(b,app(lam(n,ty,x),Term::Free(n,ty)),x)),
        spell_term(x) && spellable(n) && spell_type(ty) ==> written(p,w.trace)
{
    legal_sane(ds); let T=theory_of(ds);
    let t=named_term(T,x); let redex=comb(abs(n,ty,t),Tm::Var(n,ty));
    lam_typing(T,n,ty,x); app_typing(T,lam(n,ty,x),Term::Free(n,ty),ty,b);
    reveal_with_fuel(nameless,3);
    if spell_term(x) && spellable(n) && spell_type(ty) {
        assert(spell_named(redex)) by { reveal_with_fuel(spell_named,3); }
    }
    let q=append_named(p,T,redex); after_syntax(ds,p,q);
    let s=replay(q)->Some_0; let i=(s.tms.len()-1) as nat;
    type_same(T,redex); let c=mk_eq(redex,t);
    mk_eq_is(redex,t); no_hyps(c);
    let w=apply_inference(ds,q,Line::Beta(i),Thm{hyps:seq![],c});
    if spell_term(x) && spellable(n) && spell_type(ty) { written_trans(p,q,w.trace); }
    after_premise(ds,p,q,w,Set::empty(),nameless(c)); w
}

proof fn from_trans(ds:Seq<Decl>,wire:bool,p:Trace,g:Set<Term>,h:Set<Term>,ty:Ty,l:Term,m:Term,r:Term) -> (w:Certificate)
    requires presents(ds,p), derivable(ds,wire,g,eq(ty,l,m)), derivable(ds,wire,h,eq(ty,m,r))
    ensures witness(ds,p,w,g+h,eq(ty,l,r)), wire ==> written(p,w.trace)
{
    let (x,y)=use_premises(ds,wire,p,g,eq(ty,l,m),h,eq(ty,m,r)); let s=replay(y.trace)->Some_0;
    let (a,b)=(s.ths[x.theorem as int],s.ths[y.theorem as int]); let T=theory_of(ds);
    legal_sane(ds); read_equation(T,a,ty,l,m); read_equation(T,b,ty,m,r);
    alpha_same(eq_r(a.c),eq_l(b.c));
    let out=Thm{hyps:term_union(a.hyps,b.hyps),c:comb(*a.c->Comb_0,eq_r(b.c))};
    union_order(a.hyps,b.hyps); union_same(a.hyps,b.hyps);
    assert(nameless(out.c)==eq(ty,l,r)) by { reveal_with_fuel(nameless,3); }
    let w=apply_inference(ds,y.trace,Line::Trans(x.theorem,y.theorem),out);
    if wire { written_trans(p,y.trace,w.trace); }
    after_premise(ds,p,y.trace,w,g+h,eq(ty,l,r)); w
}

proof fn from_comb(ds:Seq<Decl>,wire:bool,p:Trace,g:Set<Term>,h:Set<Term>,a:Ty,b:Ty,f:Term,f2:Term,x:Term,x2:Term) -> (w:Certificate)
    requires presents(ds,p), derivable(ds,wire,g,eq(fun_ty(a,b),f,f2)), derivable(ds,wire,h,eq(a,x,x2))
    ensures witness(ds,p,w,g+h,eq(b,app(f,x),app(f2,x2))), wire ==> written(p,w.trace)
{
    let (i,j)=use_premises(ds,wire,p,g,eq(fun_ty(a,b),f,f2),h,eq(a,x,x2)); let s=replay(j.trace)->Some_0;
    let (th,th2)=(s.ths[i.theorem as int],s.ths[j.theorem as int]); let T=theory_of(ds);
    legal_sane(ds); read_equation(T,th,fun_ty(a,b),f,f2); read_equation(T,th2,a,x,x2);
    let l=comb(eq_l(th.c),eq_l(th2.c)); let r=comb(eq_r(th.c),eq_r(th2.c));
    let ty=fun_ty(a,b); assert(ty->App_1[0]==a && ty->App_1[1]==b);
    mk_eq_is(l,r);
    let out=Thm{hyps:term_union(th.hyps,th2.hyps),c:mk_eq(l,r)};
    union_order(th.hyps,th2.hyps); union_same(th.hyps,th2.hyps);
    let w=apply_inference(ds,j.trace,Line::MkComb(i.theorem,j.theorem),out);
    if wire { written_trans(p,j.trace,w.trace); }
    after_premise(ds,p,j.trace,w,g+h,nameless(out.c)); w
}

proof fn from_eq_mp(ds:Seq<Decl>,wire:bool,p:Trace,g:Set<Term>,h:Set<Term>,x:Term,y:Term) -> (w:Certificate)
    requires presents(ds,p), derivable(ds,wire,g,eq(bool_ty(),x,y)), derivable(ds,wire,h,x)
    ensures witness(ds,p,w,g+h,y), wire ==> written(p,w.trace)
{
    let (i,j)=use_premises(ds,wire,p,g,eq(bool_ty(),x,y),h,x); let s=replay(j.trace)->Some_0;
    let (a,b)=(s.ths[i.theorem as int],s.ths[j.theorem as int]); let T=theory_of(ds);
    legal_sane(ds); read_equation(T,a,bool_ty(),x,y); alpha_same(eq_l(a.c),b.c);
    let out=Thm{hyps:term_union(a.hyps,b.hyps),c:eq_r(a.c)};
    union_order(a.hyps,b.hyps); union_same(a.hyps,b.hyps);
    let w=apply_inference(ds,j.trace,Line::EqMp(i.theorem,j.theorem),out);
    if wire { written_trans(p,j.trace,w.trace); }
    after_premise(ds,p,j.trace,w,g+h,y); w
}

proof fn from_abs(ds:Seq<Decl>,wire:bool,p:Trace,h:Set<Term>,n:Name,a:Ty,b:Ty,x:Term,y:Term) -> (w:Certificate)
    requires presents(ds,p), derivable(ds,wire,h,eq(b,x,y)), is_type(theory_of(ds),a), wire ==> spellable(n) && spell_type(a),
        forall|z:Term| #[trigger] h.contains(z) ==> !is_free(n,a,z)
    ensures witness(ds,p,w,h,eq(fun_ty(a,b),lam(n,a,x),lam(n,a,y))), wire ==> written(p,w.trace)
{
    let i=use_premise(ds,wire,p,h,eq(b,x,y)); let T=theory_of(ds); legal_sane(ds);
    let v=Tm::Var(n,a); let q=append_named(i.trace,T,v); after_syntax(ds,i.trace,q);
    trans_extends(p,i.trace,q); if wire { written_trans(p,i.trace,q); }
    let s=replay(q)->Some_0; let th=s.ths[i.theorem as int];
    read_equation(T,th,b,x,y);
    assert forall|j:int| 0<=j<th.hyps.len() implies !vfree_in(v,#[trigger] th.hyps[j]) by {
        let z=nameless(th.hyps[j]); hs_in(th.hyps,z); assert(h.contains(z)); free_same(th.hyps[j],n,a);
    }
    let l=abs(n,a,eq_l(th.c)); let r=abs(n,a,eq_r(th.c)); mk_eq_is(l,r);
    let out=Thm{hyps:th.hyps,c:mk_eq(l,r)};
    let w=apply_inference(ds,q,Line::AbsR((s.tms.len()-1) as nat,i.theorem),out);
    if wire { written_trans(p,q,w.trace); }
    after_premise(ds,p,q,w,h,nameless(out.c)); w
}

proof fn from_deduct(ds:Seq<Decl>,wire:bool,p:Trace,g:Set<Term>,h:Set<Term>,x:Term,y:Term) -> (w:Certificate)
    requires presents(ds,p), derivable(ds,wire,g,x), derivable(ds,wire,h,y)
    ensures witness(ds,p,w,g.remove(y)+h.remove(x),eq(bool_ty(),x,y)), wire ==> written(p,w.trace)
{
    let (i,j)=use_premises(ds,wire,p,g,x,h,y); let s=replay(j.trace)->Some_0;
    let (a,b)=(s.ths[i.theorem as int],s.ths[j.theorem as int]); let T=theory_of(ds);
    legal_sane(ds); provable_is_typed(T,g,x); type_same(T,a.c); mk_eq_is(a.c,b.c);
    remove_exact(b.c,a.hyps); remove_exact(a.c,b.hyps);
    let (u,v)=(term_remove(b.c,a.hyps),term_remove(a.c,b.hyps));
    union_order(u,v); union_same(u,v);
    let out=Thm{hyps:term_union(u,v),c:mk_eq(a.c,b.c)};
    let w=apply_inference(ds,j.trace,Line::Deduct(i.theorem,j.theorem),out);
    if wire { written_trans(p,j.trace,w.trace); }
    after_premise(ds,p,j.trace,w,g.remove(y)+h.remove(x),nameless(out.c)); w
}

/// Choose an alpha-equivalent spelling of a previously derived conclusion.
pub proof fn select_conclusion(ds:Seq<Decl>,p:Trace,i:nat,h:Set<Term>,c:Term,t:Tm) -> (w:Certificate)
    requires presents(ds,p), statement(replay(p)->Some_0,i,h,c), nameless(t)==c
    ensures witness(ds,p,w,h,c), replay(w.trace)->Some_0.ths[w.theorem as int].c==t,
        spell_named(t) ==> written(p,w.trace)
{
    let T=theory_of(ds); legal_sane(ds); let a=replay(p)->Some_0.ths[i as int];
    assert(proved(T,a)); provable_is_typed(T,h,c);
    let q=append_named(p,T,t); after_syntax(ds,p,q);
    let s=replay(q)->Some_0; let j=(s.tms.len()-1) as nat;
    let eqn=Thm{hyps:seq![],c:mk_eq(t,t)};
    let e=apply_inference(ds,q,Line::Refl(j),eqn);
    let eq_rule=Line::Refl(j);
    assert(e.trace==q.push(eq_rule));
    let es=replay(e.trace)->Some_0;
    assert(es.ths[e.theorem as int]==eqn);
    assert(es.ths[i as int]==a);
    alpha_same(t,a.c);
    let r=Thm{hyps:a.hyps,c:t};
    let w=apply_inference(ds,e.trace,Line::EqMp(e.theorem,i),r);
    assert(w.trace==e.trace.push(Line::EqMp(e.theorem,i)));
    trans_extends(p,q,e.trace); after_premise(ds,p,e.trace,w,h,c);
    if spell_named(t) { written_trans(p,q,e.trace); written_trans(p,e.trace,w.trace); }
    w
}

spec fn sequents(ds:Seq<Decl>) -> Judgement {
    |h:Set<Term>,c:Term| derivable(ds,false,h,c)
}

proof fn closed_axiom(ds:Seq<Decl>)
    ensures rule_axiom(theory_of(ds),sequents(ds))
{
    let T=theory_of(ds); reveal(rule_axiom);
    assert forall|c:Term| #[trigger] T.axioms.contains(c) implies #[trigger] derivable(ds,false,Set::empty(),c) by {
        let out=Set::empty(); let conclusion=c;
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) by {
            let w=from_axiom(ds,p,c);
            assert(witness(ds,p,w,out,conclusion));
        }
        reveal(derivable);
    }
}

proof fn closed_refl(ds:Seq<Decl>)
    ensures rule_refl(theory_of(ds),sequents(ds))
{
    let T=theory_of(ds); reveal(rule_refl);
    assert forall|x:Term,a:Ty| #[trigger] has_type(T,x,a) implies #[trigger] derivable(ds,false,Set::empty(),eq(a,x,x)) by {
        let out=Set::empty(); let conclusion=eq(a,x,x);
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) by {
            let w=from_refl(ds,p,x,a);
            assert(witness(ds,p,w,out,conclusion));
        }
        reveal(derivable);
    }
}

proof fn closed_trans(ds:Seq<Decl>)
    ensures rule_trans(theory_of(ds),sequents(ds))
{
    let T=theory_of(ds); reveal(rule_trans);
    assert forall|g:Set<Term>,h:Set<Term>,a:Ty,x:Term,y:Term,z:Term| #[trigger] derivable(ds,false,g,eq(a,x,y)) && #[trigger] derivable(ds,false,h,eq(a,y,z)) implies #[trigger] derivable(ds,false,g+h,eq(a,x,z)) by {
        let out=g+h; let conclusion=eq(a,x,z);
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) by {
            let w=from_trans(ds,false,p,g,h,a,x,y,z);
            assert(witness(ds,p,w,out,conclusion));
        }
        reveal(derivable);
    }
}

proof fn closed_mk_comb(ds:Seq<Decl>)
    ensures rule_mk_comb(theory_of(ds),sequents(ds))
{
    let T=theory_of(ds); reveal(rule_mk_comb);
    assert forall|g:Set<Term>,h:Set<Term>,a:Ty,b:Ty,f:Term,f2:Term,x:Term,x2:Term| #[trigger] derivable(ds,false,g,eq(fun_ty(a,b),f,f2)) && #[trigger] derivable(ds,false,h,eq(a,x,x2)) implies #[trigger] derivable(ds,false,g+h,eq(b,app(f,x),app(f2,x2))) by {
        let out=g+h; let conclusion=eq(b,app(f,x),app(f2,x2));
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) by {
            let w=from_comb(ds,false,p,g,h,a,b,f,f2,x,x2);
            assert(witness(ds,p,w,out,conclusion));
        }
        reveal(derivable);
    }
}

proof fn closed_abs(ds:Seq<Decl>)
    ensures rule_abs(theory_of(ds),sequents(ds))
{
    let T=theory_of(ds); reveal(rule_abs);
    assert forall|h:Set<Term>,n:Name,a:Ty,b:Ty,x:Term,y:Term| #[trigger] derivable(ds,false,h,eq(b,x,y)) && is_type(T,a) && (forall|z:Term| #[trigger] h.contains(z) ==> !is_free(n,a,z)) implies #[trigger] derivable(ds,false,h,eq(fun_ty(a,b),lam(n,a,x),lam(n,a,y))) by {
        let out=h; let conclusion=eq(fun_ty(a,b),lam(n,a,x),lam(n,a,y));
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) by {
            let w=from_abs(ds,false,p,h,n,a,b,x,y);
            assert(witness(ds,p,w,out,conclusion));
        }
        reveal(derivable);
    }
}

proof fn closed_beta(ds:Seq<Decl>)
    ensures rule_beta(theory_of(ds),sequents(ds))
{
    let T=theory_of(ds); reveal(rule_beta);
    assert forall|n:Name,a:Ty,b:Ty,x:Term| is_type(T,a) && #[trigger] has_type(T,x,b) implies #[trigger] derivable(ds,false,Set::empty(),eq(b,app(lam(n,a,x),Term::Free(n,a)),x)) by {
        let out=Set::empty(); let conclusion=eq(b,app(lam(n,a,x),Term::Free(n,a)),x);
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) by {
            let w=from_beta(ds,p,n,a,x,b);
            assert(witness(ds,p,w,out,conclusion));
        }
        reveal(derivable);
    }
}

proof fn closed_assume(ds:Seq<Decl>)
    ensures rule_assume(theory_of(ds),sequents(ds))
{
    let T=theory_of(ds); reveal(rule_assume);
    assert forall|x:Term| #[trigger] has_type(T,x,bool_ty()) implies #[trigger] derivable(ds,false,set![x],x) by {
        let out=set![x]; let conclusion=x;
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) by {
            let w=from_assume(ds,p,x);
            assert(witness(ds,p,w,out,conclusion));
        }
        reveal(derivable);
    }
}

proof fn closed_eq_mp(ds:Seq<Decl>)
    ensures rule_eq_mp(theory_of(ds),sequents(ds))
{
    let T=theory_of(ds); reveal(rule_eq_mp);
    assert forall|g:Set<Term>,h:Set<Term>,x:Term,y:Term| #[trigger] derivable(ds,false,g,eq(bool_ty(),x,y)) && #[trigger] derivable(ds,false,h,x) implies #[trigger] derivable(ds,false,g+h,y) by {
        let out=g+h; let conclusion=y;
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) by {
            let w=from_eq_mp(ds,false,p,g,h,x,y);
            assert(witness(ds,p,w,out,conclusion));
        }
        reveal(derivable);
    }
}

proof fn closed_deduct(ds:Seq<Decl>)
    ensures rule_deduct(theory_of(ds),sequents(ds))
{
    let T=theory_of(ds); reveal(rule_deduct);
    assert forall|g:Set<Term>,h:Set<Term>,x:Term,y:Term| #[trigger] derivable(ds,false,g,x) && #[trigger] derivable(ds,false,h,y) implies #[trigger] derivable(ds,false,g.remove(y)+h.remove(x),eq(bool_ty(),x,y)) by {
        let out=g.remove(y)+h.remove(x); let conclusion=eq(bool_ty(),x,y);
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) by {
            let w=from_deduct(ds,false,p,g,h,x,y);
            assert(witness(ds,p,w,out,conclusion));
        }
        reveal(derivable);
    }
}

proof fn closed_inst(ds:Seq<Decl>)
    ensures rule_inst(theory_of(ds),sequents(ds))
{
    let T=theory_of(ds); reveal(rule_inst);
    assert forall|h:Set<Term>,c:Term,s:spec_fn(Name,Ty)->Term| #[trigger] derivable(ds,false,h,c) && (forall|n:Name,ty:Ty| is_type(T,ty) ==> has_type(T,#[trigger] s(n,ty),ty)) implies derivable(ds,false,h.map(|x:Term| subst(s,x)),#[trigger] subst(s,c)) by {
        let out=h.map(|x:Term| subst(s,x)); let conclusion=subst(s,c);
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) by {
            let w={ let w=use_premise(ds,false,p,h,c); let r=crate::trace::substitutions::from_inst(ds,w.trace,w.theorem,h,c,s); after_premise(ds,p,w.trace,r,out,conclusion); r };
            assert(witness(ds,p,w,out,conclusion));
        }
        reveal(derivable);
    }
}

proof fn closed_inst_type(ds:Seq<Decl>)
    ensures rule_inst_type(theory_of(ds),sequents(ds))
{
    let T=theory_of(ds); reveal(rule_inst_type);
    assert forall|h:Set<Term>,c:Term,s:spec_fn(Name)->Ty| #[trigger] derivable(ds,false,h,c) && (forall|n:Name| is_type(T,#[trigger] s(n))) implies derivable(ds,false,h.map(|x:Term| subst_tys(s,x)),#[trigger] subst_tys(s,c)) by {
        let out=h.map(|x:Term| subst_tys(s,x)); let conclusion=subst_tys(s,c);
        assert forall|p:Trace| #[trigger] presents(ds,p) implies exists|w:Certificate| #[trigger] witness(ds,p,w,out,conclusion) by {
            let w={ let w=use_premise(ds,false,p,h,c); let r=crate::trace::substitutions::from_inst_type(ds,w.trace,w.theorem,h,c,s); after_premise(ds,p,w.trace,r,out,conclusion); r };
            assert(witness(ds,p,w,out,conclusion));
        }
        reveal(derivable);
    }
}

/// Extend any presentation of the declarations with a proof of the given HOL sequent.
pub proof fn derive(ds:Seq<Decl>,p:Trace,h:Set<Term>,c:Term) -> (w:Certificate)
    requires presents(ds,p), proves(theory_of(ds),h,c)
    ensures witness(ds,p,w,h,c)
{
    let T=theory_of(ds); let P=sequents(ds);
    closed_axiom(ds); closed_refl(ds); closed_trans(ds); closed_mk_comb(ds); closed_abs(ds); closed_beta(ds); closed_assume(ds); closed_eq_mp(ds); closed_deduct(ds); closed_inst(ds); closed_inst_type(ds);
    rules_split(T,P); assert(closed_under_rules(T,P)); assert(P(h,c));
    use_premise(ds,false,p,h,c)
}

}
