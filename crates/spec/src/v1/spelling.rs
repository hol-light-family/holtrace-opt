//! Names that a HOLTrace 1 file can contain, and a renaming of all other variables to
//! such names. The proofs show that the renaming preserves derivations.
use crate::hol::*;
use crate::trace::syntax::*;
use crate::trace::hol_facts::*;
use vstd::prelude::*;

verus! {

pub open spec fn spellable(n: Name) -> bool { n.len() > 0 && crate::spelling::printable_name(n) }

pub open spec fn spell_type(t: Ty) -> bool
    decreases t
{
    match t {
        Ty::Var(n) => spellable(n),
        Ty::App(n,args) => spellable(n) && forall|i:int| 0<=i<args.len() ==> spell_type(#[trigger] args[i]),
    }
}

pub open spec fn spell_term(t: Term) -> bool
    decreases t
{
    match t {
        Term::Free(n,a) | Term::Const(n,a) => spellable(n) && spell_type(a),
        Term::Bound(_) => true,
        Term::App(f,x) => spell_term(*f) && spell_term(*x),
        Term::Lam(a,b) => spell_type(a) && spell_term(*b),
    }
}

pub open spec fn spell_named(t: Tm) -> bool
    decreases t
{
    match t {
        Tm::Var(n,a) | Tm::Const(n,a) => spellable(n) && spell_type(a),
        Tm::Comb(f,x) => spell_named(*f) && spell_named(*x),
        Tm::Abs(n,a,b) => spellable(n) && spell_type(a) && spell_named(*b),
    }
}

pub proof fn spell_fun(a: Ty, b: Ty)
    ensures spell_type(fun_ty(a,b)) == (spell_type(a) && spell_type(b)), spell_type(bool_ty()),
        spellable(n_fun()), spellable(n_bool()), spellable(name("="))
{
    crate::trace::syntax_facts::names();
    let args=seq![a,b]; assert(args[0]==a && args[1]==b);
    assert forall|i:int| 0<=i<3 implies 32 <= #[trigger] n_fun()[i] <= 126 by {
        if i==0 {} else if i==1 {} else {}
    }
    assert forall|i:int| 0<=i<4 implies 32 <= #[trigger] n_bool()[i] <= 126 by {
        if i==0 {} else if i==1 {} else if i==2 {} else {}
    }
    assert forall|i:int| 0<=i<2 implies #[trigger] args[i]==a || args[i]==b by {
        if i!=0 { assert(i==1); }
    }
}

pub proof fn type_spelling(t: Tm)
    requires spell_named(t)
    ensures spell_type(type_of(t))
    decreases t
{
    match t {
        Tm::Comb(f,_) => {
            type_spelling(*f);
            if is_fun(type_of(*f)) { assert(spell_type(type_of(*f)->App_1[1])); }
        }
        Tm::Abs(_,a,b) => { type_spelling(*b); spell_fun(a,type_of(*b)); }
        _ => {}
    }
}

/// Encode a byte string in letters after a prefix longer than the protected names.
pub open spec fn hexadecimal(n: Name) -> Name {
    Seq::new(2*n.len(), |i:int| {
        let v = n[i/2] as int;
        (65 + if i % 2 == 0 { v / 16 } else { v % 16 }) as u8
    })
}

pub open spec fn rename_name(limit: nat, n: Name) -> Name {
    if spellable(n) && n.len()<=limit { n }
    else { Seq::new(limit+1, |_:int| b'x') + hexadecimal(n) }
}

pub proof fn renamed_name(limit:nat,n:Name)
    ensures spellable(rename_name(limit,n))
{
    if !spellable(n) || n.len()>limit {
        let m=rename_name(limit,n);
        assert forall|i:int| 0<=i<m.len() implies 32 <= #[trigger] m[i] <=126 by {
            if i<=limit { assert(m[i]==b'x'); }
            else {
                let k=i-limit-1; let d=n[k/2] as int;
                assert(m[i]==hexadecimal(n)[k]);
                assert(0<=d/16<16 && 0<=d%16<16);
            }
        }
    }
}

pub proof fn rename_injective(limit:nat,a:Name,b:Name)
    requires rename_name(limit,a)==rename_name(limit,b)
    ensures a==b
{
    if !spellable(a) || a.len()>limit {
        let prefix = limit+1;
        let m=rename_name(limit,a);
        assert(m.len()==prefix+2*a.len());
        if spellable(b) && b.len()<=limit { assert(m.len()==b.len()); }
        assert(m.len()==prefix+2*b.len());
        assert(a.len()==b.len());
        assert forall|i:int| 0<=i<a.len() implies #[trigger] a[i]==b[i] by {
            assert(m[prefix+2*i]==hexadecimal(a)[2*i] && m[prefix+2*i]==hexadecimal(b)[2*i]);
            assert(m[prefix+2*i+1]==hexadecimal(a)[2*i+1] && m[prefix+2*i+1]==hexadecimal(b)[2*i+1]);
            let (u,v)=(a[i] as int,b[i] as int);
            assert(u/16==v/16 && u%16==v%16);
        }
        assert(a =~= b);
    }
}

pub open spec fn unrename_name(limit:nat,n:Name) -> Name { choose|a:Name| rename_name(limit,a)==n }

pub proof fn original_name(limit:nat,n:Name)
    ensures unrename_name(limit,rename_name(limit,n))==n
{
    let m=rename_name(limit,n);
    assert(exists|a:Name| rename_name(limit,a)==m);
    rename_injective(limit,unrename_name(limit,m),n);
}

pub open spec fn rename_ty(limit:nat,a:Ty) -> Ty {
    subst_ty(|n:Name| Ty::Var(rename_name(limit,n)),a)
}

pub open spec fn unrename_ty(limit:nat,a:Ty) -> Ty {
    subst_ty(|n:Name| Ty::Var(unrename_name(limit,n)),a)
}

pub proof fn original_type(limit:nat,a:Ty)
    ensures unrename_ty(limit,rename_ty(limit,a))==a
    decreases a
{
    match a {
        Ty::Var(n) => original_name(limit,n),
        Ty::App(_,args) => {
            let b=rename_ty(limit,a); let c=unrename_ty(limit,b);
            assert forall|i:int| 0<=i<args.len() implies c->App_1[i] == #[trigger] args[i] by {
                original_type(limit,args[i]); assert(b->App_1[i]==rename_ty(limit,args[i]));
            }
            assert(c->App_1 =~= args);
        }
    }
}

pub open spec fn rename(limit:nat,p:Term) -> Term
    decreases p
{
    match p {
        Term::Free(n,a) => Term::Free(rename_name(limit,n),rename_ty(limit,a)),
        Term::Bound(_) => p,
        Term::Const(n,a) => Term::Const(n,rename_ty(limit,a)),
        Term::App(f,x) => app(rename(limit,*f),rename(limit,*x)),
        Term::Lam(a,b) => Term::Lam(rename_ty(limit,a),Box::new(rename(limit,*b))),
    }
}


pub open spec fn prepared(limit:nat,T:Theory) -> bool {
    &&& forall|n:Name| #[trigger] T.tys.dom().contains(n) ==> spellable(n)
    &&& forall|n:Name| #[trigger] T.consts.dom().contains(n) ==> spellable(n)
    &&& forall|p:Term| #[trigger] T.axioms.contains(p) ==> rename(limit,p)==p && spell_term(p)
}

pub proof fn renamed_fun(limit:nat,a:Ty,b:Ty)
    ensures rename_ty(limit,fun_ty(a,b))==fun_ty(rename_ty(limit,a),rename_ty(limit,b)),
        rename_ty(limit,bool_ty())==bool_ty()
{
    ty_subst_fun(|n:Name| Ty::Var(rename_name(limit,n)),a,b);
}

pub proof fn renamed_eq(limit:nat,a:Ty,l:Term,r:Term)
    ensures rename(limit,eq(a,l,r))==eq(rename_ty(limit,a),rename(limit,l),rename(limit,r))
{
    renamed_fun(limit,a,bool_ty()); renamed_fun(limit,a,fun_ty(a,bool_ty()));
    reveal_with_fuel(rename,3);
}

proof fn bind_renames(limit:nat,t:Term,k:nat,n:Name,a:Ty)
    ensures rename(limit,bind(t,k,n,a))==bind(rename(limit,t),k,rename_name(limit,n),rename_ty(limit,a))
    decreases t
{
    match t {
        Term::Free(m,b) => {
            if rename_name(limit,n)==rename_name(limit,m) && rename_ty(limit,a)==rename_ty(limit,b) {
                rename_injective(limit,n,m); original_type(limit,a); original_type(limit,b);
            }
        }
        Term::App(f,x) => { bind_renames(limit,*f,k,n,a); bind_renames(limit,*x,k,n,a); }
        Term::Lam(_,b) => bind_renames(limit,*b,k+1,n,a),
        _ => {}
    }
}

pub proof fn renamed_lam(limit:nat,n:Name,a:Ty,p:Term)
    ensures rename(limit,lam(n,a,p))==lam(rename_name(limit,n),rename_ty(limit,a),rename(limit,p))
{ bind_renames(limit,p,0,n,a); }

pub proof fn renamed_free(limit:nat,n:Name,a:Ty,p:Term)
    ensures not_free(n,a,p) ==> not_free(rename_name(limit,n),rename_ty(limit,a),rename(limit,p))
{ bind_renames(limit,p,0,n,a); }

/// The substitution on renamed variables. Off the image of the renaming it is the identity.
pub open spec fn term_transport(limit:nat,T:Theory,s:spec_fn(Name,Ty)->Term) -> spec_fn(Name,Ty)->Term {
    |n:Name,a:Ty| {
        let m=unrename_name(limit,n); let b=unrename_ty(limit,a);
        if rename_name(limit,m)==n && rename_ty(limit,b)==a {
            rename(limit,s(m,b))
        } else { Term::Free(n,a) }
    }
}
pub open spec fn type_transport(limit:nat,s:spec_fn(Name)->Ty) -> spec_fn(Name)->Ty {
    |n:Name| {
        let m=unrename_name(limit,n);
        if rename_name(limit,m)==n { rename_ty(limit,s(m)) } else { Ty::Var(n) }
    }
}

pub proof fn inst_renames(limit:nat,T:Theory,s:spec_fn(Name,Ty)->Term,p:Term)
    ensures rename(limit,subst(s,p))==subst(term_transport(limit,T,s),rename(limit,p))
    decreases p
{
    match p {
        Term::Free(n,a) => { original_name(limit,n); original_type(limit,a); }
        Term::App(f,x) => { inst_renames(limit,T,s,*f); inst_renames(limit,T,s,*x); }
        Term::Lam(_,b) => inst_renames(limit,T,s,*b),
        _ => {}
    }
}

proof fn tyinst_renames(limit:nat,s:spec_fn(Name)->Ty,a:Ty)
    ensures rename_ty(limit,subst_ty(s,a))==subst_ty(type_transport(limit,s),rename_ty(limit,a))
    decreases a
{
    match a {
        Ty::Var(n) => original_name(limit,n),
        Ty::App(_,args) => {
            let b=rename_ty(limit,subst_ty(s,a)); let c=subst_ty(type_transport(limit,s),rename_ty(limit,a));
            assert forall|i:int| 0<=i<args.len() implies b->App_1[i]==#[trigger] c->App_1[i] by {
                tyinst_renames(limit,s,args[i]);
                assert(subst_ty(s,a)->App_1[i]==subst_ty(s,args[i]));
                assert(rename_ty(limit,a)->App_1[i]==rename_ty(limit,args[i]));
            }
            assert(b->App_1 =~= c->App_1);
        }
    }
}

pub proof fn inst_type_renames(limit:nat,s:spec_fn(Name)->Ty,p:Term)
    ensures rename(limit,subst_tys(s,p))==subst_tys(type_transport(limit,s),rename(limit,p))
    decreases p
{
    match p {
        Term::Free(_,a) | Term::Const(_,a) => tyinst_renames(limit,s,a),
        Term::App(f,x) => { inst_type_renames(limit,s,*f); inst_type_renames(limit,s,*x); }
        Term::Lam(a,b) => { tyinst_renames(limit,s,a); inst_type_renames(limit,s,*b); }
        _ => {}
    }
}

pub proof fn renamed_type_ok(limit:nat,T:Theory,a:Ty)
    requires is_type(T,a), prepared(limit,T)
    ensures is_type(T,rename_ty(limit,a)), spell_type(rename_ty(limit,a)), is_type(T,unrename_ty(limit,a))
    decreases a
{
    match a {
        Ty::Var(n) => renamed_name(limit,n),
        Ty::App(n,args) => {
            assert(T.tys.dom().contains(n));
            let b=rename_ty(limit,a); let c=unrename_ty(limit,a);
            assert forall|i:int| 0<=i<args.len() implies is_type(T,#[trigger] b->App_1[i])
                && spell_type(b->App_1[i]) && is_type(T,c->App_1[i]) by {
                renamed_type_ok(limit,T,args[i]); assert(c->App_1[i]==unrename_ty(limit,args[i]));
            }
            assert forall|i:int| 0<=i<c->App_1.len() implies is_type(T,#[trigger] c->App_1[i]) by {
                renamed_type_ok(limit,T,args[i]);
            }
        }
    }
}

pub proof fn rename_typing_env(limit:nat,T:Theory,p:Term,env:Seq<Ty>)
    requires sane(T), prepared(limit,T), envs_ok(T,env), typing(T,env,p) is Some
    ensures typing(T,env.map_values(|a:Ty| rename_ty(limit,a)),rename(limit,p))
        == Some(rename_ty(limit,typing(T,env,p)->Some_0)), spell_term(rename(limit,p))
    decreases p
{
    let f=|n:Name| Ty::Var(rename_name(limit,n));
    let renenv=env.map_values(|a:Ty| rename_ty(limit,a));
    match p {
        Term::Free(n,a) => { renamed_name(limit,n); renamed_type_ok(limit,T,a); }
        Term::Const(n,a) => {
            assert(T.consts.dom().contains(n)); renamed_type_ok(limit,T,a);
            let g=choose|g:spec_fn(Name)->Ty| a==#[trigger] subst_ty(g,T.consts[n]);
            ty_subst_twice(f,g,T.consts[n]);
            let z=|n:Name| subst_ty(f,g(n));
            assert(subst_ty(z,T.consts[n])==rename_ty(limit,a));
            assert(exists|e:spec_fn(Name)->Ty| rename_ty(limit,a)==#[trigger] subst_ty(e,T.consts[n]));
        }
        Term::App(g,x) => {
            rename_typing_env(limit,T,*g,env); rename_typing_env(limit,T,*x,env);
            let a=typing(T,env,*x)->Some_0; let b=typing(T,env,p)->Some_0;
            renamed_fun(limit,a,b);
            assert(fun_ty(rename_ty(limit,a),rename_ty(limit,b))->App_1[1]==rename_ty(limit,b));
        }
        Term::Lam(a,b) => {
            rename_typing_env(limit,T,*b,env.push(a)); renamed_type_ok(limit,T,a);
            renamed_fun(limit,a,typing(T,env.push(a),*b)->Some_0);
            assert(env.push(a).map_values(|x:Ty| rename_ty(limit,x)) =~= renenv.push(rename_ty(limit,a)));
        }
        Term::Bound(_) => {}
    }
}

pub proof fn rename_typing(limit:nat,T:Theory,p:Term)
    requires sane(T), prepared(limit,T), typing(T,seq![],p) is Some
    ensures has_type(T,rename(limit,p),rename_ty(limit,typing(T,seq![],p)->Some_0)), spell_term(rename(limit,p))
{
    rename_typing_env(limit,T,p,seq![]);
    assert(Seq::<Ty>::empty().map_values(|a:Ty| rename_ty(limit,a)) =~= seq![]);
}

pub proof fn term_transport_good(limit:nat,T:Theory,s:spec_fn(Name,Ty)->Term)
    requires good_terms(T,s), sane(T), prepared(limit,T)
    ensures good_terms(T,term_transport(limit,T,s)),
        forall|n:Name,a:Ty| spellable(n) && spell_type(a) && is_type(T,a)
            ==> spell_term(#[trigger] term_transport(limit,T,s)(n,a))
{
    let z=term_transport(limit,T,s);
    assert forall|n:Name,a:Ty| is_type(T,a) implies has_type(T,#[trigger] z(n,a),a)
        && (spellable(n) && spell_type(a) ==> spell_term(z(n,a))) by {
        let m=unrename_name(limit,n); let b=unrename_ty(limit,a);
        if rename_name(limit,m)==n && rename_ty(limit,b)==a {
            renamed_type_ok(limit,T,a);
            assert(has_type(T,s(m,b),b));
            rename_typing(limit,T,s(m,b));
        }
    }
}

pub proof fn type_transport_good(limit:nat,T:Theory,s:spec_fn(Name)->Ty)
    requires good_types(T,s), prepared(limit,T)
    ensures good_types(T,type_transport(limit,s)),
        forall|n:Name| spellable(n) ==> spell_type(#[trigger] type_transport(limit,s)(n))
{
    let z=type_transport(limit,s);
    assert forall|n:Name| is_type(T,#[trigger] z(n)) && (spellable(n) ==> spell_type(z(n))) by {
        let m=unrename_name(limit,n);
        if rename_name(limit,m)==n { assert(is_type(T,s(m))); renamed_type_ok(limit,T,s(m)); }
    }
}


/// These predicates concern the names in input syntax alone.
pub open spec fn protected_type(k:nat,a:Ty) -> bool
    decreases a
{
    match a {
        Ty::Var(n) => spellable(n) && n.len()<=k,
        Ty::App(n,l) => spellable(n) && forall|i:int| 0<=i<l.len() ==> protected_type(k,#[trigger] l[i]),
    }
}

pub open spec fn protected_term(k:nat,p:Term) -> bool
    decreases p
{
    match p {
        Term::Free(n,a) => spellable(n) && n.len()<=k && protected_type(k,a),
        Term::Const(n,a) => spellable(n) && protected_type(k,a),
        Term::Bound(_) => true,
        Term::App(f,x) => protected_term(k,*f) && protected_term(k,*x),
        Term::Lam(a,b) => protected_type(k,a) && protected_term(k,*b),
    }
}

pub open spec fn protected_decl(k:nat,d:Decl) -> bool {
    match d {
        Decl::Axiom(c) => protected_term(k,c),
        Decl::Const(n,a,c) => spellable(n) && protected_term(k,c) && protected_type(k,a),
        Decl::Type { n,vars,abs,rep,a,p } => {
            &&& spellable(n) && spellable(abs) && spellable(rep)
            &&& forall|i:int| 0<=i<vars.len() ==> spellable(#[trigger] vars[i]) && vars[i].len()<=k
            &&& crate::v1::write::delimitable(seq![n,abs,rep]+vars)
            &&& protected_type(k,a) && protected_term(k,p)
        },
    }
}

pub proof fn fixed_type(k:nat,a:Ty)
    requires protected_type(k,a)
    ensures rename_ty(k,a)==a, spell_type(a)
    decreases a
{
    if let Ty::App(n,l)=a {
        let b=rename_ty(k,a);
        assert forall|i:int| 0<=i<l.len() implies b->App_1[i]==#[trigger] l[i] && spell_type(l[i])
            by { fixed_type(k,l[i]); }
        assert(b->App_1 =~= l);
    }
}

pub proof fn fixed_term(k:nat,p:Term)
    requires protected_term(k,p)
    ensures rename(k,p)==p, spell_term(p)
    decreases p
{
    match p {
        Term::Free(_,a) | Term::Const(_,a) => fixed_type(k,a),
        Term::App(f,x) => { fixed_term(k,*f); fixed_term(k,*x); }
        Term::Lam(a,b) => { fixed_type(k,a); fixed_term(k,*b); }
        _ => {}
    }
}

proof fn protected_fun(k:nat,a:Ty,b:Ty)
    requires protected_type(k,a), protected_type(k,b)
    ensures protected_type(k,fun_ty(a,b)), protected_type(k,bool_ty())
{
    spell_fun(a,b); let args=seq![a,b];
    assert forall|i:int| 0<=i<2 implies protected_type(k,#[trigger] args[i])
        by { if i==0 { assert(args[i]==a); } else { assert(args[i]==b); } }
}

proof fn protected_eq(k:nat,a:Ty,l:Term,r:Term)
    requires protected_term(k,l), protected_term(k,r), protected_type(k,a)
    ensures protected_term(k,eq(a,l,r))
{
    let b=bool_ty(); spell_fun(a,b);
    assert(protected_type(k,b)); protected_fun(k,a,b); protected_fun(k,a,fun_ty(a,b));
    reveal_with_fuel(protected_term,4);
}

proof fn declaration_terms(k:nat,d:Decl,c:Term)
    requires k>=1, protected_decl(k,d), crate::trace::sound::new_axiom(d,c)
    ensures protected_term(k,c)
{
    match d {
        Decl::Axiom(_) => {}
        Decl::Const(n,a,body) => protected_eq(k,a,Term::Const(n,a),body),
        Decl::Type { n,vars,abs,rep,a,p } => {
            let b=new_type(n,vars);
            let vs=b->App_1;
            assert(vs.len()==vars.len());
            assert forall|i:int| 0<=i<vs.len() implies protected_type(k,#[trigger] vs[i])
                by { assert(vs[i]==Ty::Var(vars[i])); }
            assert(protected_type(k,b)); protected_fun(k,a,b); protected_fun(k,b,a);
            let to=Term::Const(abs,fun_ty(a,b)); let from=Term::Const(rep,fun_ty(b,a));
            assert(protected_term(k,to) && protected_term(k,from));
            let x=Term::Free(n_a(),b); let y=Term::Free(n_r(),a);
            crate::trace::syntax_facts::names();
            assert(protected_term(k,x) && protected_term(k,y));
            assert(protected_term(k,app(from,x)) && protected_term(k,app(to,y)));
            protected_eq(k,b,app(to,app(from,x)),x);
            protected_eq(k,a,app(from,app(to,y)),y);
            protected_eq(k,bool_ty(),app(p,y),eq(a,app(from,app(to,y)),y));
        }
    }
}

pub open spec fn protected_decls(k:nat,ds:Seq<Decl>) -> bool {
    forall|i:int| 0<=i<ds.len() ==> protected_decl(k,#[trigger] ds[i])
}

pub proof fn prepare(k:nat,ds:Seq<Decl>)
    requires k>=1, protected_decls(k,ds)
    ensures prepared(k,theory_of(ds))
    decreases ds.len()
{
    if ds.len()==0 {
        crate::trace::syntax_facts::names(); spell_fun(bool_ty(),bool_ty());
        assert forall|i:int| 0<=i<3 implies 32<=#[trigger] n_ind()[i]<=126 by {
            if i==0 {} else if i==1 {} else {}
        }
        assert(spellable(n_ind()) && spellable(n_select()));
    } else {
        let es=ds.drop_last(); let d=ds.last(); let T=theory_of(es);
        assert forall|i:int| 0<=i<es.len() implies protected_decl(k,#[trigger] es[i]) by { assert(ds[i]==es[i]); }
        prepare(k,es);
        assert(protected_decl(k,d)) by { assert(ds[ds.len()-1]==d); }
        match d { _ => {} }
        assert forall|c:Term| #[trigger] theory_of(ds).axioms.contains(c) implies rename(k,c)==c && spell_term(c) by {
            if !T.axioms.contains(c) {
                assert(crate::trace::sound::new_axiom(d,c));
                declaration_terms(k,d,c); fixed_term(k,c);
            }
        }
    }
}

}
