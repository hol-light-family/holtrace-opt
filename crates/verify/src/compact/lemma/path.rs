//! The theorem search net distinguishes alpha-normal constructor paths. A
//! free variable is a wildcard, and a bound variable carries its depth.
use super::*;
use holtrace_spec::compact::lemma::net;
use holtrace_spec::hol::{self,Term};
use vstd::prelude::*;

verus! {

pub(crate) open spec fn under(env:Seq<Tm>,t:Term,d:nat) -> Term
    decreases env.len()
{
    if env.len()==0 { t } else {
        let v=env.last();
        under(env.drop_last(),hol::bind(t,d,v->Var_0,v->Var_1),d+1)
    }
}

pub(crate) proof fn under_comb(env:Seq<Tm>,f:Term,x:Term,d:nat)
    ensures under(env,hol::app(f,x),d)==hol::app(under(env,f,d),under(env,x,d))
    decreases env.len()
{
    if env.len()>0 {
        let v=env.last();
        under_comb(env.drop_last(),hol::bind(f,d,v->Var_0,v->Var_1),hol::bind(x,d,v->Var_0,v->Var_1),d+1);
    }
}

pub(crate) proof fn under_lam(env:Seq<Tm>,a:hol::Ty,b:Term,d:nat)
    ensures under(env,Term::Lam(a,Box::new(b)),d)==Term::Lam(a,Box::new(under(env,b,d+1)))
    decreases env.len()
{
    if env.len()>0 {
        let v=env.last();
        under_lam(env.drop_last(),a,hol::bind(b,d+1,v->Var_0,v->Var_1),d+1);
    }
}

pub(crate) proof fn constant(env:Seq<Tm>,n:hol::Name,y:hol::Ty,d:nat)
    ensures under(env,Term::Const(n,y),d)==Term::Const(n,y)
    decreases env.len()
{ if env.len()>0 {constant(env.drop_last(),n,y,d+1);} }

pub(super) proof fn bound(env:Seq<Tm>,index:nat,d:nat)
    ensures under(env,Term::Bound(index),d)==Term::Bound(index)
    decreases env.len()
{ if env.len()>0 {bound(env.drop_last(),index,d+1);} }

pub(super) proof fn var_under(env:Seq<Tm>,v:Tm,d:nat)
    requires v is Var
    ensures path_is_atom(under(env,nameless(v),d))
    decreases env.len()
{
    if env.len()>0 {
        let b=env.last();
        let t=hol::bind(nameless(v),d,b->Var_0,b->Var_1);
        if t is Bound {
            bound(env.drop_last(),d,d+1);
        } else {
            assert(t==nameless(v));
            var_under(env.drop_last(),v,d+1);
        }
    }
}

pub(super) open spec fn path_is_atom(t:Term) -> bool { t is Free || t is Bound }

pub(crate) open spec fn variables_only(a:&Arena, env:Seq<u32>) -> bool {
    valid_ids(a,env) && forall|i:int| 0<=i<env.len() ==> a.mv@[(#[trigger] env[i]) as int] is Var
}

pub(crate) fn variable(a:&Arena,env:&Vec<u32>,v:u32) -> (r:Option<usize>)
    requires a.wf(),v<a.mv@.len(),a.mv@[v as int] is Var,variables_only(a,env@)
    ensures under(terms(a,env@),nameless(a.mv@[v as int]),0)==match r {
        Some(i)=>Term::Bound(i as nat), None=>nameless(a.mv@[v as int])
    }
{
    let mut i=env.len();
    assert(env@.take(i as int) =~= env@);
    while i>0
        invariant a.wf(),v<a.mv@.len(),i<=env.len(),variables_only(a,env@),a.mv@[v as int] is Var,
            under(terms(a,env@),nameless(a.mv@[v as int]),0)
            == under(terms(a,env@.take(i as int)),nameless(a.mv@[v as int]),(env.len()-i) as nat),
        decreases i
    {
        let id=env[i-1];
        proof {
            let es=terms(a,env@.take(i as int));
            let es0=terms(a,env@.take(i-1));
            assert(es.drop_last() =~= es0);
            assert(es.last()==a.mv@[id as int]);
            a.inj(id as int,v as int);
            if id==v {bound(es0,(env.len()-i) as nat,(env.len()-i+1) as nat);}
        }
        if id==v {return Some(env.len()-i);}
        i-=1;
    }
    None
}

#[derive(Clone,Copy)]
pub(crate) enum Token { Var, Const(u32,u32), Bound(usize), App, Lam }

impl Token {
    pub(crate) open spec fn value(self,a:&Arena)->net::Token {
        match self {
            Self::Var=>net::Token::Var,Self::Const(n,y)=>net::Token::Const(a.nv@[n as int],a.tv@[y as int]),
            Self::Bound(i)=>net::Token::Bound(i as nat),Self::App=>net::Token::App,Self::Lam=>net::Token::Lam,
        }
    }
    pub(crate) open spec fn valid(self,a:&Arena)->bool {
        match self { Self::Const(n,y)=>n<a.nv@.len()&&y<a.tv@.len(), _=>true }
    }
    pub(crate) open spec fn code(self) -> u128 {
        match self {
            Token::Var => 0,
            Token::App => 1,
            Token::Lam => 2,
            Token::Const(n,y) => (3int + n * 4294967296int + y) as u128,
            Token::Bound(i) => (18446744073709551619int + i) as u128,
        }
    }

    pub(crate) fn encode(self) -> (code:u128)
        ensures code==self.code()
    {
        match self {
            Token::Var => 0,
            Token::App => 1,
            Token::Lam => 2,
            Token::Const(n,y) => 3 + (n as u128)*4294967296 + y as u128,
            Token::Bound(i) => 18446744073709551619u128 + i as u128,
        }
    }

}

pub(crate) open spec fn tokens(a:&Arena,xs:Seq<Token>)->Seq<net::Token> {xs.map_values(|x:Token|x.value(a))}
pub(crate) open spec fn valid_tokens(a:&Arena,xs:Seq<Token>)->bool {
    forall|i:int| 0<=i<xs.len() ==> (#[trigger] xs[i]).valid(a)
}

pub(crate) open spec fn codes(ts: Seq<Token>) -> Seq<u128> {
    ts.map_values(|t:Token|t.code())
}

pub(crate) fn encode_path(ts:&Vec<Token>) -> (out:Vec<u128>)
    ensures out@ == codes(ts@)
{
    let mut out=Vec::new();
    for i in 0..ts.len()
        invariant out@ == codes(ts@.take(i as int))
    {
        out.push(ts[i].encode());
        assert(out@ =~= codes(ts@.take(i+1)));
    }
    assert(ts@.take(ts@.len() as int) =~= ts@);
    out
}

pub(crate) proof fn code_value(a:&Arena, l:Token, r:Token)
    requires a.wf(),l.valid(a),r.valid(a)
    ensures (l.code()==r.code()) <==> (l.value(a)==r.value(a))
{
    if let (Token::Const(n,y),Token::Const(m,z))=(l,r) {
        a.inj_name(n as int,m as int);
        a.inj_ty(y as int,z as int);
    }
}

pub(crate) proof fn path_keys(a:&Arena,p:Seq<Token>,q:Seq<Token>)
    requires a.wf(),valid_tokens(a,p),valid_tokens(a,q)
    ensures (codes(p)==codes(q)) <==> (tokens(a,p)==tokens(a,q))
{
    let pc=codes(p); let qc=codes(q);
    let pv=tokens(a,p); let qv=tokens(a,q);
    assert(pc.len()==p.len() && qc.len()==q.len());
    assert(pv.len()==p.len() && qv.len()==q.len());
    if pc==qc {
        assert(p.len()==q.len() && pv.len()==qv.len());
        assert forall|i:int| 0<=i<pv.len() implies pv[i]==qv[i] by {
            assert(p[i].valid(a) && q[i].valid(a));
            assert(pc[i]==qc[i]);
            code_value(a,p[i],q[i]);
        }
        assert(pv =~= qv);
    }
    if pv==qv {
        assert(p.len()==q.len() && pc.len()==qc.len());
        assert forall|i:int| 0<=i<pc.len() implies pc[i]==qc[i] by {
            assert(p[i].valid(a) && q[i].valid(a));
            assert(pv[i]==qv[i]);
            code_value(a,p[i],q[i]);
        }
        assert(pc =~= qc);
    }
}

fn append_path(a:&Arena,t:u32,env:&mut Vec<u32>,out:&mut Vec<Token>)
    requires a.wf(),t<a.mv@.len(),variables_only(a,old(env)@),valid_tokens(a,old(out)@)
    ensures final(env)@==old(env)@,valid_tokens(a,final(out)@),
        tokens(a,final(out)@)==tokens(a,old(out)@)+net::path(under(terms(a,old(env)@),nameless(a.mv@[t as int]),0))
    decreases t
{
    match a.node(t) {
        TmNode::Var(..)=>{
            let i=variable(a,env,t);
            let x=match i {Some(n)=>Token::Bound(n),None=>Token::Var};
            out.push(x);
        },
        TmNode::Const(n,y)=>{
            proof {constant(terms(a,env@),a.nv@[n as int],a.tv@[y as int],0);}
            out.push(Token::Const(n,y));
        },
        TmNode::Comb(f,x)=>{
            out.push(Token::App);
            append_path(a,f,env,out);append_path(a,x,env,out);
            proof {under_comb(terms(a,env@),nameless(a.mv@[f as int]),nameless(a.mv@[x as int]),0);}
        },
        TmNode::Abs(v,b)=>{
            out.push(Token::Lam);
            env.push(v);
            proof {
                pushed(a,old(env)@,v);
                let w=a.mv@[v as int];
                under_lam(terms(a,old(env)@),w->Var_1,hol::bind(nameless(a.mv@[b as int]),0,w->Var_0,w->Var_1),0);
                assert(terms(a,env@).drop_last() =~= terms(a,old(env)@));
            }
            append_path(a,b,env,out);env.pop();
            assert(env@ =~= old(env)@);
        },
    }
    proof {assert(tokens(a,out@) =~= tokens(a,old(out)@)+net::path(under(terms(a,old(env)@),nameless(a.mv@[t as int]),0)));}
}

pub(crate) fn path(a:&Arena,t:u32)->(out:Vec<Token>)
    requires a.wf(),t<a.mv@.len()
    ensures valid_tokens(a,out@),tokens(a,out@)==net::path(nameless(a.mv@[t as int]))
{
    let mut env=Vec::new();let mut out=Vec::new();append_path(a,t,&mut env,&mut out);out
}

}
