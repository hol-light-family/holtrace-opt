//! Pending goal terms for trie traversal. A wildcard skips a whole term.
//! The cursor follows interned terms only along concrete trie edges.
use super::path::{self,Token};
use super::trie_proof as semantics;
use crate::kernel::arena::*;
use holtrace_spec::hol::{self,Term};
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;

verus! {

type Index=Option<usize>;

#[derive(Clone,Copy)]
struct Binding {
    var:u32,
    parent:Index,
    env:Ghost<Seq<Tm>>,
}

#[derive(Clone,Copy)]
struct Pending {
    term:u32,
    binders:Index,
    tail:Index,
    terms:Ghost<Seq<Term>>,
}

pub(super) struct Cursor {
    binders:Vec<Binding>,
    pending:Vec<Pending>,
}

impl Cursor {
    spec fn env(&self,at:Index) -> Seq<Tm> {
        match at {Some(i)=>self.binders@[i as int].env@,None=>seq![]}
    }

    spec fn env_at(&self,at:Index,len:nat) -> bool {
        at matches Some(i) ==> i<len
    }

    pub(super) closed spec fn exists(&self,at:Index) -> bool {
        at matches Some(i) ==> i<self.pending@.len()
    }

    pub(super) closed spec fn terms(&self,at:Index) -> Seq<Term> {
        match at {Some(i)=>self.pending@[i as int].terms@,None=>seq![]}
    }

    pub(super) proof fn empty(&self)
        ensures self.terms(None)==seq![]
    {}

    spec fn binding_ok(&self,a:&Arena,i:int) -> bool {
        let b=self.binders@[i];
        &&& b.var<a.mv@.len() && a.mv@[b.var as int] is Var
        &&& self.env_at(b.parent,i as nat)
        &&& b.env@==self.env(b.parent).push(a.mv@[b.var as int])
    }

    spec fn term(&self,a:&Arena,p:Pending) -> Term {
        path::under(self.env(p.binders),nameless(a.mv@[p.term as int]),0)
    }

    spec fn pending_ok(&self,a:&Arena,i:int) -> bool {
        let p=self.pending@[i];
        &&& p.term<a.mv@.len()
        &&& self.env_at(p.binders,self.binders@.len())
        &&& (p.tail matches Some(j) ==> j<i)
        &&& p.terms@==seq![self.term(a,p)]+self.terms(p.tail)
    }

    pub(super) closed spec fn valid(&self,a:&Arena) -> bool {
        &&& forall|i:int| 0<=i<self.binders@.len() ==> #[trigger] self.binding_ok(a,i)
        &&& forall|i:int| 0<=i<self.pending@.len() ==> #[trigger] self.pending_ok(a,i)
    }

    pub(super) closed spec fn extends(&self,before:&Cursor) -> bool {
        before.binders@.is_prefix_of(self.binders@) && before.pending@.is_prefix_of(self.pending@)
    }

    pub(super) proof fn same(&self)
        ensures self.extends(self)
    {}

    pub(super) proof fn keeps(&self,before:&Cursor,at:Index)
        requires self.extends(before),before.exists(at)
        ensures self.exists(at),self.terms(at)==before.terms(at)
    {}

    pub(super) proof fn nonempty(&self,a:&Arena,at:usize)
        requires self.valid(a),self.exists(Some(at))
        ensures self.terms(Some(at)).len()>0
    { assert(self.pending_ok(a,at as int)); }

    pub(super) fn new() -> (r:Self)
        ensures forall|a:&Arena| #[trigger] r.valid(a)
    { Self {binders:Vec::new(),pending:Vec::new()} }

    fn push(&mut self,a:&Arena,term:u32,binders:Index,tail:Index) -> (r:usize)
        requires old(self).valid(a),term<a.mv@.len(),old(self).exists(tail),
            old(self).env_at(binders,old(self).binders@.len())
        ensures final(self).valid(a),final(self).extends(old(self)),final(self).exists(Some(r)),
            final(self).terms(Some(r))==seq![path::under(old(self).env(binders),nameless(a.mv@[term as int]),0)]
                +old(self).terms(tail),
            final(self).binders@==old(self).binders@
    {
        let r=self.pending.len();
        let ghost terms=seq![path::under(self.env(binders),nameless(a.mv@[term as int]),0)]+self.terms(tail);
        self.pending.push(Pending {term,binders,tail,terms:Ghost(terms)});
        proof {
            assert forall|i:int| 0<=i<self.binders@.len() implies #[trigger] self.binding_ok(a,i) by {
                assert(old(self).binding_ok(a,i));
            }
            assert forall|i:int| 0<=i<self.pending@.len() implies #[trigger] self.pending_ok(a,i) by {
                if i<r {
                    assert(old(self).pending_ok(a,i));
                    assert(self.pending@[i]==old(self).pending@[i]);
                    self.keeps(old(self),self.pending@[i].tail);
                } else {
                    self.keeps(old(self),tail);
                }
            }
        }
        r
    }

    fn bind(&mut self,a:&Arena,var:u32,parent:Index) -> (r:usize)
        requires old(self).valid(a),var<a.mv@.len(),a.mv@[var as int] is Var,
            old(self).env_at(parent,old(self).binders@.len())
        ensures final(self).valid(a),final(self).extends(old(self)),
            final(self).env_at(Some(r),final(self).binders@.len()),
            final(self).env(Some(r))==old(self).env(parent).push(a.mv@[var as int]),
            final(self).pending@==old(self).pending@,
            forall|i:Index| old(self).env_at(i,old(self).binders@.len()) ==>
                #[trigger] final(self).env(i)==old(self).env(i)
    {
        let r=self.binders.len();
        let ghost env=self.env(parent).push(a.mv@[var as int]);
        self.binders.push(Binding {var,parent,env:Ghost(env)});
        proof {
            assert forall|i:Index| old(self).env_at(i,old(self).binders@.len()) implies
                #[trigger] self.env(i)==old(self).env(i) by {
                if let Some(j)=i {assert(self.binders@[j as int]==old(self).binders@[j as int]);}
            }
            assert forall|i:int| 0<=i<self.binders@.len() implies #[trigger] self.binding_ok(a,i) by {
                if i<r { assert(old(self).binding_ok(a,i)); }
            }
            assert forall|i:int| 0<=i<self.pending@.len() implies #[trigger] self.pending_ok(a,i) by {
                assert(old(self).pending_ok(a,i));
                let p=self.pending@[i];
                assert(self.env(p.binders)==old(self).env(p.binders));
            }
        }
        r
    }

    pub(super) fn start(&mut self,a:&Arena,term:u32) -> (r:usize)
        requires old(self).valid(a),term<a.mv@.len()
        ensures final(self).valid(a),final(self).exists(Some(r)),
            final(self).terms(Some(r))==seq![nameless(a.mv@[term as int])]
    {
        let r=self.push(a,term,None,None);
        assert(self.terms(Some(r)) =~= seq![nameless(a.mv@[term as int])]);
        r
    }

    pub(super) fn tail(&self,a:&Arena,at:usize) -> (r:Index)
        requires self.valid(a),self.exists(Some(at))
        ensures self.exists(r),self.terms(r)==self.terms(Some(at)).skip(1)
    {
        assert(self.pending_ok(a,at as int));
        let r=self.pending[at].tail;
        assert(self.terms(r) =~= self.terms(Some(at)).skip(1));
        r
    }

    fn var_token(&self,a:&Arena,var:u32,binders:Index) -> (r:Token)
        requires self.valid(a),a.wf(),var<a.mv@.len(),a.mv@[var as int] is Var,
            self.env_at(binders,self.binders@.len())
        ensures r.valid(a),r.value(a)==semantics::token(path::under(
            self.env(binders),nameless(a.mv@[var as int]),0))
    {
        let mut at=binders;
        let mut depth=0usize;
        let size=self.binders.len();
        let ghost v=a.mv@[var as int];
        let ghost target=path::under(self.env(binders),nameless(v),0);
        while at.is_some()
            invariant a.wf(),self.valid(a),var<a.mv@.len(),v==a.mv@[var as int],v is Var,
                size==self.binders@.len(),
                at matches Some(j) ==> j+depth<size,
                path::under(self.env(at),nameless(v),depth as nat)==target,
                target==path::under(self.env(binders),nameless(v),0)
            decreases if let Some(j)=at {j+1int} else {0int}
        {
            let i=at.unwrap();
            let b=self.binders[i];
            assert(self.binding_ok(a,i as int));
            proof {
                a.inj(var as int,b.var as int);
                assert(self.env(at)==b.env@);
                assert(b.env@.drop_last() =~= self.env(b.parent));
                assert(b.env@.last()==a.mv@[b.var as int]);
            }
            if b.var==var {
                proof {
                    let bound=Term::Bound(depth as nat);
                    assert(hol::bind(nameless(v),depth as nat,v->Var_0,v->Var_1)==bound);
                    path::bound(self.env(b.parent),depth as nat,depth as nat+1);
                    assert(path::under(self.env(at),nameless(v),depth as nat)==bound);
                    assert(target==bound);
                }
                return Token::Bound(depth);
            }
            proof {
                let bvar=a.mv@[b.var as int];
                assert(hol::bind(nameless(v),depth as nat,bvar->Var_0,bvar->Var_1)==nameless(v));
                assert(path::under(self.env(b.parent),nameless(v),depth as nat+1)==target);
            }
            at=b.parent;
            depth+=1;
        }
        assert(at is None);
        assert(self.env(at).len()==0);
        assert(path::under(self.env(at),nameless(v),depth as nat)==nameless(v));
        assert(target==nameless(v));
        Token::Var
    }

    pub(super) fn token(&self,a:&Arena,at:usize) -> (r:Token)
        requires self.valid(a),a.wf(),self.exists(Some(at))
        ensures r.valid(a),r.value(a)==semantics::token(self.terms(Some(at))[0])
    {
        assert(self.pending_ok(a,at as int));
        let p=self.pending[at];
        let ghost env=self.env(p.binders);
        match a.node(p.term) {
            TmNode::Var(..)=>self.var_token(a,p.term,p.binders),
            TmNode::Const(n,y)=>{
                proof {path::constant(env,a.nv@[n as int],a.tv@[y as int],0);}
                Token::Const(n,y)
            },
            TmNode::Comb(f,x)=>{
                proof {path::under_comb(env,nameless(a.mv@[f as int]),nameless(a.mv@[x as int]),0);}
                Token::App
            },
            TmNode::Abs(v,b)=>{
                proof {
                    let var=a.mv@[v as int];
                    path::under_lam(env,var->Var_1,hol::bind(nameless(a.mv@[b as int]),0,var->Var_0,var->Var_1),0);
                }
                Token::Lam
            },
        }
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(24)]
    pub(super) fn descend(&mut self,a:&Arena,at:usize) -> (r:Index)
        requires old(self).valid(a),a.wf(),old(self).exists(Some(at))
        ensures final(self).valid(a),final(self).extends(old(self)),final(self).exists(r),
            final(self).terms(r)==semantics::pending_after(old(self).terms(Some(at))[0],
                old(self).terms(Some(at)).skip(1),semantics::token(old(self).terms(Some(at))[0]))
    {
        let ghost base=*self;
        assert(self.pending_ok(a,at as int));
        let p=self.pending[at];
        let ghost env=self.env(p.binders);
        let ghost after=self.terms(p.tail);
        assert(after =~= self.terms(Some(at)).skip(1));
        match a.node(p.term) {
            TmNode::Comb(f,x)=>{
                let right=self.push(a,x,p.binders,p.tail);
                let left=self.push(a,f,p.binders,Some(right));
                proof {
                    path::under_comb(env,nameless(a.mv@[f as int]),nameless(a.mv@[x as int]),0);
                    assert(self.terms(Some(left)) =~=
                        seq![path::under(env,nameless(a.mv@[f as int]),0),path::under(env,nameless(a.mv@[x as int]),0)]+after);
                }
                Some(left)
            },
            TmNode::Abs(v,b)=>{
                let inner=self.bind(a,v,p.binders);
                let ghost extended=self.env(Some(inner));
                let next=self.push(a,b,Some(inner),p.tail);
                proof {
                    let var=a.mv@[v as int];
                    let body=hol::bind(nameless(a.mv@[b as int]),0,var->Var_0,var->Var_1);
                    path::under_lam(env,var->Var_1,body,0);
                    assert(extended.drop_last() =~= env);
                    assert(path::under(extended,nameless(a.mv@[b as int]),0)==path::under(env,body,1));
                }
                Some(next)
            },
            TmNode::Const(n,y)=>{
                proof {path::constant(env,a.nv@[n as int],a.tv@[y as int],0);}
                p.tail
            },
            TmNode::Var(..)=>{
                proof {path::var_under(env,a.mv@[p.term as int],0);}
                p.tail
            },
        }
    }
}

}
