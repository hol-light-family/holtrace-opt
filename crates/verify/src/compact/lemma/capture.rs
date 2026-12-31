//! Capture only the paths leading to fresh rule variables. Other paths may
//! differ, as the instantiated ordinary inference checks its premises.
use super::*;
use super::path;
use holtrace_spec::compact::lemma as model;
use holtrace_spec::hol;
use vstd::prelude::*;

verus! {

fn under_binder(a:&Arena,binder:u32,body:u32,Ghost(env):Ghost<Seq<u32>>)
    requires a.wf(),binder<a.mv@.len(),body<a.mv@.len(),a.mv@[binder as int] is Var
    ensures ({
        let v=a.mv@[binder as int]; let b=nameless(a.mv@[body as int]);
        path::under(terms(a,env),hol::lam(v->Var_0,v->Var_1,b),0)==hol::Term::Lam(
            v->Var_1,Box::new(path::under(terms(a,env.push(binder)),b,0)))
    })
{
    proof {
        let v=a.mv@[binder as int];
        pushed(a,env,binder);
        path::under_lam(terms(a,env),v->Var_1,hol::bind(nameless(a.mv@[body as int]),0,v->Var_0,v->Var_1),0);
        assert(terms(a,env.push(binder)).drop_last() =~= terms(a,env));
    }
}

pub(crate) fn variables(a:&Arena,p:u32,env:&mut Vec<u32>,seen:&mut Vec<u32>)
    requires a.wf(),p<a.mv@.len(),path::variables_only(a,old(env)@),path::variables_only(a,old(seen)@)
    ensures final(env)@==old(env)@,path::variables_only(a,final(seen)@),
        terms(a,final(seen)@)==model::variables(path::under(terms(a,old(env)@),nameless(a.mv@[p as int]),0),terms(a,old(seen)@))
    decreases p
{
    match a.node(p) {
        TmNode::Var(..)=>{
            if path::variable(a,env,p).is_none() && !contains(a,seen,p) {
                seen.push(p);proof{pushed(a,old(seen)@,p);}
            }
        }
        TmNode::Const(n,y)=>{ proof{path::constant(terms(a,env@),a.nv@[n as int],a.tv@[y as int],0);} }
        TmNode::Comb(f,x)=>{
            proof {path::under_comb(terms(a,env@),nameless(a.mv@[f as int]),nameless(a.mv@[x as int]),0);}
            variables(a,f,env,seen);variables(a,x,env,seen);
        }
        TmNode::Abs(v,b)=>{
            under_binder(a,v,b,Ghost(env@));
            env.push(v);variables(a,b,env,seen);env.pop();
            assert(env@ =~= old(env)@);
        }
    }
}

pub(crate) fn known(a:&Arena,p:u32,env:&mut Vec<u32>,vs:&Values)->(r:bool)
    requires a.wf(),p<a.mv@.len(),path::variables_only(a,old(env)@),vs.valid(a)
    ensures final(env)@==old(env)@,r==model::known(path::under(terms(a,old(env)@),nameless(a.mv@[p as int]),0),vs.view(a))
    decreases p
{
    match a.node(p) {
        TmNode::Var(..)=>path::variable(a,env,p).is_some()||vs.get(a,p).is_some(),
        TmNode::Const(n,y)=>{proof{path::constant(terms(a,env@),a.nv@[n as int],a.tv@[y as int],0);}true},
        TmNode::Comb(f,x)=>{
            proof {path::under_comb(terms(a,env@),nameless(a.mv@[f as int]),nameless(a.mv@[x as int]),0);}
            known(a,f,env,vs)&&known(a,x,env,vs)
        }
        TmNode::Abs(v,b)=>{
            under_binder(a,v,b,Ghost(env@));
            env.push(v);let ok=known(a,b,env,vs);env.pop();
            assert(env@ =~= old(env)@);ok
        }
    }
}

// The form restriction in capture already rules out abstractions. Check
// every free variable of an abstraction-free term against the enclosing binders.
fn clear(a:&Arena,t:u32,bound:&Vec<u32>)->(ok:bool)
    requires a.wf(),t<a.mv@.len(),path::variables_only(a,bound@)
    ensures ok==(!holtrace_spec::compact::goals::has_abs(a.mv@[t as int])
        && forall|v:Tm| #[trigger] terms(a,bound@).to_set().contains(v) ==> !vfree_in(v,a.mv@[t as int]))
    decreases t
{
    let ghost vars=terms(a,bound@).to_set();
    proof { terms(a,bound@).to_set_ensures(); }
    match a.node(t) {
        TmNode::Var(..)=>{
            let present=contains(a,bound,t);
            proof {
                assert(present==vars.contains(a.mv@[t as int]));
                if !present {
                    assert forall|v:Tm| #[trigger] vars.contains(v) implies !vfree_in(v,a.mv@[t as int]) by {
                        assert(v!=a.mv@[t as int]);
                    }
                }else {assert(vfree_in(a.mv@[t as int],a.mv@[t as int]));}
            }
            !present
        }
        TmNode::Const(..)=>{
            assert forall|v:Tm| #[trigger] vars.contains(v) implies !vfree_in(v,a.mv@[t as int]) by {}
            true
        }
        TmNode::Abs(..)=>false,
        TmNode::Comb(f,x)=>{
            if !clear(a,f,bound) {
                proof { if !holtrace_spec::compact::goals::has_abs(a.mv@[f as int]) {
                    let ghost v=choose|v:Tm| vars.contains(v) && vfree_in(v,a.mv@[f as int]);
                    assert(vfree_in(v,a.mv@[t as int]));
                } }
                return false;
            }
            if !clear(a,x,bound) {
                proof { if !holtrace_spec::compact::goals::has_abs(a.mv@[x as int]) {
                    let ghost v=choose|v:Tm| vars.contains(v) && vfree_in(v,a.mv@[x as int]);
                    assert(vfree_in(v,a.mv@[t as int]));
                } }
                return false;
            }
            assert forall|v:Tm| #[trigger] vars.contains(v) implies !vfree_in(v,a.mv@[t as int]) by {
                assert(!vfree_in(v,a.mv@[f as int]) && !vfree_in(v,a.mv@[x as int]));
            }
            true
        }
    }
}

#[derive(Clone,Copy)]
pub(crate) struct Subject {pub(crate) term:u32,pub(crate) form:bool}

impl Subject {
    pub(crate) open spec fn value(self,a:&Arena)->model::Subject {
        model::Subject{term:a.mv@[self.term as int],form:self.form}
    }
}

pub(crate) fn capture(a:&Arena,p:u32,t:Subject,env:&mut Vec<u32>,bound:&mut Vec<u32>,vs:&mut Values)->(ok:bool)
    requires a.wf(),p<a.mv@.len(),t.term<a.mv@.len(),path::variables_only(a,old(env)@),
        path::variables_only(a,old(bound)@),old(vs).valid(a)
    ensures final(env)@==old(env)@,final(bound)@==old(bound)@,final(vs).valid(a),
        model::capture(path::under(terms(a,old(env)@),nameless(a.mv@[p as int]),0),t.value(a),
            terms(a,old(bound)@).to_set(),old(vs).view(a))==if ok{Some(final(vs).view(a))}else{None}
    decreases p
{
    if known(a,p,env,vs){return true;}
    match (a.node(p),a.node(t.term)) {
        (TmNode::Var(_,y),_)=>{
            if path::variable(a,env,p).is_some(){return false;}
            let ty=a.ty_of(t.term);
            proof {a.inj_ty(y as int,ty as int);}
            if y!=ty || (t.form && !clear(a,t.term,bound)){return false;}
            vs.insert(a,p,t.term);true
        }
        (TmNode::Comb(f,x),TmNode::Comb(g,y))=>{
            proof {path::under_comb(terms(a,env@),nameless(a.mv@[f as int]),nameless(a.mv@[x as int]),0);}
            capture(a,f,Subject{term:g,..t},env,bound,vs)&&capture(a,x,Subject{term:y,..t},env,bound,vs)
        }
        (TmNode::Abs(v,b),TmNode::Abs(w,c))=>{
            under_binder(a,v,b,Ghost(env@));
            env.push(v);bound.push(w);
            proof {pushed(a,old(bound)@,w);}
            let ok=capture(a,b,Subject{term:c,..t},env,bound,vs);
            env.pop();bound.pop();assert(env@ =~= old(env)@);assert(bound@ =~= old(bound)@);ok
        }
        (TmNode::Comb(f,x),_)=>{
            proof {path::under_comb(terms(a,env@),nameless(a.mv@[f as int]),nameless(a.mv@[x as int]),0);}
            false
        }
        (TmNode::Abs(v,b),_)=>{under_binder(a,v,b,Ghost(env@));false},
        (TmNode::Const(n,y),_)=>{proof{path::constant(terms(a,env@),a.nv@[n as int],a.tv@[y as int],0);}false}
    }
}

}
