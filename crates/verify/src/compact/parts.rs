//! Construct the subgoals used by compact congruence and abstraction.
use super::goals::*;
use super::input::*;
use super::macros::*;
use super::terms::*;
use crate::proof::compact_typing::*;
use crate::kernel::arena::*;
use holtrace_spec::compact::{eval,goals as model,machine};
use holtrace_spec::hol::*;
use holtrace_spec::trace::{hol_facts::*,refine::*,syntax::*};
use vstd::prelude::*;

verus! {

pub(crate) fn equation(a:&mut Arena,l:u32,r:u32,Ghost(th):Ghost<Theory>)->(out:Option<u32>)
    requires old(a).wf(),l<old(a).mv@.len(),r<old(a).mv@.len(), sane(th),fine(th,old(a).mv@[l as int]),fine(th,old(a).mv@[r as int])
    ensures final(a).wf(),final(a).ext(old(a)),out is None && !final(a).full() ==> forall|s:machine::State|
            #[trigger] machine::equation(s,old(a).mv@[l as int],old(a).mv@[r as int]) is None,
        out matches Some(i) ==> i<final(a).mv@.len() &&
        (forall|s:machine::State| #[trigger] machine::equation(s,old(a).mv@[l as int],old(a).mv@[r as int])==Some((s,final(a).mv@[i as int]))) &&
        fine(th,final(a).mv@[i as int])
{
    let ly=a.ty_of(l);
    let ry=a.ty_of(r);
    proof{a.inj_ty(ly as int,ry as int);}
    if ly!=ry{return None;}
    let o=a.mk_eq(l,r);
    if let Some(i)=o {
        assert(fine(th,a.mv@[i as int])) by {
            let v=old(a).mv@[l as int];let w=old(a).mv@[r as int];
            type_same(th,v);type_same(th,w);
            eq_typing(th,seq![],type_of(v),nameless(v),nameless(w));
            reveal_with_fuel(nameless,3);
        }
    }
    o
}

pub(crate) fn parts(a:&mut Arena,g:Goal,Ghost(s):Ghost<machine::State>,Ghost(th):Ghost<Theory>)->(out:Option<(Goal,Goal)>)
    requires old(a).wf(),g.valid(old(a)),g.fine(old(a),th),sane(th)
    ensures final(a).wf(),final(a).ext(old(a)),
        out is None && !final(a).full() ==> eval::parts(s,g.value(old(a))) is None,
        out matches Some((p,q)) ==> p.valid(final(a)) && q.valid(final(a)) && p.fine(final(a),th) && q.fine(final(a),th)
            && eval::parts(s,g.value(old(a)))==Some((s,(p.value(final(a)),q.value(final(a)))))
{
    match g{
        Goal::Any|Goal::Form(_)=>Some((Goal::Any,Goal::Any)),
        Goal::Left(t)|Goal::Right(t)=>{
            match a.node(t) {
                TmNode::Comb(f,x)=>{
                    proof {reveal_with_fuel(nameless,2);reveal_with_fuel(typing,2);}
                    if matches!(g,Goal::Left(_)){Some((Goal::Left(f),Goal::Left(x)))}
                    else{Some((Goal::Right(f),Goal::Right(x)))}
                }
                _=>None
            }
        }
        Goal::Whole(t)=>{
            let (l,r,_)=a.dest_eq(t)?;
            let (f,x)=match a.node(l){TmNode::Comb(f,x)=>(f,x),_=>return None};
            let (h,y)=match a.node(r){TmNode::Comb(h,y)=>(h,y),_=>return None};
            proof {
                eq_shape(th,a.mv@[t as int]);
                reveal_with_fuel(nameless,2);reveal_with_fuel(typing,2);
            }
            let fg=equation(a,f,h,Ghost(th))?;
            let ghost mid=*a;
            assert(machine::equation(s,a.mv@[f as int],a.mv@[h as int])==Some((s,a.mv@[fg as int])));
            assert(fine(th,a.mv@[fg as int]));
            let xg=equation(a,x,y,Ghost(th));
            proof {a.ext_trans(&mid,old(a));}
            let xg=xg?;
            assert(machine::equation(s,a.mv@[x as int],a.mv@[y as int])==Some((s,a.mv@[xg as int])));
            assert(eval::parts(s,g.value(old(a)))==Some((s,(model::Goal::Whole(a.mv@[fg as int]),model::Goal::Whole(a.mv@[xg as int])))));
            assert(fine(th,a.mv@[xg as int]));
            Some((Goal::Whole(fg),Goal::Whole(xg)))
        }
    }
}

pub(crate) fn abstraction(a:&mut Arena,t:&mut Tables,ms:&mut Macros,c:&mut Input,
    g:Goal,Ghost(base):Ghost<machine::State>,Ghost(th):Ghost<Theory>)->(out:(Option<(u32,Goal)>,Ghost<nat>))
    requires old(a).wf(),old(t).valid(old(a)),old(ms).valid(),old(c).valid(&old(ms).rows),
        sane(th),g.valid(old(a)),g.fine(old(a),th),sound(state(base,old(a),old(t),old(ms),old(c)),th)
    ensures out.0 is Some ==> final(c).remaining(&final(ms).rows)<=old(c).remaining(&old(ms).rows),
        final(a).wf(),final(a).ext(old(a)),final(t).valid(final(a)),
        final(ms).valid(),final(ms).rows==old(ms).rows,final(c).valid(&final(ms).rows),final(t).scope==old(t).scope,final(t).digits==old(t).digits,
        out.0 is None && !final(a).full() ==> forall|f:nat| out.1@<=f ==> #[trigger]
            eval::abs_goal(state(base,old(a),old(t),old(ms),old(c)),g.value(old(a)),f) is None,
        out.0 matches Some((i,q)) ==> i<final(a).mv@.len() && fine(th,final(a).mv@[i as int])
            && q.valid(final(a)) && q.fine(final(a),th) && sound(state(base,final(a),final(t),final(ms),final(c)),th)
            && forall|f:nat| out.1@<=f ==> #[trigger] eval::abs_goal(state(base,old(a),old(t),old(ms),old(c)),g.value(old(a)),f)
                ==Some((state(base,final(a),final(t),final(ms),final(c)),(final(a).mv@[i as int],q.value(final(a)))))
{
    match g {
        Goal::Any|Goal::Form(_)=>{
            let ghost s=state(base,a,t,ms,c);
            let (r,Ghost(w))=term(a,t,ms,c,Ghost(base));
            let i=match r{Some(i)=>i,None=>return(None,Ghost(w))};
            proof {term_fine(th,s,w);}
            (Some((i,Goal::Any)),Ghost(w))
        }
        Goal::Left(h)|Goal::Right(h)=>{
            if let TmNode::Abs(v,b)=a.node(h) {
                let ghost tm=a.mv@[h as int];
                proof{abs_fine(th,tm->Abs_0,tm->Abs_1,*tm->Abs_2);}
                (Some((v,if matches!(g,Goal::Left(_)){Goal::Left(b)}else{Goal::Right(b)})),Ghost(0nat))
            } else {(None,Ghost(0nat))}
        }
        Goal::Whole(h)=>{
            let (l,r,_)=match a.dest_eq(h){Some(z)=>z,None=>return(None,Ghost(0nat))};
            let (v,b)=match a.node(l){TmNode::Abs(v,b)=>(v,b),_=>return(None,Ghost(0nat))};
            let (u,d)=match a.node(r){TmNode::Abs(v,b)=>(v,b),_=>return(None,Ghost(0nat))};
            proof{
                eq_shape(th,a.mv@[h as int]);
                let f=a.mv@[l as int];let z=a.mv@[r as int];
                abs_fine(th,f->Abs_0,f->Abs_1,*f->Abs_2);abs_fine(th,z->Abs_0,z->Abs_1,*z->Abs_2);
                a.inj(v as int,u as int);
            }
            if v!=u {return (Some((v,Goal::Left(b))),Ghost(0nat));}
            let q=equation(a,b,d,Ghost(th));
            proof {
                super::terms::extends(a,old(a),t,base);
                assert(values(a,t.terms@)==values(old(a),t.terms@));
            }
            match q{Some(q)=>(Some((v,Goal::Whole(q))),Ghost(0nat)),None=>(None,Ghost(0nat))}
        }
    }
}

}
