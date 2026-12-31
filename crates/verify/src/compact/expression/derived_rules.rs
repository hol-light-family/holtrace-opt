use super::*;
use crate::proof::conversion_rule as rule;
mod proof;
use proof::*;
use super::super::{derive,operand};
use holtrace_spec::compact::derived;

verus! {

fn hyp(k:&Kernel,h:u32,n:u32)->(out:Option<Goal>)
    requires k.wf(),h<k.tab.ths.len()
    ensures out is Some <==> n < machine::kernel(k.state()).ths[h as int].hyps.len(),
        out matches Some(g) ==> g.valid(&k.e.ar) && g.fine(&k.e.ar,theory_of(k.tab.decls@))
        && n<machine::kernel(k.state()).ths[h as int].hyps.len()
        && g.value(&k.e.ar)==model::hypothesis(machine::kernel(k.state()).ths[h as int].hyps[n as int])
{
    let v=&k.tab.ths[h as usize];
    let ghost th=k.tab.st@.ths[h as int];
    assert(v.ok(&k.e.ar) && v.v(&k.e.ar)==th);
    if n as usize>=v.hyps.len(){return None;}
    let t=v.hyps[n as usize];
    let ghost prop=k.e.ar.mv@[t as int];
    proof{
        assert(th.hyps[n as int]==prop);
        assert(proved(theory_of(k.tab.decls@),th));
        legal_sane(k.tab.decls@);
        provable_is_typed(theory_of(k.tab.decls@),hyps(th),nameless(th.c));
        hs_in(th.hyps,nameless(prop));
        assert(fine(theory_of(k.tab.decls@),prop));
    }
    let g=hypothesis(&k.e.ar,t);
    Some(g)
}

#[verifier::spinoff_prover]
pub(super) fn cut(k:&mut Kernel,p:&mut Proofs,c:&mut Input,x:Symbol,g:Goal)->(out:(Option<u32>,Ghost<nat>))
    requires x.op==b'h'||x.op==b'g',old(k).wf(),old(p).valid(old(k),old(c)),
        g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@))
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,final(p).macros.rows==old(p).macros.rows,
        out.0 is None && !final(k).limited() ==> forall|f:nat| out.1@<=f ==> #[trigger] ordinary(old(k).state(),x,model::exact(g.value(&old(k).e.ar)),f) is None,
        out.0 matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && final(p).tables.scope@==old(p).tables.scope@ && out.1@>0 && h<final(k).tab.ths.len() && final(p).valid(final(k),final(c))
            && forall|f:nat| out.1@<=f ==>
                #[trigger] ordinary(old(k).state(),x,model::exact(g.value(&old(k).e.ar)),f)==Some((final(k).state(),h as nat))
    decreases old(c).remaining(&old(p).macros.rows), 6nat
{
    hide(eval::ordinary);hide(eval::expression);hide(machine::kernel);hide(machine::records);hide(derived::cut);
    let ghost s=k.state();let g=g.exact(&k.e.ar);
    let left_first=x.op==b'h';
    let goal=if left_first{Goal::Any}else{g};
    let (first,Ghost(w1))=expression(k,p,c,goal);
    let first=match first{Some(i)=>i,None => {
        proof {
            if !k.limited() {
                assert forall|f:nat| w1+1 <= f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by {
                    assert(eval::expression(s,goal.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat) is None);
                    reveal(eval::ordinary);
                }
            }
        }
        return (None,Ghost(w1+1));
    }};
    let ghost at1=k.e.ar; let ghost child=k.state();
    let mut extra:Ghost<nat>=Ghost(0nat);let mut second=Goal::Any;
    let mut mid:Ghost<machine::State>=Ghost(child);let mut index=0u32;
    let (other,Ghost(w2))=if left_first {
        let t=conclusion(k,first);
        under(k,p,c,t,g)
    }else{
        let (n,Ghost(w))=operand::read_number(c,&mut p.macros,b'$',Ghost(child));
        let n=match n{Some(i)=>i,None => {
            proof {
                if !k.limited() {
                    assert forall|f:nat| w1+w+1 <= f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by {
                        assert(eval::expression(s,goal.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat)==Some((child,first as nat)));
                        operand::operand_type(child,f);
                        assert(operand::operand_number(child,b'$',f) is None);
                        reveal(eval::ordinary);
                    }
                }
            }
            return (None,Ghost(w1+w+1));
        }};
        index=n;extra=Ghost(w);
        change_cursor(k,c);mid=Ghost(k.state());
        second=match hyp(k,first,n){Some(t)=>t,None => {
            proof {
                if !k.limited() {
                    assert forall|f:nat| w1+w+1 <= f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by {
                        assert(eval::expression(s,goal.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat)==Some((child,first as nat)));
                        operand::operand_type(child,f);
                        assert(operand::operand_number(child,b'$',f)==Some((mid@,index as nat)));
                        reveal(eval::ordinary);
                    }
                }
            }
            return (None,Ghost(w1+w+1));
        }};
        expression(k,p,c,second)
    };
    proof{k.e.ar.ext_trans(&at1,&old(k).e.ar);}
    let other=match other{Some(i)=>i,None => {
        proof {
            if !k.limited() {
                assert forall|f:nat| w1+w2+extra@+1 <= f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by {
                    assert(eval::expression(s,goal.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat)==Some((child,first as nat)));
                    if left_first {
                        assert(scoped(child,machine::concl(child,first as nat),g.value(&at1),(f-1) as nat) is None);
                    } else {
                        operand::operand_type(child,f);
                        assert(operand::operand_number(child,b'$',f)==Some((mid@,index as nat)));
                        assert(eval::expression(mid@,second.value(&at1),family(),find_rule(),(f-1) as nat) is None);
                    }
                    reveal(eval::ordinary);
                }
            }
        }
        return (None,Ghost(w1+w2+extra@+1));
    }};
    let ghost end=k.state(); let ghost at2=k.e.ar;
    let r=if left_first{derive::cut(k,first,other)}else{derive::cut(k,other,first)};
    proof{k.e.ar.ext_trans(&at2,&old(k).e.ar);super::super::terms::extends(&k.e.ar,&at2,&p.tables,end);p.rules.extend(&at2,&k.e.ar);}
    let h=match r{Some(i)=>i,None => {
        proof {
            if !k.limited() {
                assert forall|f:nat| w1+w2+extra@+1 <= f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by {
                    assert(eval::expression(s,goal.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat)==Some((child,first as nat)));
                    if left_first {
                        assert(scoped(child,machine::concl(child,first as nat),g.value(&at1),(f-1) as nat)==Some((end,other as nat)));
                    } else {
                        operand::operand_type(child,f);
                        assert(operand::operand_number(child,b'$',f)==Some((mid@,index as nat)));
                        assert(eval::expression(mid@,second.value(&at1),family(),find_rule(),(f-1) as nat)==Some((end,other as nat)));
                    }
                    reveal(eval::ordinary);
                }
            }
        }
        return (None,Ghost(w1+w2+extra@+1));
    }};
    assert forall|f:nat| w1+w2+extra@+1<=f implies
        #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f)==Some((k.state(),h as nat)) by {
        assert(eval::expression(s,goal.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat)==Some((child,first as nat)));
        if left_first {
            assert(scoped(child,machine::concl(child,first as nat),g.value(&at1),(f-1) as nat)==Some((end,other as nat)));
        }else{
            operand::operand_type(child,f);
            assert(operand::operand_number(child,b'$',f)==Some((mid@,index as nat)));
            assert(eval::expression(mid@,second.value(&at1),family(),find_rule(),(f-1) as nat)==Some((end,other as nat)));
        }
        reveal(eval::ordinary);
    }
    (Some(h),Ghost(w1+w2+extra@+1))
}

#[verifier::spinoff_prover]
pub(super) fn sym(k:&mut Kernel,p:&mut Proofs,c:&mut Input,x:Symbol,g:Goal)->(out:(Option<u32>,Ghost<nat>))
    requires x.op==b'y',old(k).wf(),old(p).valid(old(k),old(c)),
        g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@))
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,final(p).macros.rows==old(p).macros.rows,
        out.0 is None && !final(k).limited() ==> forall|f:nat| out.1@<=f ==> #[trigger] ordinary(old(k).state(),x,model::exact(g.value(&old(k).e.ar)),f) is None,
        out.0 matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && final(p).tables.scope@==old(p).tables.scope@ && out.1@>0 && h<final(k).tab.ths.len() && final(p).valid(final(k),final(c))
            && forall|f:nat| out.1@<=f ==>
                #[trigger] ordinary(old(k).state(),x,model::exact(g.value(&old(k).e.ar)),f)==Some((final(k).state(),h as nat))
    decreases old(c).remaining(&old(p).macros.rows), 6nat
{
    hide(eval::expression);hide(eval::ordinary);hide(derived::sym);hide(machine::kernel);hide(machine::records);
    let ghost s=k.state();let g=g.exact(&k.e.ar);let ghost th=theory_of(k.tab.decls@);
    proof{legal_sane(k.tab.decls@);}
    let first=match g{
        Goal::Left(t)=>Goal::Right(t),
        Goal::Right(t)=>Goal::Left(t),
        Goal::Whole(t)=>{
            let (l,r,_)=match k.e.ar.dest_eq(t){Some(z)=>z,None => {
                proof {
                    if !k.limited() {
                        assert forall|f:nat| 0nat <= f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by {
                            reveal(eval::ordinary);
                        }
                    }
                }
                return (None,Ghost(0nat));
            }};
            proof{eq_shape(th,k.e.ar.mv@[t as int]);}
            let q=parts::equation(&mut k.e.ar,r,l,Ghost(th));
            proof{k.tables_ext(&old(k).e.ar);super::super::terms::extends(&k.e.ar,&old(k).e.ar,&p.tables,s);p.rules.extend(&old(k).e.ar,&k.e.ar);}
            match q{Some(q)=>Goal::Whole(q),None => {
                proof {
                    if !k.limited() {
                        assert forall|f:nat| 0nat <= f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by {
                            reveal(eval::ordinary);
                        }
                    }
                }
                return (None,Ghost(0nat));
            }}
        }
        _=>Goal::Any
    };
    let ghost a1=k.e.ar;
    let (h,Ghost(w))=expression(k,p,c,first);
    proof{k.e.ar.ext_trans(&a1,&old(k).e.ar);}
    let h=match h{Some(i)=>i,None => {
        proof {
            if !k.limited() {
                assert forall|f:nat| w+1 <= f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by {
                    assert(eval::expression(s,first.value(&a1),family(),find_rule(),(f-1) as nat) is None);
                    reveal(eval::ordinary);
                }
            }
        }
        return (None,Ghost(w+1));
    }};
    let ghost child=k.state(); let ghost a2=k.e.ar;
    let r=derive::sym(k,h);
    proof{k.e.ar.ext_trans(&a2,&old(k).e.ar);super::super::terms::extends(&k.e.ar,&a2,&p.tables,child);p.rules.extend(&a2,&k.e.ar);}
    let result=match r{Some(i)=>i,None => {
        proof {
            if !k.limited() {
                assert forall|f:nat| w+1 <= f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by {
                    assert(eval::expression(s,first.value(&a1),family(),find_rule(),(f-1) as nat)==Some((child,h as nat)));
                    reveal(eval::ordinary);
                }
            }
        }
        return (None,Ghost(w+1));
    }};
    assert forall|f:nat| w+1<=f implies
        #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f)==Some((k.state(),result as nat)) by {
        assert(eval::expression(s,first.value(&a1),family(),find_rule(),(f-1) as nat)==Some((child,h as nat)));
        reveal(eval::ordinary);
    }
    (Some(result),Ghost(w+1))
}

#[verifier::spinoff_prover]
fn last_goal(k:&mut Kernel,p:&Proofs,c:&Input,g:Goal,b:u32,right:u32)->(out:Option<Goal>)
    requires old(k).wf(),p.valid(old(k),c),b<old(k).tab.ths.len(),
        g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@)),
        g matches Goal::Whole(v) ==> right<old(k).e.ar.mv@.len()
            && old(k).e.ar.mv@[right as int]==eq_r(old(k).e.ar.mv@[v as int])
            && fine(theory_of(old(k).tab.decls@),old(k).e.ar.mv@[right as int])
    ensures final(k).recording()==old(k).recording(),
        final(k).wf(),p.valid(final(k),c),final(k).e.ar.ext(&old(k).e.ar),
        final(k).state()==old(k).state(),final(k).tab==old(k).tab,
        out is None && !final(k).limited() ==> rule::last(g.value(&old(k).e.ar),old(k).state(),b as nat) is None,
        out matches Some(q) ==> q.valid(&final(k).e.ar) && q.fine(&final(k).e.ar,theory_of(final(k).tab.decls@))
            && rule::last(g.value(&old(k).e.ar),old(k).state(),b as nat)==Some((old(k).state(),q.value(&final(k).e.ar)))
{
    hide(machine::kernel); hide(machine::records);
    let ghost mid=k.state(); let ghost a2=k.e.ar;
    let ghost th=theory_of(k.tab.decls@);
    proof { legal_sane(k.tab.decls@); }
    let tb=conclusion(k,b);
    let (bl,br,_)=match k.e.ar.dest_eq(tb) {Some(z)=>z,None=>return None};
    proof{eq_shape(th,k.e.ar.mv@[tb as int]);}
    let last=if matches!(g,Goal::Right(_)){Goal::Left(bl)}else if matches!(g,Goal::Whole(_)){
        let q=parts::equation(&mut k.e.ar,br,right,Ghost(th));
        proof{k.tables_ext(&a2);super::super::terms::extends(&k.e.ar,&a2,&p.tables,mid);p.rules.extend(&a2,&k.e.ar);}
        match q {Some(q)=>Goal::Whole(q),None=>return None}
    }else{Goal::Left(br)};
    Some(last)
}
#[verifier::spinoff_prover]
fn finish_conversion(k:&mut Kernel,p:&mut Proofs,c:&mut Input,g:Goal,right:u32,a:u32,b:u32)
    ->(r:(Option<u32>,Ghost<nat>))
    requires old(k).wf(),old(p).valid(old(k),old(c)), b<old(k).tab.ths.len(),
        g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@)),
        g matches Goal::Whole(v) ==> right<old(k).e.ar.mv@.len()
            && old(k).e.ar.mv@[right as int]==eq_r(old(k).e.ar.mv@[v as int])
            && fine(theory_of(old(k).tab.decls@),old(k).e.ar.mv@[right as int])
    ensures r.0 is Some ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording()==old(k).recording(),
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),
        final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,
        final(p).macros.rows==old(p).macros.rows,
        r.0 is None && !final(k).limited() ==> forall|f:nat| r.1@<=f ==>
            #[trigger] rule::third_result(g.value(&old(k).e.ar),old(k).state(),a as nat,b as nat,run_child((f-1) as nat)) is None,
        r.0 matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() &&
            final(p).tables.scope@==old(p).tables.scope@ && h<final(k).tab.ths.len() && final(p).valid(final(k),final(c)) &&
            forall|f:nat| r.1@<=f ==> #[trigger] rule::third_result(g.value(&old(k).e.ar),old(k).state(),a as nat,b as nat,
                run_child((f-1) as nat))==Some((final(k).state(),h as nat))
    decreases old(c).remaining(&old(p).macros.rows), 5nat
{
    hide(eval::expression);hide(derived::conv);hide(machine::kernel);hide(machine::records);
    let ghost mid=k.state();
    let last=match last_goal(k,p,c,g,b,right) {Some(q)=>q,None=>return (None,Ghost(0nat))};
    let ghost at=k.e.ar;
    let (d,Ghost(w))=expression(k,p,c,last);
    proof {k.e.ar.ext_trans(&at,&old(k).e.ar);}
    let d=match d {
        Some(d)=>d,
        None=>{
            proof {
                assert forall|f:nat| !k.limited() && w+1<=f implies #[trigger] rule::third_result(g.value(&old(k).e.ar),mid,
                    a as nat,b as nat,run_child((f-1) as nat)) is None by {
                    assert(eval::expression(mid,last.value(&at),family(),find_rule(),(f-1) as nat) is None);
                }
            }
            return (None,Ghost(w+1));
        }
    };
    let ghost end=k.state();
    let ghost arena=k.e.ar;
    let h=if matches!(g,Goal::Right(_)) {derive::conv(k,d,b,a)} else {derive::conv(k,a,b,d)};
    proof {
        k.e.ar.ext_trans(&arena,&old(k).e.ar);
        super::super::terms::extends(&k.e.ar,&arena,&p.tables,end);
        p.rules.extend(&arena,&k.e.ar);
        assert forall|f:nat| w+1<=f implies
            #[trigger] eval::expression(mid,last.value(&at),family(),find_rule(),(f-1) as nat)==Some((end,d as nat)) by {}
    }
    (h,Ghost(w+1))
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub(super) fn conversion(k:&mut Kernel,p:&mut Proofs,c:&mut Input,x:Symbol,g:Goal)->(out:(Option<u32>,Ghost<nat>))
    requires x.op==b'x',old(k).wf(),old(p).valid(old(k),old(c)),
        g.valid(&old(k).e.ar),g.fine(&old(k).e.ar,theory_of(old(k).tab.decls@))
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        final(p).mp==old(p).mp,final(p).types==old(p).types,final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,final(p).macros.rows==old(p).macros.rows,
        out.0 is None && !final(k).limited() ==> forall|f:nat| out.1@<=f ==> #[trigger] ordinary(old(k).state(),x,model::exact(g.value(&old(k).e.ar)),f) is None,
        out.0 matches Some(h) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && final(p).tables.scope@==old(p).tables.scope@ && out.1@>0 && h<final(k).tab.ths.len() && final(p).valid(final(k),final(c))
            && forall|f:nat| out.1@<=f ==>
                #[trigger] ordinary(old(k).state(),x,model::exact(g.value(&old(k).e.ar)),f)==Some((final(k).state(),h as nat))
    decreases old(c).remaining(&old(p).macros.rows), 7nat
{
    hide(eval::expression);hide(eval::ordinary);hide(eval::conversion);hide(derived::conv);hide(machine::kernel);hide(machine::records);
    hide(machine::equation); hide(machine::infer); hide(nameless); hide(typing);
    hide(eval::from_symbol); hide(model::agrees); hide(machine::append); hide(eval::enter);

    let ghost s=k.state();let ghost th=theory_of(k.tab.decls@);let g=g.exact(&k.e.ar);
    proof{legal_sane(k.tab.decls@);}
    let reverse=matches!(g,Goal::Right(_));
    let mut right=0;
    let first=match g{
        Goal::Right(t)|Goal::Left(t)=>Goal::Right(t),
        Goal::Whole(t)=>{
            let (l,r,_)=match k.e.ar.dest_eq(t){Some(v)=>v,None => {
                proof {
                    if !k.limited() {
                        assert forall|f:nat| 0nat <= f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by {
                            reveal(rule::first); conversion_first_goal(s,x,g.value(&old(k).e.ar),f);
                        }
                    }
                }
                return (None,Ghost(0nat));
            }};
            proof{eq_shape(th,k.e.ar.mv@[t as int]);}
            right=r;Goal::Right(l)
        }
        _=>Goal::Any
    };
    assert(rule::first(g.value(&old(k).e.ar))==Some(first.value(&old(k).e.ar))) by {reveal(rule::first);}
    let (a,Ghost(w1))=expression(k,p,c,first);
    let a=match a{Some(i)=>i,None => {
        proof {
            if !k.limited() {
                assert forall|f:nat| w1+1 <= f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by {
                    assert(eval::expression(s,first.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat) is None);
                     conversion_first_proof(s,x,g.value(&old(k).e.ar),first.value(&old(k).e.ar),f);
                }
            }
        }
        return (None,Ghost(w1+1));
    }};
    let ghost child=k.state();let ghost a1=k.e.ar;
    let t=conclusion(k,a);
    let (l,_,_)=match k.e.ar.dest_eq(t){Some(z)=>z,None => {
        proof {
            if !k.limited() {
                assert forall|f:nat| w1+1 <= f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by {
                    assert(eval::expression(s,first.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat)==Some((child,a as nat)));
                    reveal(rule::second); conversion_second_goal(s,x,g.value(&old(k).e.ar),first.value(&old(k).e.ar),child,a as nat,f);
                }
            }
        }
        return (None,Ghost(w1+1));
    }};
    proof{eq_shape(th,k.e.ar.mv@[t as int]);}
    let second=if reverse{Goal::Right(l)}else{Goal::Left(l)};
    assert(rule::second(g.value(&old(k).e.ar),child,a as nat)==Some(second.value(&a1))) by {reveal(rule::second);}
    let (b,Ghost(w2))=expression(k,p,c,second);
    proof{k.e.ar.ext_trans(&a1,&old(k).e.ar);}
    let b=match b{Some(i)=>i,None => {
        proof {
            if !k.limited() {
                assert forall|f:nat| w1+w2+1 <= f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by {
                    assert(eval::expression(s,first.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat)==Some((child,a as nat)));
                    assert(eval::expression(child,second.value(&a1),family(),find_rule(),(f-1) as nat) is None);
                     conversion_second_proof(s,x,g.value(&old(k).e.ar),first.value(&old(k).e.ar),child,a as nat,second.value(&a1),f);
                }
            }
        }
        return (None,Ghost(w1+w2+1));
    }};
    let ghost mid=k.state(); let ghost at=k.e.ar;
    let (out,Ghost(w3))=finish_conversion(k,p,c,g,right,a,b);
    proof {
        k.e.ar.ext_trans(&at,&old(k).e.ar);
        assert forall|f:nat| w1+w2+w3+1<=f implies
            #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f)==rule::third_result(g.value(&old(k).e.ar),
                mid,a as nat,b as nat,run_child((f-1) as nat)) by {
            assert(eval::expression(s,first.value(&old(k).e.ar),family(),find_rule(),(f-1) as nat)==Some((child,a as nat)));
            assert(eval::expression(child,second.value(&a1),family(),find_rule(),(f-1) as nat)==Some((mid,b as nat)));
            conversion_result(s,x,g.value(&old(k).e.ar),f);
        }
    }
    (out,Ghost(w1+w2+w3+1))
}

}
