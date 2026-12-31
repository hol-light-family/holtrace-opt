use super::*;
use super::super::{lemma::{apply,plan},numeral};
use holtrace_spec::compact::derived;

verus! {

fn whole(k:&mut Kernel,m:Mp,l:u32,r:u32)->(out:Option<u32>)
    requires old(k).wf(),m.valid(&old(k).e.ar),m.fine(old(k)),old(k).state().mp==Some(m.value(&old(k).e.ar)),
        l<old(k).e.ar.mv@.len(),r<old(k).e.ar.mv@.len(),
        fine(theory_of(old(k).tab.decls@),old(k).e.ar.mv@[l as int]),fine(theory_of(old(k).tab.decls@),old(k).e.ar.mv@[r as int])
    ensures final(k).recording() == old(k).recording(),
        final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).state()==old(k).state(),final(k).tab==old(k).tab,
        out is None && !final(k).limited() ==> derived::implication(old(k).state(),old(k).e.ar.mv@[l as int],old(k).e.ar.mv@[r as int]) is None,
        out matches Some(t) ==> t<final(k).e.ar.mv@.len() && fine(theory_of(final(k).tab.decls@),final(k).e.ar.mv@[t as int]) &&
            derived::implication(old(k).state(),old(k).e.ar.mv@[l as int],old(k).e.ar.mv@[r as int])==
                Some((final(k).state(),final(k).e.ar.mv@[t as int]))
{
    let ghost s=k.state();let ghost th=theory_of(k.tab.decls@);let ghost a=k.e.ar;
    let f=numeral::apply(&mut k.e.ar,m.implies,l);
    proof{k.tables_ext(&a);}
    let f=f?;
    proof{
        assert(machine::apply(s,a.mv@[m.implies as int],a.mv@[l as int])==Some((s,k.e.ar.mv@[f as int])));
        apply_fine(th,s,a.mv@[m.implies as int],a.mv@[l as int]);
    }
    let ghost mid=k.e.ar;
    let t=numeral::apply(&mut k.e.ar,f,r);
    proof{k.e.ar.ext_trans(&mid,&a);k.tables_ext(&mid);}
    if let Some(t)=t{
        proof{
            assert(machine::apply(s,mid.mv@[f as int],mid.mv@[r as int])==Some((s,k.e.ar.mv@[t as int])));
            apply_fine(th,s,mid.mv@[f as int],mid.mv@[r as int]);
        }
    }
    t
}

spec fn chain(s:machine::State,h:nat,n:nat,f:nat)->machine::Out<nat> {
    eval::mp_all(s,h,n,|z:machine::State,g:model::Goal|eval::expression(z,g,family(),find_rule(),f))
}

#[verifier::spinoff_prover]
#[verifier::rlimit(16)]
fn discharge(k:&mut Kernel,p:&mut Proofs,c:&mut Input,m:Mp,h:u32,n:u32)->(out:(Option<u32>,Ghost<nat>))
    requires old(k).wf(),old(p).valid(old(k),old(c)),old(p).mp==Some(m),h<old(k).tab.ths.len()
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        final(p).mp==old(p).mp,final(p).types==old(p).types,
        final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab.decls@==old(k).tab.decls@,final(p).macros.rows==old(p).macros.rows,
        out.0 is None && !final(k).limited() ==> forall|f:nat| out.1@<=f ==> #[trigger] chain(old(k).state(),h as nat,n as nat,f) is None,
        out.0 matches Some(id) ==> old(k).tab.ths.len()<=final(k).tab.ths.len() && final(p).tables.scope@==old(p).tables.scope@
            && id<final(k).tab.ths.len() && final(p).valid(final(k),final(c)) && forall|f:nat| out.1@<=f ==>
            #[trigger] chain(old(k).state(),h as nat,n as nat,f)==Some((final(k).state(),id as nat))
    decreases old(c).remaining(&old(p).macros.rows), 5nat
{
    hide(eval::expression);hide(eval::mp_all);hide(derived::mp);hide(machine::kernel);hide(machine::records);
    if n==0{proof{reveal(eval::mp_all);}return(Some(h),Ghost(0nat));}
    let ghost s=k.state();let ghost a0=k.e.ar;
    let c0=conclusion(k,h);
    let (a,b)=match plan::implication(&k.e.ar,Some(m.implies),c0) {
        Some(z) => z,
        None => {
            assert forall|f:nat| !k.limited() && 1<=f implies
                #[trigger] chain(s,h as nat,n as nat,f) is None by {
                assert(derived::split_imp(s,a0.mv@[c0 as int]) is None);
                reveal(eval::mp_all);
            }
            return(None,Ghost(1));
        }
    };
    proof{
        assert(derived::split_imp(s,a0.mv@[c0 as int])==Some((s,(a0.mv@[a as int],a0.mv@[b as int]))));
        reveal_with_fuel(typing,3);reveal_with_fuel(nameless,3);
    }
    let (t,Ghost(w1))=expression(k,p,c,Goal::Whole(a));
    let t=match t {
        Some(i) => i,
        None => {
            assert forall|f:nat| !k.limited() && w1+1<=f implies
                #[trigger] chain(s,h as nat,n as nat,f) is None by {
                assert(derived::split_imp(s,a0.mv@[c0 as int])==Some((s,(a0.mv@[a as int],a0.mv@[b as int]))));
                assert(eval::expression(s,model::Goal::Whole(a0.mv@[a as int]),family(),find_rule(),f) is None);
                reveal(eval::mp_all);
            }
            return(None,Ghost(w1+1));
        }
    };
    let ghost child=k.state();let ghost a1=k.e.ar;
    let i=apply::mp(k,m,h,t);
    proof{k.e.ar.ext_trans(&a1,&a0);super::super::terms::extends(&k.e.ar,&a1,&p.tables,child);p.rules.extend(&a1,&k.e.ar);}
    let i=match i {
        Some(i) => i,
        None => {
            assert forall|f:nat| !k.limited() && w1+1<=f implies
                #[trigger] chain(s,h as nat,n as nat,f) is None by {
                assert(derived::split_imp(s,a0.mv@[c0 as int])==Some((s,(a0.mv@[a as int],a0.mv@[b as int]))));
                assert(eval::expression(s,model::Goal::Whole(a0.mv@[a as int]),family(),find_rule(),f)==Some((child,t as nat)));
                assert(derived::mp(child,h as nat,t as nat) is None);
                reveal(eval::mp_all);
            }
            return(None,Ghost(w1+1));
        }
    };
    let ghost mid=k.state();let ghost a2=k.e.ar;
    let (z,Ghost(w2))=discharge(k,p,c,m,i,n-1);
    proof{k.e.ar.ext_trans(&a2,&a0);}
    let z=match z {
        Some(i) => i,
        None => {
            assert forall|f:nat| !k.limited() && w1+w2+1<=f implies
                #[trigger] chain(s,h as nat,n as nat,f) is None by {
                assert(derived::split_imp(s,a0.mv@[c0 as int])==Some((s,(a0.mv@[a as int],a0.mv@[b as int]))));
                assert(eval::expression(s,model::Goal::Whole(a0.mv@[a as int]),family(),find_rule(),f)==Some((child,t as nat)));
                assert(chain(mid,i as nat,(n-1) as nat,f) is None);
                reveal(eval::mp_all);
            }
            return(None,Ghost(w1+w2+1));
        }
    };
    assert forall|f:nat| w1+w2<=f implies #[trigger]
        chain(s,h as nat,n as nat,f)==Some((k.state(),z as nat)) by{
        assert(eval::expression(s,model::Goal::Whole(a0.mv@[a as int]),family(),find_rule(),f)==Some((child,t as nat)));
        assert(chain(mid,i as nat,(n-1) as nat,f)==Some((k.state(),z as nat)));
        reveal(eval::mp_all);
    }
    (Some(z),Ghost(w1+w2))
}

#[verifier::spinoff_prover]
#[verifier::rlimit(22)]
pub(super) fn prove(k:&mut Kernel,p:&mut Proofs,c:&mut Input,x:Symbol,g:Goal)->(out:(Option<u32>,Ghost<nat>))
    requires matches!(x.op,b'a'|b'm'|b'n'),old(k).wf(),old(p).valid(old(k),old(c)),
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
    hide(eval::ordinary);hide(eval::expression);hide(eval::mp_all);hide(derived::mp);hide(machine::kernel);hide(machine::records);
    let ghost s=k.state();let ghost a0=k.e.ar;let g=g.exact(&k.e.ar);
    let (first,Ghost(w1))=expression(k,p,c,Goal::Any);
    let first=match first {
        Some(i) => i,
        None => {
            assert forall|f:nat| !k.limited() && w1+1<=f implies
                #[trigger] ordinary(s,x,g.value(&a0),f) is None by {
                assert(eval::expression(s,model::Goal::Any,family(),find_rule(),(f-1) as nat) is None);
                reveal(eval::ordinary);
            }
            return(None,Ghost(w1+1));
        }
    };
    let ghost child=k.state();let ghost a1=k.e.ar;
    if x.op==b'a'{
        let m=match p.mp{Some(m)=>m,None=>{proof{reveal(eval::ordinary);}return(None,Ghost(w1+1));}};
        let (r,Ghost(w2))=discharge(k,p,c,m,first,x.number);
        proof{k.e.ar.ext_trans(&a1,&a0);}
        let h=match r {
            Some(i) => i,
            None => {
                assert forall|f:nat| !k.limited() && w1+w2+1<=f implies
                    #[trigger] ordinary(s,x,g.value(&a0),f) is None by {
                    assert(eval::expression(s,model::Goal::Any,family(),find_rule(),(f-1) as nat)==Some((child,first as nat)));
                    assert(chain(child,first as nat,x.number as nat,(f-1) as nat) is None);
                    reveal(eval::ordinary);
                }
                return(None,Ghost(w1+w2+1));
            }
        };
        assert forall|f:nat| w1+w2+1<=f implies #[trigger]
            ordinary(s,x,g.value(&a0),f)==Some((k.state(),h as nat)) by {
            assert(eval::expression(s,model::Goal::Any,family(),find_rule(),(f-1) as nat)==Some((child,first as nat)));
            assert(chain(child,first as nat,x.number as nat,(f-1) as nat)==Some((k.state(),h as nat)));
            reveal(eval::ordinary);
        }
        return(Some(h),Ghost(w1+w2+1));
    }
    let second=match (x.op,g){
        (b'n',Goal::Whole(t))=>{
            let arg=conclusion(k,first);
            let m=match p.mp {
                Some(m) => m,
                None => {
                    assert forall|f:nat| !k.limited() && w1+1<=f implies
                        #[trigger] ordinary(s,x,g.value(&a0),f) is None by {
                        assert(eval::expression(s,model::Goal::Any,family(),find_rule(),(f-1) as nat)==Some((child,first as nat)));
                        assert(derived::implication(child,machine::concl(child,first as nat),a1.mv@[t as int]) is None);
                        reveal(eval::ordinary);
                    }
                    return(None,Ghost(w1+1));
                }
            };
            let z=whole(k,m,arg,t);
            proof{k.e.ar.ext_trans(&a1,&a0);super::super::terms::extends(&k.e.ar,&a1,&p.tables,child);p.rules.extend(&a1,&k.e.ar);}
            match z {
                Some(z) => Goal::Whole(z),
                None => {
                    assert forall|f:nat| !k.limited() && w1+1<=f implies
                        #[trigger] ordinary(s,x,g.value(&a0),f) is None by {
                        assert(eval::expression(s,model::Goal::Any,family(),find_rule(),(f-1) as nat)==Some((child,first as nat)));
                        assert(derived::implication(child,machine::concl(child,first as nat),a1.mv@[t as int]) is None);
                        reveal(eval::ordinary);
                    }
                    return(None,Ghost(w1+1));
                }
            }
        }
        _=>Goal::Any
    };
    let ghost a2=k.e.ar;
    let (other,Ghost(w2))=expression(k,p,c,second);
    proof{k.e.ar.ext_trans(&a2,&a0);}
    let other=match other {
        Some(i) => i,
        None => {
            assert forall|f:nat| !k.limited() && w1+w2+1<=f implies
                #[trigger] ordinary(s,x,g.value(&a0),f) is None by {
                assert(eval::expression(s,model::Goal::Any,family(),find_rule(),(f-1) as nat)==Some((child,first as nat)));
                assert(eval::expression(child,second.value(&a2),family(),find_rule(),(f-1) as nat) is None);
                reveal(eval::ordinary);
            }
            return(None,Ghost(w1+w2+1));
        }
    };
    let ghost end=k.state();let ghost a3=k.e.ar;
    let m=match p.mp {
        Some(m) => m,
        None => {
            assert forall|f:nat| !k.limited() && w1+w2+1<=f implies
                #[trigger] ordinary(s,x,g.value(&a0),f) is None by {
                assert(eval::expression(s,model::Goal::Any,family(),find_rule(),(f-1) as nat)==Some((child,first as nat)));
                assert(eval::expression(child,second.value(&a2),family(),find_rule(),(f-1) as nat)==Some((end,other as nat)));
                reveal(derived::mp);
                reveal(eval::ordinary);
            }
            return(None,Ghost(w1+w2+1));
        }
    };
    let r=apply::mp(k,m,other,first);
    proof{k.e.ar.ext_trans(&a3,&a0);super::super::terms::extends(&k.e.ar,&a3,&p.tables,end);p.rules.extend(&a3,&k.e.ar);}
    let h=match r {
        Some(i) => i,
        None => {
            assert forall|f:nat| !k.limited() && w1+w2+1<=f implies
                #[trigger] ordinary(s,x,g.value(&a0),f) is None by {
                assert(eval::expression(s,model::Goal::Any,family(),find_rule(),(f-1) as nat)==Some((child,first as nat)));
                assert(eval::expression(child,second.value(&a2),family(),find_rule(),(f-1) as nat)==Some((end,other as nat)));
                assert(derived::mp(end,other as nat,first as nat) is None);
                reveal(eval::ordinary);
            }
            return(None,Ghost(w1+w2+1));
        }
    };
    assert forall|f:nat| w1+w2+1<=f implies
        #[trigger] ordinary(s,x,g.value(&a0),f)==Some((k.state(),h as nat)) by {
        assert(eval::expression(s,model::Goal::Any,family(),find_rule(),(f-1) as nat)==Some((child,first as nat)));
        assert(eval::expression(child,second.value(&a2),family(),find_rule(),(f-1) as nat)==Some((end,other as nat)));
        reveal(eval::ordinary);
    }
    (Some(h),Ghost(w1+w2+1))
}
}
