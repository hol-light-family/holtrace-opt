use super::*;
use super::super::{inst_type,operand};
use holtrace_spec::compact::terms as format;

verus! {

pub(crate) fn one(k:&mut Kernel,p:&mut Proofs,c:&mut Input,types:bool)->(out:(Option<u32>,Ghost<nat>))
    requires old(k).wf(),old(p).valid(old(k),old(c))
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab==old(k).tab,
        final(p).types==old(p).types,final(p).mp==old(p).mp,final(p).rules==old(p).rules,final(p).macros.rows==old(p).macros.rows,
        final(p).tables.scope==old(p).tables.scope,
        out.0 is None && !final(k).e.ar.full() ==> forall|f:nat| out.1@<=f ==>
            if types{#[trigger] format::ty(old(k).state(),f) is None}else{#[trigger] format::term(old(k).state(),f) is None},
        out.0 matches Some(i) ==> final(p).valid(final(k),final(c)) && if types {
            &&& i<final(k).e.ar.tv@.len() && is_type(theory_of(final(k).tab.decls@),final(k).e.ar.tv@[i as int])
            &&& forall|f:nat|out.1@<=f ==> #[trigger] format::ty(old(k).state(),f)==Some((final(k).state(),final(k).e.ar.tv@[i as int]))
        }else{
            &&& i<final(k).e.ar.mv@.len() && fine(theory_of(final(k).tab.decls@),final(k).e.ar.mv@[i as int])
            &&& forall|f:nat|out.1@<=f ==> #[trigger] format::term(old(k).state(),f)==Some((final(k).state(),final(k).e.ar.mv@[i as int]))
        }
{
    let ghost s=k.state();
    if types {
        let (i,Ghost(w))=operand::read_number(c,&mut p.macros,b'&',Ghost(s));
        let i=match i{Some(i)=>i,None=>{
            assert forall|f:nat| w<=f implies #[trigger] format::ty(s,f) is None by{operand::operand_type(s,f);}
            return(None,Ghost(w));
        }};
        if i as usize>=p.types.len(){
            assert forall|f:nat|w<=f implies #[trigger] format::ty(s,f) is None by{
                operand::operand_type(s,f);
                assert(operand::operand_number(s,b'&',f)==Some((machine::State{input:c.value(),..s},i as nat)));
            }
            return(None,Ghost(w));
        }
        let id=p.types[i as usize];
        change_cursor(k,c);
        assert forall|f:nat|w<=f implies #[trigger] format::ty(s,f)==Some((k.state(),k.e.ar.tv@[id as int])) by{
            operand::operand_type(s,f);assert(operand::operand_number(s,b'&',f)==Some((k.state(),i as nat)));
        }
        return (Some(id),Ghost(w));
    }
    let (id,Ghost(w))=term(&mut k.e.ar,&mut p.tables,&mut p.macros,c,Ghost(s));
    proof{
        k.tables_ext(&old(k).e.ar);
        p.rules.extend(&old(k).e.ar,&k.e.ar);
        k.model=Ghost(state(s,&k.e.ar,&p.tables,&p.macros,c));
        leaf::same_history(k.state(),s);
    }
    let id=match id{Some(id)=>id,None=>return(None,Ghost(w))};
    proof{
        assert(format::term(s,w)==Some((k.state(),k.e.ar.mv@[id as int])));
        term_fine(theory_of(k.tab.decls@),s,w);
    }
    (Some(id),Ghost(w))
}

proof fn append<A>(s:machine::State,n:nat,read:spec_fn(machine::State)->machine::Out<A>,
    mid:machine::State,ps:Seq<(A,A)>,v:A,t:A,a:machine::State,b:machine::State)
    requires format::pairs(s,n,read)==Some((mid,ps)),read(mid)==Some((a,v)),read(a)==Some((b,t))
    ensures format::pairs(s,n+1,read)==Some((b,ps.push((v,t))))
    decreases n
{
    reveal_with_fuel(format::pairs,2);
    if n>0{
        let (s1,l)=read(s)->Some_0;let (s2,r)=read(s1)->Some_0;
        let rest=format::pairs(s2,(n-1) as nat,read)->Some_0.1;
        append(s2,(n-1) as nat,read,mid,rest,v,t,a,b);
        assert(ps.push((v,t)) =~= seq![(l,r)]+rest.push((v,t)));
    }else{assert(ps.push((v,t)) =~= seq![(v,t)]);}
}

proof fn incomplete<A>(s:machine::State,n:nat,total:nat,read:spec_fn(machine::State)->machine::Out<A>,mid:machine::State,ps:Seq<(A,A)>)
    requires n<total,format::pairs(s,n,read)==Some((mid,ps)),match read(mid){None=>true,Some((a,_))=>read(a) is None}
    ensures format::pairs(s,total,read) is None
    decreases n
{
    reveal_with_fuel(format::pairs,2);
    if n>0{
        let (s1,l)=read(s)->Some_0;let (s2,r)=read(s1)->Some_0;
        let rest=format::pairs(s2,(n-1) as nat,read)->Some_0.1;
        incomplete(s2,(n-1) as nat,(total-1) as nat,read,mid,rest);
    }
}

pub(super) open spec fn fine_pairs(a:&Arena,ps:Seq<(u32,u32)>,th:Theory)->bool {
    forall|i:int| 0<=i<ps.len() ==> {let p=#[trigger] ps[i];
        p.0<a.mv@.len() && p.1<a.mv@.len() && fine(th,a.mv@[p.0 as int]) && fine(th,a.mv@[p.1 as int])}
}
pub(super) open spec fn term_pairs(s:machine::State,n:nat,f:nat)->machine::Out<Seq<(Tm,Tm)>> {
    format::pairs(s,n,|z:machine::State|format::term(z,f))
}
pub(super) open spec fn type_pairs(s:machine::State,n:nat,f:nat)->machine::Out<Seq<(Ty,Ty)>> {
    format::pairs(s,n,|z:machine::State|format::ty(z,f))
}

#[verifier::rlimit(22)]
pub(super) fn read(k:&mut Kernel,p:&mut Proofs,c:&mut Input,n:u32,types:bool)->(out:(Option<Vec<(u32,u32)>>,Ghost<nat>))
    requires old(k).wf(),old(p).valid(old(k),old(c))
    ensures out.0 is Some ==> final(c).remaining(&final(p).macros.rows)<=old(c).remaining(&old(p).macros.rows),
        final(k).recording() == old(k).recording(),
        final(k).wf(),final(k).e.ar.ext(&old(k).e.ar),final(k).tab==old(k).tab,
        final(p).types==old(p).types,final(p).mp==old(p).mp,final(p).rules==old(p).rules,final(p).macros.rows==old(p).macros.rows,
        final(p).tables.scope==old(p).tables.scope,
        out.0 is None && !final(k).e.ar.full() ==> forall|f:nat|out.1@<=f ==>
            if types{#[trigger] type_pairs(old(k).state(),n as nat,f) is None}else{#[trigger] term_pairs(old(k).state(),n as nat,f) is None},
        out.0 matches Some(ids) ==> final(p).valid(final(k),final(c)) && if types {
            &&& inst_type::typed(&final(k).e.ar,ids@,theory_of(final(k).tab.decls@))
            &&& forall|f:nat|out.1@<=f ==> #[trigger] type_pairs(old(k).state(),n as nat,f)==Some((final(k).state(),inst_type::pairs(final(k).e.ar.tv@,ids@)))
        }else{
            &&& fine_pairs(&final(k).e.ar,ids@,theory_of(final(k).tab.decls@))
            &&& forall|f:nat|out.1@<=f ==> #[trigger] term_pairs(old(k).state(),n as nat,f)==Some((final(k).state(),inst_type::pairs(final(k).e.ar.mv@,ids@)))
        }
{
    let mut ids=Vec::new();
    let ghost mut w=0nat;
    let ghost s=k.state();let ghost th=theory_of(k.tab.decls@);
    let mut i=0u32;
    while i<n
        invariant c.remaining(&p.macros.rows)<=old(c).remaining(&old(p).macros.rows),
            k.recording()==old(k).recording(),i<=n,k.wf(),p.valid(k,c),k.e.ar.ext(&old(k).e.ar),k.tab==old(k).tab,th==theory_of(k.tab.decls@),s==old(k).state(),
            p.types==old(p).types,p.mp==old(p).mp,p.rules==old(p).rules,p.macros.rows==old(p).macros.rows,p.tables.scope==old(p).tables.scope,ids.len()==i,
            if types{inst_type::typed(&k.e.ar,ids@,th) && forall|f:nat| w<=f ==> #[trigger] type_pairs(s,i as nat,f)==Some((k.state(),inst_type::pairs(k.e.ar.tv@,ids@)))}
            else{fine_pairs(&k.e.ar,ids@,th) && forall|f:nat| w<=f ==> #[trigger] term_pairs(s,i as nat,f)==Some((k.state(),inst_type::pairs(k.e.ar.mv@,ids@)))}
        decreases n-i
    {
        let ghost before=k.state();let ghost a0=k.e.ar;
        let (x,Ghost(wx))=one(k,p,c,types);
        proof{k.e.ar.ext_trans(&a0,&old(k).e.ar);}
        let x=match x{Some(x)=>x,None=>{
            assert forall|f:nat| !k.e.ar.full() && w+wx<=f implies if types{#[trigger] type_pairs(s,n as nat,f) is None}else{#[trigger] term_pairs(s,n as nat,f) is None} by{
                if types{
                    assert(type_pairs(s,i as nat,f)==Some((before,inst_type::pairs(a0.tv@,ids@))));
                    assert(format::ty(before,f) is None);
                    incomplete(s,i as nat,n as nat,|z:machine::State|format::ty(z,f),before,inst_type::pairs(a0.tv@,ids@));
                }else{
                    assert(term_pairs(s,i as nat,f)==Some((before,inst_type::pairs(a0.mv@,ids@))));
                    assert(format::term(before,f) is None);
                    incomplete(s,i as nat,n as nat,|z:machine::State|format::term(z,f),before,inst_type::pairs(a0.mv@,ids@));
                }
            }
            return(None,Ghost(w+wx));
        }};
        let ghost mid=k.state();let ghost a1=k.e.ar;
        let (y,Ghost(wy))=one(k,p,c,types);
        proof{k.e.ar.ext_trans(&a1,&old(k).e.ar);k.e.ar.ext_trans(&a1,&a0);}
        let y=match y{Some(y)=>y,None=>{
            assert forall|f:nat| !k.e.ar.full() && w+wx+wy<=f implies if types{#[trigger] type_pairs(s,n as nat,f) is None}else{#[trigger] term_pairs(s,n as nat,f) is None} by{
                if types{
                    assert(type_pairs(s,i as nat,f)==Some((before,inst_type::pairs(a0.tv@,ids@))));
                    assert(format::ty(before,f)==Some((mid,a1.tv@[x as int])));assert(format::ty(mid,f) is None);
                    incomplete(s,i as nat,n as nat,|z:machine::State|format::ty(z,f),before,inst_type::pairs(a0.tv@,ids@));
                }else{
                    assert(term_pairs(s,i as nat,f)==Some((before,inst_type::pairs(a0.mv@,ids@))));
                    assert(format::term(before,f)==Some((mid,a1.mv@[x as int])));assert(format::term(mid,f) is None);
                    incomplete(s,i as nat,n as nat,|z:machine::State|format::term(z,f),before,inst_type::pairs(a0.mv@,ids@));
                }
            }
            return(None,Ghost(w+wx+wy));
        }};
        let ghost prev=ids@;
        ids.push((x,y));
        if types{
            assert(inst_type::pairs(k.e.ar.tv@,ids@) =~= inst_type::pairs(a0.tv@,prev).push((k.e.ar.tv@[x as int],k.e.ar.tv@[y as int])));
            assert forall|f:nat| w+wx+wy<=f implies #[trigger] type_pairs(s,(i+1) as nat,f)==Some((k.state(),inst_type::pairs(k.e.ar.tv@,ids@))) by {
                assert(type_pairs(s,i as nat,f)==Some((before,inst_type::pairs(a0.tv@,prev))));
                append(s,i as nat,|z:machine::State|format::ty(z,f),before,inst_type::pairs(a0.tv@,prev),k.e.ar.tv@[x as int],k.e.ar.tv@[y as int],mid,k.state());
            }
        }else{
            assert(inst_type::pairs(k.e.ar.mv@,ids@) =~= inst_type::pairs(a0.mv@,prev).push((k.e.ar.mv@[x as int],k.e.ar.mv@[y as int])));
            assert forall|f:nat| w+wx+wy<=f implies #[trigger] term_pairs(s,(i+1) as nat,f)==Some((k.state(),inst_type::pairs(k.e.ar.mv@,ids@))) by {
                assert(term_pairs(s,i as nat,f)==Some((before,inst_type::pairs(a0.mv@,prev))));
                append(s,i as nat,|z:machine::State|format::term(z,f),before,inst_type::pairs(a0.mv@,prev),k.e.ar.mv@[x as int],k.e.ar.mv@[y as int],mid,k.state());
            }
        }
        proof{
            if types {assert(inst_type::typed(&k.e.ar,ids@,th));}
            else {assert(fine_pairs(&k.e.ar,ids@,th));}
            w=w+wx+wy;
        }
        i+=1;
    }
    (Some(ids),Ghost(w))
}

#[verifier::spinoff_prover]
pub(super) fn substitute(k:&mut Kernel,p:&mut Proofs,c:&mut Input,x:Symbol,g:Goal)->(out:(Option<u32>,Ghost<nat>))
    requires matches!(x.op,b's'|b'o'|b't'),old(k).wf(),old(p).valid(old(k),old(c)),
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
    hide(eval::ordinary);hide(eval::expression);hide(machine::kernel);hide(machine::records);
    hide(holtrace_spec::compact::derived::inst);hide(holtrace_spec::compact::derived::inst_type);
    let ghost s=k.state();let g=g.exact(&k.e.ar);let ghost th=theory_of(k.tab.decls@);
    let types=x.op==b't';
    let (h,Ghost(w1))=expression(k,p,c,Goal::Any);
    let h=match h{Some(h)=>h,None=>{assert forall|f:nat| !k.limited() && w1+1<=f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by{assert(eval::expression(s,model::Goal::Any,family(),find_rule(),(f-1) as nat) is None);reveal(eval::ordinary);}return(None,Ghost(w1+1));}};
    let ghost child=k.state();let ghost a1=k.e.ar;
    let (ids,Ghost(w2))=read(k,p,c,x.number,types);
    proof{k.e.ar.ext_trans(&a1,&old(k).e.ar);}
    let ids=match ids{Some(ids)=>ids,None=>{assert forall|f:nat| !k.limited() && w1+w2+1<=f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by{assert(eval::expression(s,model::Goal::Any,family(),find_rule(),(f-1) as nat)==Some((child,h as nat)));if types{assert(type_pairs(child,x.number as nat,f) is None);}else{assert(term_pairs(child,x.number as nat,f) is None);}reveal(eval::ordinary);}return(None,Ghost(w1+w2+1));}};
    let ghost end=k.state();let ghost a2=k.e.ar;
    let r=if types{inst_type::inst_type(k,h,&ids)}else{
        proof{
            assert(crate::kernel::ops::sv(k.e.ar.mv@,ids@) =~= inst_type::pairs(k.e.ar.mv@,ids@));
            assert(super::super::lemma::apply::well_typed_pairs(&k.e.ar,ids@,th));
        }
        if x.op==b'o' {super::super::lemma::apply::ordered_inst(k,h,&ids)}
        else {super::super::lemma::apply::inst(k,h,&ids)}
    };
    proof{k.e.ar.ext_trans(&a2,&old(k).e.ar);super::super::terms::extends(&k.e.ar,&a2,&p.tables,end);p.rules.extend(&a2,&k.e.ar);}
    let result=match r{Some(h)=>h,None=>{assert forall|f:nat| !k.limited() && w1+w2+1<=f implies #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f) is None by{assert(eval::expression(s,model::Goal::Any,family(),find_rule(),(f-1) as nat)==Some((child,h as nat)));if types{assert(type_pairs(child,x.number as nat,f)==Some((end,inst_type::pairs(a2.tv@,ids@))));}else{assert(term_pairs(child,x.number as nat,f)==Some((end,inst_type::pairs(a2.mv@,ids@))));}reveal(eval::ordinary);}return(None,Ghost(w1+w2+1));}};
    assert forall|f:nat|w1+w2+1<=f implies
        #[trigger] ordinary(s,x,g.value(&old(k).e.ar),f)==Some((k.state(),result as nat)) by {
        assert(eval::expression(s,model::Goal::Any,family(),find_rule(),(f-1) as nat)==Some((child,h as nat)));
        if types{assert(type_pairs(child,x.number as nat,f)==Some((end,inst_type::pairs(a2.tv@,ids@))));}
        else{assert(term_pairs(child,x.number as nat,f)==Some((end,inst_type::pairs(a2.mv@,ids@))));}
        reveal(eval::ordinary);
    }
    (Some(result),Ghost(w1+w2+1))
}
}
