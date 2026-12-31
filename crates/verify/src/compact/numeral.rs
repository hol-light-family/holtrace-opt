//! Type-checked digit application in the ordinary syntax arena.
use crate::kernel::arena::*;
use holtrace_spec::compact::{machine,terms};
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;

verus! {

pub fn apply(a:&mut Arena,f:u32,x:u32)->(r:Option<u32>)
    requires old(a).wf(),f<old(a).mv@.len(),x<old(a).mv@.len()
    ensures final(a).wf(),final(a).ext(old(a)), r matches Some(t) ==> t<final(a).mv@.len(),
        forall|s:machine::State| {
            let v=#[trigger] machine::apply(s,old(a).mv@[f as int],old(a).mv@[x as int]);
            match r {
                Some(t)=>t<final(a).mv@.len() && v==Some((s,final(a).mv@[t as int])),
                None=>v is None || final(a).full(),
            }
        }
{
    let fy=a.ty_of(f);
    let xy=a.ty_of(x);
    let (d,_)=match a.dest_fun(fy){Some(v)=>v,None=>return None};
    proof {a.inj_ty(d as int,xy as int);}
    if d!=xy{return None;}
    a.mk_comb(f,x)
}

pub fn numeral(a:&mut Arena,d:[u32;3],n:u32,bits:u32,t:u32,Ghost(s):Ghost<machine::State>)->(r:Option<u32>)
    requires old(a).wf(),forall|i:int| 0<=i<3 ==> (#[trigger] d[i])<old(a).mv@.len(),
        t<old(a).mv@.len(),s.digits==Some((old(a).mv@[d[0] as int],old(a).mv@[d[1] as int],old(a).mv@[d[2] as int]))
    ensures final(a).wf(),final(a).ext(old(a)),
        match r {
            Some(i)=>i<final(a).mv@.len() && terms::numeral(s,n as nat,bits as nat,old(a).mv@[t as int])==Some((s,final(a).mv@[i as int])),
            None=>terms::numeral(s,n as nat,bits as nat,old(a).mv@[t as int]) is None || final(a).full(),
        }
    decreases bits
{
    if bits==0{return Some(t);}
    let tail=match numeral(a,d,n/2,bits-1,t,Ghost(s)){Some(t)=>t,None=>return None};
    let f=if n%2==0{d[0]}else{d[1]};
    let ghost prev=*a;
    let r=apply(a,f,tail);
    proof {
        a.ext_trans(&prev,old(a));
        let applied=machine::apply(s,prev.mv@[f as int],prev.mv@[tail as int]);
        assert(terms::numeral(s,n as nat,bits as nat,old(a).mv@[t as int])==applied);
    }
    r
}

pub fn bit_length(n:u32)->(r:u32)
    ensures r==terms::bit_length(n as nat),r<=32
    decreases n
{
    if n==0 {return 0;}
    let k=bit_length(n/2);
    proof { vstd::arithmetic::power2::lemma2_to64(); length_bound(n/2,31); }
    k+1
}

proof fn length_bound(n:u32, limit:nat)
    requires limit<=32, (n as nat) < vstd::arithmetic::power2::pow2(limit)
    ensures terms::bit_length(n as nat)<=limit
    decreases limit
{
    if n!=0 {
        if limit==0 { vstd::arithmetic::power2::lemma2_to64(); }
        else{
            vstd::arithmetic::power2::lemma_pow2_unfold(limit);
            length_bound(n/2,(limit-1) as nat);
        }
    }
}

}
