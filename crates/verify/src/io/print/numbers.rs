use super::{notation,Show};
use crate::kernel::arena::*;
use holtrace_spec::presentation::term::*;
use vstd::prelude::*;

verus! {

pub(super) fn constant(sh:&Show,id:u32,args:u64)->(r:Option<u32>)
    requires sh.knows(sh.state@),id<sh.a.mv@.len()
    ensures match r {
        Some(n)=>n<sh.a.nv@.len()&&head(sh.state@,sh.a.mv@[id as int],args as nat)==Some(sh.a.nv@[n as int]),
        None=>head(sh.state@,sh.a.mv@[id as int],args as nat) is None,
    }
{
    match sh.a.node(id) {
        TmNode::Const(n,_)=>if sh.is_fixed(n,args){Some(n)}else{None},
        _=>None,
    }
}

fn matches(sh:&Show,id:u32,args:u64,n:&[u8])->(r:bool)
    requires sh.knows(sh.state@),id<sh.a.mv@.len()
    ensures r==(head(sh.state@,sh.a.mv@[id as int],args as nat)==Some(n@))
{
    match constant(sh,id,args){
        Some(i)=>{proof {reveal(Arena::wf_names);}notation::equal(&sh.a.names[i as usize],n)},
        None=>false,
    }
}

pub(super) open spec fn value(r:Option<u128>)->Option<nat> {match r {Some(n)=>Some(n as nat),None=>None}}

fn bits_at(sh:&Show,id:u32,left:u8)->(r:Option<u128>)
    requires sh.knows(sh.state@),id<sh.a.mv@.len(),left<=128
    ensures value(r)==bits(sh.state@,sh.a.mv@[id as int],left as nat),
        r matches Some(n) ==> (n as nat) < vstd::arithmetic::power2::pow2(left as nat)
    decreases left
{
    let t=sh.a.node(id);
    if let TmNode::Comb(f,x)=t {
        if left==0 {return None;}
        let one=matches(sh,f,1,b"BIT1");
        if !one&&!matches(sh,f,1,b"BIT0") {return None;}
        let n=bits_at(sh,x,left-1)?;
        proof {
            vstd::arithmetic::power2::lemma_pow2_unfold(left as nat);
            vstd::bits::lemma_unsigned_int_max_is_pow2_minus_1();
            assert(vstd::arithmetic::power2::pow2(left as nat)<=vstd::arithmetic::power2::pow2(128)) by {
                if left<128 {vstd::arithmetic::power2::lemma_pow2_strictly_increases(left as nat,128);}
            }
        }
        Some(n*2+if one{1}else{0})
    }else if matches(sh,id,0,b"_0") {
        proof {vstd::arithmetic::power2::lemma_pow2_pos(left as nat);}
        Some(0)
    }else{None}
}

pub(super) fn number(sh:&Show,id:u32)->(r:Option<u128>)
    requires sh.knows(sh.state@),id<sh.a.mv@.len()
    ensures value(r)==numeral(sh.state@,sh.a.mv@[id as int])
{
    match sh.a.node(id) {
        TmNode::Comb(f,x) if matches(sh,f,1,b"NUMERAL")=>bits_at(sh,x,128),
        _=>None,
    }
}

pub(super) fn put(n:u128,out:&mut String)
    ensures final(out)@==old(out)@+decimal(n as nat)
    decreases n
{
    if n>=10 {put(n/10,out);}
    out.push((b'0'+(n%10) as u8) as char);
    assert(out@ =~= old(out)@+decimal(n as nat));
}

}
