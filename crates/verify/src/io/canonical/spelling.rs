use crate::kernel::replay::*;
use super::write::*;
use crate::proof::spelling::*;
use holtrace_spec::{compact::{self as model,explicit,wire,write},spelling,trace::{self,state::St},v1};
use vstd::prelude::*;
verus! {

proof fn writable_operands(op:u8,ps:Seq<(u32,u32)>)
    requires wire::numbered(op),op!=b'Y'
    ensures write::writable_tokens(explicit::operands(op,nat2(ps)))
    decreases ps.len()
{
    if ps.len()>0 {
        writable_operands(op,ps.skip(1));
        let a=nat2(ps).map_values(|q:(nat,nat)|seq![explicit::sym(op,q.0),explicit::sym(op,q.1)]);
        assert(a.drop_first() =~= nat2(ps.skip(1)).map_values(|q:(nat,nat)|seq![explicit::sym(op,q.0),explicit::sym(op,q.1)]));
        reveal(Seq::flatten);
        assert forall|j:int| 0<=j<a.flatten().len() implies {
            let x=#[trigger] a.flatten()[j]; (wire::unnumbered(x.op)&&x.number==0 || wire::numbered(x.op)&&x.number<0x1_0000_0000nat)
                && (x.op!=b'Y'||x.number<0x4000_0000nat)
        } by {if j>=2 {assert(a.flatten()[j]==a.drop_first().flatten()[j-2]);}}
    }
}

pub(super) proof fn writable(d:v1::State,bytes:Seq<u8>,l:LineX,s:St,r:model::Record)
    requires v1::decode_line(d,bytes)==Some(Some(l.v())),bounded(l),model::explicit(l.v())==Some(r)
    ensures write::writable(explicit::command_in(s,r))
{
    hide(v1::decode_line);
    decoder_names(d,bytes,l);
    match l {
        LineX::TyApp(_,ys)=>{
            assert forall|i:int|0<=i<ys.len() implies #[trigger] nats(ys@)[i]<0x1_0000_0000nat by {}
        },
        LineX::Inst(h,ps)|LineX::InstType(h,ps)=>{
            let ty=l is InstType;
            let op=if ty {b't'}else if explicit::ordered(s,r){b'o'}else{b's'};
            let arg=if ty{b'&'}else{b'%'};
            writable_operands(arg,ps@);
            let tail=explicit::operands(arg,nat2(ps@));
            let text=seq![explicit::sym(op,ps.len() as nat),explicit::sym(b'#',h as nat)]+tail;
            assert forall|j:int|0<=j<text.len() implies {
                let x=#[trigger] text[j];(wire::unnumbered(x.op)&&x.number==0 || wire::numbered(x.op)&&x.number<0x1_0000_0000nat)
                    && (x.op!=b'Y'||x.number<0x4000_0000nat)
            } by {if j>=2 {assert(text[j]==tail[j-2]);}}
        },
        _=>{},
    }
}
}
