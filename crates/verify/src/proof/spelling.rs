use crate::kernel::replay::*;
use holtrace_spec::{compact::wire,spelling,v1};
use vstd::prelude::*;

verus! {

pub(crate) open spec fn printable_names(ns:Seq<Seq<u8>>)->bool {
    forall|j:int| 0<=j<ns.len() ==> spelling::printable_name(#[trigger] ns[j]) && !ns[j].contains(b']')
}

pub(crate) proof fn split_names(b:Seq<u8>,start:int,i:int,acc:Seq<Seq<u8>>)
    requires 0<=start<=i<=b.len(),spelling::printable_name(b),printable_names(acc),
        forall|j:int| start<=j<i ==> #[trigger] b[j]!=b']'
    ensures spelling::read::names(b,start,i,acc) matches Some(ns) ==> printable_names(ns)
    decreases b.len()-i
{
    if i<b.len() {
        if b[i]==b']' {
            let n=b.subrange(start,i);
            assert forall|j:int|0<=j<n.len() implies 32<=#[trigger] n[j]<=126 && n[j]!=b']' by {assert(n[j]==b[start+j]);}
            assert forall|j:int|0<=j<acc.len()+1 implies spelling::printable_name(#[trigger] acc.push(n)[j]) && !acc.push(n)[j].contains(b']') by {
                if j<acc.len(){assert(acc.push(n)[j]==acc[j]);}
            }
            split_names(b,i+1,i+1,acc.push(n));
        } else {split_names(b,start,i+1,acc);}
    }
}

pub(crate) proof fn suffix(b:Seq<u8>,i:int)
    requires spelling::printable_name(b),0<=i<b.len()
    ensures spelling::printable_name(b.skip(i)),b.skip(i).len()>0
{
    assert forall|j:int|0<=j<b.skip(i).len() implies 32<=#[trigger] b.skip(i)[j]<=126 by {assert(b.skip(i)[j]==b[i+j]);}
}

pub(crate) open spec fn spelled(l:LineX)->bool {
    let name=|n:Seq<u8>| n.len()>0 && spelling::printable_name(n);
    match l {
        LineX::TyVar(n)|LineX::TyApp(n,_)|LineX::Const(n,_)|LineX::Var(n,_)|LineX::Def(n,_)|LineX::Name(n,_)=>name(n@),
        LineX::TyDef(_,_,_,n,a,z,vs)=>printable_names(seq![n@,a@,z@]+names_of(vs@)),
        _=>true,
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn decoder_names(d:v1::State,bytes:Seq<u8>,l:LineX)
    requires v1::decode_line(d,bytes)==Some(Some(l.v()))
    ensures spelled(l),printable_fields(l.v())
{
    let b=bytes.drop_last();
    assert(spelling::printable_name(b)) by {
        assert forall|i:int| 0<=i<b.len() implies 32<=#[trigger] b[i]<=126 by {assert(b[i]==bytes[i]);}
    }
    reveal(v1::instruction);
    match b[0] {
        b'a'=>suffix(b,1),
        b'b'=>{
            let ar=v1::number(b,1);let args=v1::arguments(b,ar.end,ar.value,d.types);
            suffix(b,args.0);
        },
        b'c'|b'd'=>suffix(b,v1::reference(b,1,d.types).end),
        b'C'=>suffix(b,v1::reference(b,1,d.terms).end),
        b'/'=>suffix(b,v1::theorem(b,1,d).end),
        b'A'=>{
            let y=v1::reference(b,1,d.types);let p=v1::reference(b,y.end,d.terms);let h=v1::theorem(b,p.end,d);
            split_names(b,h.end+1,h.end+1,seq![]);
            let ns=spelling::read::names(b,h.end+1,h.end+1,seq![])->Some_0;
            if let LineX::TyDef(_,_,_,n,a,z,vs)=l {assert(seq![n@,a@,z@]+names_of(vs@) =~= ns);
                assert(ns[0]==n@ && ns[1]==a@ && ns[2]==z@);
                assert forall|i:int|0<=i<vs.len() implies spelling::printable_name(#[trigger] names_of(vs@)[i]) by {assert(names_of(vs@)[i]==ns[3+i]);}
            }
        },
        _=>{},
    }
}

pub(crate) open spec fn compact_fields(c:wire::Command)->bool {
    match c {
        wire::Command::TyVar(n)|wire::Command::TyApp(n,_)|wire::Command::Var(n,_)|wire::Command::Const(n,_)|wire::Command::Def(n,_)|wire::Command::Name(n,_)=>n.len()>0 && holtrace_spec::spelling::printable_name(n),
        wire::Command::TyDef(_,_,_,ns)=> printable_names(ns),
        _=>true,
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn command_names(record:Seq<u8>,c:wire::Command)
    requires wire::command(record)==Some(c)
    ensures compact_fields(c)
{
    let b=record.drop_last();
    assert(holtrace_spec::spelling::printable_name(b)) by {
        assert forall|i:int|0<=i<b.len() implies 32<=#[trigger] b[i]<=126 by {assert(b[i]==record[i]);}
    }
    reveal(wire::command_body);
    match b[0] {
        b'a'=>suffix(b,1),
        b'b'=>{
            let ar=wire::number(b,1,true);let args=wire::arguments(b,ar.end,ar.value)->Some_0;
            suffix(b,args.1);
        },
        b'c'|b'd'|b'C'|b'/'=>suffix(b,wire::number(b,1,true).end),
        b'A'=>{
            let y=wire::number(b,1,true);let t=wire::number(b,y.end,true);let h=wire::number(b,t.end,true);
            split_names(b,h.end+1,h.end+1,seq![]);
        },
        _=>{},
    }
}

}
