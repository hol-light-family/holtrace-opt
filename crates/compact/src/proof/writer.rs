//! Decoding a written expression recovers its symbols.
#[cfg(verus_keep_ghost)]
use crate::{format::Symbol, spec::writer::*};
#[cfg(verus_keep_ghost)]
use holtrace_spec::compact::wire as grammar;
#[cfg(verus_keep_ghost)]
use verify::compact_wire::{number, number_proof};
use vstd::prelude::*;

verus! {

proof fn push_encoding(xs: Seq<Symbol>)
    ensures encoded_symbols(xs) == if xs.len()==0 { seq![] }
            else { xs[0].encoding() + encoded_symbols(xs.skip(1)) }
    decreases xs.len()
{
    if xs.len()>1 {
        push_encoding(xs.drop_last());
        assert(xs.drop_last()[0]==xs[0]);
        assert(encoded_symbols(xs.skip(1)) == encoded_symbols(xs.skip(1).drop_last()) + xs.last().encoding());
        assert(xs.skip(1).drop_last()==xs.drop_last().skip(1));
        assert(xs.skip(1).last()==xs.last());
    } else if xs.len()==1 { assert(xs.skip(1)==seq![]); assert(xs.drop_last()==seq![]); assert(xs.last()==xs[0]); }
}

proof fn encoded_digit_string(n: nat)
    ensures number::base32(n).len()>0,
        forall|i:int| 0<=i<number::base32(n).len() ==> number::value(#[trigger] number::base32(n)[i]) is Some
    decreases n
{
    let b=number::base32(n);
    if n>=32 { encoded_digit_string(n/32); }
    assert forall|i:int| 0<=i<b.len() implies number::value(#[trigger] b[i]) is Some by {
        if i<b.len()-1 { assert(b[i]==number::base32(n/32)[i]); }
    }
}

#[verifier::rlimit(25)]
proof fn encodes_token(x: Symbol, tail: Seq<u8>)
    requires encodable(x), tail.len()==0 || number::value(tail[0]) is None
    ensures grammar::token(x.encoding()+tail,0)==Some((x.view(),x.encoding().len() as int))
{
    let b=x.encoding()+tail;
    let d=number::base32(x.number as nat);
    if grammar::numbered(x.op as u8) {
        encoded_digit_string(x.number as nat);
        number_proof::round_trip(x.number,tail);
        assert(b.skip(1)==d+tail);
        number_proof::scan_grammar(b,1,0);
        let f=grammar::digits(b,1,0);
        assert(b[1]==d[0]);
        assert(grammar::digit_value(b[1])>=0);
        assert(x.encoding().len()==1+d.len());
        assert(b.skip(f.end) == tail);
        assert(f.end == b.len()-tail.len());
        assert(grammar::number(b,1,false).end == f.end);
    }
}

proof fn decode_expression(b:Seq<u8>, i:int, xs:Seq<Symbol>)
    requires 0<=i<=b.len(), b.skip(i)==encoded_symbols(xs),
        forall|j:int| 0<=j<xs.len() ==> encodable(#[trigger] xs[j])
    ensures grammar::symbols(b,i)==Some(xs.map_values(|x:Symbol| x.view()))
    decreases xs.len()
{
    if xs.len()==0 {
        assert((xs.map_values(|x:Symbol| x.view())).len()==0);
    } else {
        let x=xs[0];
        let tail=encoded_symbols(xs.skip(1));
        push_encoding(xs);
        if xs.len()>1 {
            push_encoding(xs.skip(1));
            assert(xs.skip(1)[0]==xs[1]);
            assert(tail[0]==xs[1].op as u8);
            assert(encodable(xs[1]));
        } else { assert(xs.skip(1)==seq![]); }
        encodes_token(x,tail);
        grammar::token_suffix(b,i);
        let end=i+x.encoding().len();
        assert(b.skip(i).skip(x.encoding().len() as int) =~= b.skip(end));
        assert((x.encoding()+tail).skip(x.encoding().len() as int) =~= tail);
        assert(b.skip(end)==tail);
        assert forall|j:int| 0<=j<xs.skip(1).len() implies encodable(#[trigger] xs.skip(1)[j]) by {
            assert(xs.skip(1)[j]==xs[j+1]);
        }
        decode_expression(b,end,xs.skip(1));
        assert(xs.map_values(|x:Symbol| x.view()) == seq![x.view()]+xs.skip(1).map_values(|x:Symbol| x.view()));
    }
}

/// The independent grammar recovers the symbols in an emitted expression.
pub(crate) proof fn expression_round_trip(kind:u8, xs:Seq<Symbol>)
    requires forall|j:int| 0<=j<xs.len() ==> encodable(#[trigger] xs[j])
    ensures grammar::symbols(encoded_line(kind,xs).drop_last(),1)==Some(xs.map_values(|x:Symbol| x.view()))
{
    let b=encoded_line(kind,xs).drop_last();
    assert(b.skip(1)==encoded_symbols(xs));
    decode_expression(b,1,xs);
}

}
