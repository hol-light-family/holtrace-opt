//! A writer that retains each chunk retains their concatenation.
use crate::spec::report::*;
use vstd::prelude::*;

verus! {

/// A buffer observation applies when each successful write retains the bytes.
pub proof fn retained<W>(before:W,after:W,text:Seq<char>,buffer:spec_fn(W)->Seq<u8>)
    requires written(before,after,text), forall|a:W,b:Seq<u8>,z:W| #[trigger] write_all_ok(a,b,z) ==> buffer(z)==buffer(a)+b
    ensures buffer(after)==buffer(before)+vstd::utf8::encode_utf8(text)
{
    reveal(written);
    let events=choose|events:Seq<(Seq<char>,W)>| text==events.map_values(|e:(Seq<char>,W)|e.0).flatten()
        && after==(if events.len()==0 {before}else{events.last().1}) && valid_events(before,events);
    retained_events(before,events,buffer);
}

proof fn retained_events<W>(before:W,events:Seq<(Seq<char>,W)>,buffer:spec_fn(W)->Seq<u8>)
    requires valid_events(before,events), forall|a:W,b:Seq<u8>,z:W| #[trigger] write_all_ok(a,b,z) ==> buffer(z)==buffer(a)+b
    ensures buffer(if events.len()==0 {before}else{events.last().1})
        ==buffer(before)+vstd::utf8::encode_utf8(events.map_values(|e:(Seq<char>,W)|e.0).flatten())
    decreases events.len()
{
    let parts=events.map_values(|e:(Seq<char>,W)|e.0);
    if events.len()==0 {
        assert(parts =~= Seq::<Seq<char>>::empty());
        assert(parts.flatten()==Seq::<char>::empty());
        assert(vstd::utf8::encode_utf8(parts.flatten()) =~= Seq::<u8>::empty());
    } else {
        let p=events.drop_last();let (s,last)=events.last();
        let prev=if p.len()==0{before}else{p.last().1};
        assert(write_all_ok(prev,vstd::utf8::encode_utf8(s),last));
        assert(buffer(last)==buffer(prev)+vstd::utf8::encode_utf8(s));
        retained_events(before,p,buffer);
        let old_parts=p.map_values(|e:(Seq<char>,W)|e.0);
        assert(parts =~= old_parts.push(s));
        old_parts.lemma_flatten_push(s);
        vstd::utf8::encode_utf8_concat(old_parts.flatten(),s);
        assert(buffer(last) =~= buffer(before)+vstd::utf8::encode_utf8(parts.flatten()));
    }
}

}
