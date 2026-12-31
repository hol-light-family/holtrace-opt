//! Writing HOLTrace 1 with claims. Each inference gets a claim, with lines for the
//! terms that it needs. The main result is `claimed_file`.
use super::*;
use crate::conversion::relocate::*;
use crate::trace::syntax::*;
use crate::hol::Theory;
use crate::trace::state::*;
use crate::trace::completeness::*;
use crate::trace::derivations::*;
use crate::trace::hol_facts::*;
use crate::trace::refine::*;
use crate::trace::sound::*;
use crate::v1::spelling::*;
use crate::trace;
use vstd::prelude::*;

verus! {

struct File { records:Seq<Seq<u8>>, trace:Trace }

pub open spec fn sequence(n:nat) -> Seq<nat> { Seq::new(n,|i:int| i as nat) }

/// One unclaimed inference may be followed by syntax records for its statement.
pub open spec fn file_state(s:St, ready:bool) -> State {
    let n=if ready { s.ths.len() } else { (s.ths.len()-1) as nat };
    State { claims:Some(sequence(n)), ..counts(s) }
}

spec fn loaded(f:File, ready:bool) -> bool {
    let s=trace::replay(f.trace);
    s is Some && (ready || s->Some_0.ths.len()>0)
        && decode(f.records)==Some((file_state(s->Some_0,ready),f.trace))
        && f.records.len()>0 && f.records[0]==header_bytes(true)
}

proof fn start() -> (f:File)
    ensures loaded(f,true), f.trace==Seq::<Line>::empty()
{
    let f=File {records:seq![header_bytes(true)],trace:seq![]};
    assert(f.records[0]==header_bytes(true));
    assert(sequence(0) =~= Seq::<nat>::empty());
    f
}

proof fn next(f:File,l:Line,ready:bool) -> (new:File)
    requires loaded(f,ready), writable(l), trace::step(trace::replay(f.trace)->Some_0,l) is Some, ready || syntax(l)
    ensures new.trace==f.trace.push(l), loaded(new,ready &&
        trace::step(trace::replay(f.trace)->Some_0,l)->Some_0.ths.len()==trace::replay(f.trace)->Some_0.ths.len())
{
    let s=trace::replay(f.trace)->Some_0;
    let t=trace::step(s,l)->Some_0;
    let cs=file_state(s,ready);
    checked_bounds(s,l);
    assert(in_bounds(cs,l)) by { match l { _=>{} } }
    read_instruction(cs,l);
    frame(l);
    let line=body(l).push(10u8);
    assert(line.drop_last() =~= body(l));
    assert(decode_line(cs,line)==Some(Some(l)));
    let done=ready && t.ths.len()==s.ths.len();
    assert(after(cs,l)==file_state(t,done)) by { match l { _=>{} } }
    let new=File { records:f.records.push(line),trace:f.trace.push(l) };
    assert(new.records.drop_last() =~= f.records);
    assert(new.trace.drop_last() =~= f.trace);
    new
}

/// A claim after the last inference adds its theorem number to the claim map.
pub proof fn encoded_claim(s:St,ids:Seq<nat>)
    requires trace::step(s,Line::Claim(ids)) is Some
    ensures decode_line(file_state(s,false),body(Line::Claim(ids)).push(10)) == Some(Some(Line::Claim(ids))),
        after(file_state(s,false),Line::Claim(ids)) == file_state(s,true)
{
    let cs=file_state(s,false); let l=Line::Claim(ids);
    let b=body(l); let line=b.push(10);
    fixed_fields(l);
    assert(b.skip(1) =~= spelling::numbers(ids));
    claim_fields(b,1,ids,s.tms.len(),seq![]);
    assert(seq![]+ids =~= ids);
    assert(b.len()>1) by {
        assert(spelling::field(ids[0]).len()>0);
    }
    reveal(instruction);
    assert(instruction(cs,b)==Some(l));
    frame(l);
    assert(line.drop_last() =~= b);
    assert(cs.claims->Some_0.push((s.ths.len()-1) as nat) =~= sequence(s.ths.len()));
}

/// Reading a claim checks the same list of term indices that the encoder wrote.
proof fn claim_fields(b:Seq<u8>,i:int,xs:Seq<nat>,count:nat,acc:Seq<nat>)
    requires 0<=i<=b.len(), b.skip(i)==spelling::numbers(xs), bounded(xs,count)
    ensures claim_args(b,i,count,acc)==Some(acc+xs)
    decreases xs.len()
{
    if xs.len()==0 {
        assert(b.skip(i).len()==b.len()-i);
        assert(acc+xs =~= acc);
    } else {
        let x=xs[0]; let rest=xs.skip(1);
        split(b,i,spelling::field(x),spelling::numbers(rest));
        read_ref(b,i,x,count);
        assert forall|j:int| 0<=j<rest.len() implies #[trigger] rest[j]<count by { assert(rest[j]==xs[j+1]); }
        claim_fields(b,i+spelling::field(x).len(),rest,count,acc.push(x));
        assert(acc.push(x)+rest =~= acc+xs);
    }
}

proof fn record_claim(f:File, ids:Seq<nat>) -> (out:File)
    requires loaded(f,false), trace::step(trace::replay(f.trace)->Some_0,Line::Claim(ids)) is Some
    ensures loaded(out,true), out.trace==f.trace.push(Line::Claim(ids)), trace::replay(out.trace)==trace::replay(f.trace)
{
    let s=trace::replay(f.trace)->Some_0;
    encoded_claim(s,ids);
    let l=Line::Claim(ids); let line=body(l).push(10);
    let out=File { records:f.records.push(line), trace:f.trace.push(l) };
    assert(out.records.drop_last() =~= f.records); assert(out.trace.drop_last() =~= f.trace);
    out
}

/// Each checked instruction preserves or grows the theorem and name tables.
proof fn counts_grow(p:Trace,q:Trace)
    requires p.is_prefix_of(q), trace::replay(q) is Some
    ensures trace::replay(p) is Some, trace::replay(p)->Some_0.ths.len()<=trace::replay(q)->Some_0.ths.len(),
        trace::replay(p)->Some_0.names.len()<=trace::replay(q)->Some_0.names.len()
    decreases q.len()-p.len()
{
    if q.len()==p.len() { assert(q =~= p); } else {
        let r=q.drop_last();
        assert(p.is_prefix_of(r));
        counts_grow(p,r);
        match q.last() { _=>{} }
    }
}

proof fn only_syntax(s:St,l:Line)
    requires writable(l), trace::step(s,l) is Some, trace::step(s,l)->Some_0.ths.len()==s.ths.len(),
        trace::step(s,l)->Some_0.names.len()==s.names.len()
    ensures syntax(l)
{ checked_bounds(s,l); match l { _=>{} } }

/// Extend a file by the syntax records constructed by append_named.
proof fn syntax_records(f:File,q:Trace) -> (out:File)
    requires loaded(f,false), f.trace.is_prefix_of(q), written(f.trace,q), trace::replay(q) is Some,
        trace::replay(q)->Some_0.ths.len()==trace::replay(f.trace)->Some_0.ths.len(),
        trace::replay(q)->Some_0.names.len()==trace::replay(f.trace)->Some_0.names.len()
    ensures loaded(out,false), out.trace==q
    decreases q.len()-f.trace.len()
{
    if f.trace.len()==q.len() { assert(f.trace =~= q); f }
    else {
        let r=q.drop_last(); let l=q.last();
        assert(f.trace.is_prefix_of(r)); counts_grow(f.trace,r); counts_grow(r,q);
        assert(written(f.trace,r)) by {
            assert forall|i:int| f.trace.len()<=i<r.len() implies writable_proof_line(#[trigger] r[i]) by { assert(r[i]==q[i]); }
        }
        let old=syntax_records(f,r);
        assert(writable_proof_line(q[q.len()-1]));
        let s=trace::replay(r)->Some_0;
        only_syntax(s,l);
        assert(r.push(l) =~= q);
        next(old,l,false)
    }
}

/// Build all terms of a statement and retain their absolute term indices.
proof fn statement_terms(p:Trace,T:Theory,ts:Seq<Tm>) -> (out:(Trace,Seq<nat>))
    requires trace::replay(p) is Some, signature(trace::replay(p)->Some_0,T), sane(T),
        forall|i:int| 0<=i<ts.len() ==> fine(T,#[trigger] ts[i]) && spell_named(ts[i])
    ensures grew(p,out.0), written(p,out.0), out.1.len()==ts.len(),
        forall|i:int| 0<=i<ts.len() ==> #[trigger] out.1[i]<trace::replay(out.0)->Some_0.tms.len()
            && trace::replay(out.0)->Some_0.tms[out.1[i] as int]==ts[i]
    decreases ts.len()
{
    if ts.len()==0 { (p,seq![]) } else {
        let pre=ts.drop_last();
        assert forall|i:int| 0<=i<pre.len() implies fine(T,#[trigger] pre[i]) && spell_named(pre[i]) by { assert(pre[i]==ts[i]); }
        let (r,ids)=statement_terms(p,T,pre);
        let q=append_named(r,T,ts.last()); grew_trans(p,r,q); written_trans(p,r,q);
        let qs=trace::replay(q)->Some_0.tms;
        let full=ids.push((qs.len()-1) as nat);
        assert forall|i:int| 0<=i<ts.len() implies #[trigger] full[i]<qs.len() && qs[full[i] as int]==ts[i] by {
            if i<pre.len() { assert(ids[i]<trace::replay(r)->Some_0.tms.len()); }
        }
        (q,full)
    }
}

proof fn complete_claim(f:File) -> (out:File)
    requires loaded(f,false),
        spell_named(trace::replay(f.trace)->Some_0.ths.last().c),
        forall|i:int| 0<=i<trace::replay(f.trace)->Some_0.ths.last().hyps.len()
            ==> spell_named(#[trigger] trace::replay(f.trace)->Some_0.ths.last().hyps[i])
    ensures loaded(out,true), syntax_only(trace::replay(f.trace)->Some_0,trace::replay(out.trace)->Some_0)
{
    let s=trace::replay(f.trace)->Some_0;
    let ds=crate::trace::soundness::run_good(f.trace);
    let T=theory_of(ds); let a=s.ths.last();
    legal_sane(ds); assert(proved(T,a)); provable_is_typed(T,hyps(a),nameless(a.c));
    let ts=a.hyps.push(a.c);
    assert forall|i:int| 0<=i<ts.len() implies fine(T,#[trigger] ts[i]) && spell_named(ts[i]) by {
        if i<a.hyps.len() {
            hs_in(a.hyps,nameless(a.hyps[i])); assert(hyps(a).contains(nameless(a.hyps[i])));
            assert(spell_named(a.hyps[i]));
        }
    }
    let (q,ids)=statement_terms(f.trace,T,ts);
    let new=syntax_records(f,q); let xs=trace::replay(q)->Some_0.tms;
    assert(ids.drop_last().map_values(|i:nat| xs[i as int]) =~= a.hyps);
    assert(xs[ids.last() as int]==a.c);
    record_claim(new,ids)
}


proof fn expand(t:Trace) -> (out:(File,Indices))
    requires trace::replay(t) is Some, written(seq![],t)
    ensures loaded(out.0,true), represents(trace::replay(t)->Some_0,trace::replay(out.0.trace)->Some_0,out.1)
    decreases t.len()
{
    if t.len()==0 {
        assert(t =~= Seq::<Line>::empty());
        return (start(),Indices{tys:seq![],tms:seq![]});
    }
    let pre=t.drop_last(); let l=t.last();
    assert forall|i:int| 0<=i<pre.len() implies writable_proof_line(#[trigger] pre[i]) by { assert(t[i]==pre[i]); }
    let (old,m)=expand(pre);
    let s=trace::replay(pre)->Some_0; let orig=trace::replay(t)->Some_0;
    let prev=trace::replay(old.trace)->Some_0;
    assert(writable_proof_line(l));
    let ids=adjust(s,prev,m,l);
    let k=relocate(m,l);
    let new=next(old,k,true);
    assert(old.trace.push(k).drop_last() =~= old.trace);
    assert(new.trace.last()==k);
    assert(trace::replay(new.trace)==trace::step(prev,k));
    assert(trace::replay(t)==trace::step(s,l));
    let now=trace::replay(new.trace)->Some_0;
    assert(represents(orig,now,ids));
    if now.ths.len()==prev.ths.len() { (new,ids) } else {
        replay_spelling(t);
        assert(now.ths.len()>0);
        assert(orig.ths[orig.ths.len()-1]==now.ths.last());
        let a=now.ths.last();
        assert forall|i:int| 0<=i<a.hyps.len() implies spell_named(#[trigger] a.hyps[i]) by {
            assert(orig.ths[orig.ths.len()-1].hyps[i]==a.hyps[i]);
        }
        let file=complete_claim(new);
        let u=trace::replay(file.trace)->Some_0;
        indexes_grow(ids.tys,orig.tys,now.tys,u.tys);
        indexes_grow(ids.tms,orig.tms,now.tms,u.tms);
        (file,ids)
    }
}

/// A claimed file presents the same declarations, inferences, and theorem names
/// as the decoded proof. It can store additional types and terms for its t records.
pub proof fn claimed_file(t:Trace,requested:Seq<Seq<u8>>) -> (records:Seq<Seq<u8>>)
    requires trace::replay(t) is Some, written(seq![],t)
    ensures records.len()>0, records[0]==header_bytes(true), validate(records) is Some, ({
        let s=trace::replay(t)->Some_0; let u=validate(records)->Some_0;
        &&& u == (St{tys:u.tys,tms:u.tms,..s})
        &&& crate::trace::claims::st_claims(u)==crate::trace::claims::st_claims(s)
        &&& forall|ds:Seq<Decl>| listed(s,ds) ==> #[trigger] listed(u,ds)
        &&& s.names.len()>0 && (forall|i:int| 0<=i<requested.len() ==> has_name(s,#[trigger] requested[i]))
            ==> accepts_bytes(records.flatten(),requested,u)
    })
{
    let (f,ids)=expand(t);
    let u=trace::replay(f.trace)->Some_0;
    let s=trace::replay(t)->Some_0;
    assert forall|ds:Seq<Decl>| listed(s,ds) implies #[trigger] listed(u,ds) by {
        assert forall|d:Decl| #[trigger] ds.contains(d) implies shown(u,d) by { assert(shown(s,d)); match d { _ => {} } }
    }
    if s.names.len()>0 && (forall|i:int| 0<=i<requested.len() ==> has_name(s,#[trigger] requested[i])) {
        assert(accepts(f.records,requested,u));
    }
    f.records
}

}
