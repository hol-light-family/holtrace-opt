//! Induction over the records consumed by the compact checker.
use holtrace_spec::compact::{eval, file, fuel, lemma, machine, wire};
use holtrace_spec::spelling::read::*;
use crate::spec::*;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn runner(f:nat) -> eval::Run {
    crate::compact::expression::run_child(f)
}

pub(crate) open spec fn step_at(s:machine::State,c:wire::Command,f:nat)->Option<machine::State> {
    file::line(s,c,runner(f),f)
}

pub(crate) open spec fn step_from(s:machine::State,c:wire::Command,t:machine::State,w:nat)->bool {
    forall|f:nat| w<=f ==> #[trigger] step_at(s,c,f)==Some(t)
}

/// All sufficiently large fuel values give the same result on the accepted prefix.
pub(crate) open spec fn evaluates(f:wire::File,s:machine::State,n:nat)->bool {
    forall|k:nat| n<=k ==> #[trigger] file::evaluate(f,k)==Some(s)
}

#[verifier::spinoff_prover]
pub(crate) proof fn push(f:wire::File,s:machine::State,n:nat,c:wire::Command,t:machine::State,m:nat)
    requires evaluates(f,s,n), forall|k:nat| m<=k ==> #[trigger] step_at(s,c,k)==Some(t)
    ensures evaluates(wire::File{commands:f.commands.push(c),..f},t,if n>=m {n} else {m})
{
    hide(file::line); hide(eval::expression); hide(lemma::family); hide(lemma::find);
    let more=wire::File{commands:f.commands.push(c),..f};
    assert(more.commands.drop_last()==f.commands);
    assert forall|k:nat| n<=k && m<=k implies #[trigger] file::evaluate(more,k)==Some(t) by {
        assert(file::evaluate(f,k)==Some(s));
        assert(step_at(s,c,k)==Some(t));
        reveal_with_fuel(file::commands,1);
    }
}

pub(crate) open spec fn refused(s:machine::State,c:wire::Command,w:nat)->bool {
    forall|f:nat| w<=f ==> #[trigger] step_at(s,c,f) is None
}

/// A failed command in a decoded prefix rules out evaluation of the complete
/// file. Lift a putative witness to a fuel sufficient for both prefix results.
#[verifier::spinoff_prover]
pub(crate) proof fn rejected_command(rs: Seq<Seq<u8>>, p: wire::File, c: wire::Command,
    data: Seq<u8>, s: machine::State, accepted: nat, rejected: nat)
    requires wire::decode(rs) == Some(wire::File { commands: p.commands.push(c), ..p }),
        rs.flatten().is_prefix_of(data), evaluates(p,s,accepted), refused(s,c,rejected)
    ensures forall|out:holtrace_spec::trace::state::St| !#[trigger] file::validates(data,out)
{
    hide(file::line); hide(eval::expression); hide(lemma::family); hide(lemma::find);
    let prefix = wire::File { commands: p.commands.push(c), ..p };
    assert forall|out:holtrace_spec::trace::state::St| !#[trigger] file::validates(data,out) by {
        if file::validates(data,out) {
            let (whole,n) = choose|f:wire::File,k:nat| #[trigger] wire::parses(data,f) &&
                (#[trigger] file::evaluate(f,k) matches Some(v) && machine::kernel(v)==out);
            wire::parsed_prefix(rs,prefix,data,whole);
            let bound = n + accepted + rejected;
            fuel::evaluate_stable(whole,n,bound);
            fuel::evaluated_prefix(prefix,whole,bound);
            assert(prefix.commands.drop_last() == p.commands);
            assert(file::evaluate(p,bound) == Some(s));
            assert(step_at(s,c,bound) is None);
            assert(file::evaluate(prefix,bound) is None) by { reveal_with_fuel(file::commands,1); }
        }
    }
}

pub(crate) proof fn rejected_record(prefix:Seq<Seq<u8>>,line:Seq<u8>,rest:Seq<u8>,data:Seq<u8>)
    requires prefix.flatten()+line+rest==data, line.len()>0,
        forall|i:int| 0<=i<prefix.len() ==> lf_record(#[trigger] prefix[i]),
        lf_record(line) || (rest.len()==0 && line.last()!=10),
        wire::decode(prefix.push(line)) is None
    ensures unparseable(data)
{
    if lf_record(line) {
        prefix.lemma_flatten_push(line);
        let all=prefix.push(line);
        assert(all.flatten().is_prefix_of(data));
        assert forall|i:int| 0<=i<all.len() implies lf_record(#[trigger] all[i]) by {
            if i<prefix.len(){assert(all[i]==prefix[i]);}
        }
        wire::rejected_prefix(all,data);
    } else {
        assert(data.last()==line.last());
        assert forall|f:wire::File| !#[trigger] wire::parses(data,f) by {
            if wire::parses(data,f) {wire::parsed_ends_in_lf(data,f);}
        }
    }
}

}
